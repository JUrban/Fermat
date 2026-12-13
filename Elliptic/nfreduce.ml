(* ========================================================================= *)
(* Reduction of E(k) modulo a nonzero prime P of the ring of integers O of   *)
(* a number field k, and torsion by reduction.                               *)
(*                                                                           *)
(* nf_pint k P x: x is P-integral (v_P(x) >= 0); nf_pmult k P n x:           *)
(* v_P(x) >= n; nf_residue k P x: the residue of a P-integral x in the       *)
(* finite field O/P (nf_residue_field k P), computed from any                *)
(* representation x = a / b with a, b in O and b not in P                    *)
(* (NF_PINT_REPRESENTATION). The residue map is a ring homomorphism on the   *)
(* P-integral elements with kernel the elements of positive valuation, and   *)
(* v_P(p) is the ramification index for p the characteristic of O/P          *)
(* (NF_RESIDUE_CHAR). NF_PMULT_RULE decides P-adic levels of polynomials.    *)
(*                                                                           *)
(* For y^2 = x^3 + a x^2 + b x + c with P-integral a, b, c: the filtration   *)
(* E_nu (nf_ec_filt) of the points with t = x / y in P^nu and 1 / y in       *)
(* P^(3 nu) is closed under addition, with t(Q1 + Q2) = t(Q1) + t(Q2) mod    *)
(* P^(3 nu); E_1 is the set of points with non-P-integral x, and when the    *)
(* ramification index of P is 1 it has no nonzero point of finite order      *)
(* (NF_EC_FILT_TORSION). With good reduction, the reduction nf_ec_reduce is  *)
(* a homomorphism E(k) -> E~(O/P) with kernel E_1                            *)
(* (NF_EC_REDUCE_GROUP_HOMOMORPHISM, NF_EC_REDUCE_KERNEL). Hence, at a prime *)
(* of ramification index 1 and good reduction, reduction is injective on     *)
(* the torsion of E(k) and #E(k)_tors divides #E~(O/P)                       *)
(* (NF_EC_TORSION_REDUCTION_DIVIDES); for general Weierstrass models at      *)
(* primes not over 2, by completing the square                               *)
(* (NF_EC_TORSION_REDUCTION_DIVIDES_ODD). This is the number-field version   *)
(* of nagell.ml, ecreduce.ml and ectorsion.ml. The ramification hypothesis   *)
(* comes from the elementary filtration argument (the classical condition    *)
(* e < p - 1 needs formal groups); it holds at all but finitely many         *)
(* primes.                                                                   *)
(*                                                                           *)
(* For k = Q (NUMBER_FIELD_RATIONAL_FIELD, with O = Z) and P = pZ            *)
(* (rat_prime p; RAT_PRIME_FACTS, RAT_PRIME_IDEALS) these are the p-adic     *)
(* notions over Q of nagell.ml and kodaira.ml (RAT_PINT_NF, RAT_PMULT_NF,    *)
(* RAT_PORD_NF), and O/pZ is integer_mod_ring p, with the residue of x given *)
(* by rat_reduce p x of ecreduce.ml (RAT_REDUCE_NF).                         *)
(*                                                                           *)
(* O_Q = Z is a principal ideal domain                                       *)
(* (PID_RING_OF_INTEGERS_RATIONAL_FIELD).                                    *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/kodaira.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfreduce_iface = !the_interface;;
let ellport_nfreduce_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* P-integral elements of k (the valuation ring at P), and the elements of   *)
(* P^n times it (valuation at least n).                                      *)

let nf_pint = new_definition
 `nf_pint (k:A ring) P x <=>
        x IN ring_carrier k /\
        (x = ring_0 k \/ &0 <=
         dedekind_valuation (ring_of_integers k,k) I P x)`;;

let nf_pmult = new_definition
 `nf_pmult (k:A ring) P n x <=>
        x IN ring_carrier k /\
        (x = ring_0 k \/ &n <=
         dedekind_valuation (ring_of_integers k,k) I P x)`;;

(* The residue field O/P, and the reduction of P-integral elements into it: *)
(* for any representation x = a / b with a, b in O and b not in P, the       *)
(* residue is a / b computed in O/P.                                         *)

let nf_residue_field = new_definition
 `nf_residue_field (k:A ring) P = quotient_ring (ring_of_integers k) P`;;

let nf_residue = new_definition
 `nf_residue (k:A ring) P x =
        @z. z IN ring_carrier(nf_residue_field k P) /\
            !a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a
                  ==> ring_mul (nf_residue_field k P)
                        (ring_coset (ring_of_integers k) P b) z =
                      ring_coset (ring_of_integers k) P a`;;

(* The coordinate t = x / y, and the filtration E_nu: the points with        *)
(* t in P^nu and s = 1 / y in P^(3 nu) (with O in every E_nu).              *)

let nf_ec_tcoord = define
 `(nf_ec_tcoord (k:A ring) NONE = ring_0 k) /\
  (nf_ec_tcoord k (SOME(x:A,y:A)) = ring_div k x y)`;;

let nf_ec_filt = define
 `(nf_ec_filt (k:A ring) P nu NONE <=> T) /\
  (nf_ec_filt k P nu (SOME(x:A,y:A)) <=>
        ~(y = ring_0 k) /\ nf_pmult k P nu (ring_div k x y) /\
        nf_pmult k P (3 * nu) (ring_inv k y))`;;

(* Reduction of points: O and the points with non-P-integral coordinates go  *)
(* to O.                                                                     *)

let nf_ec_reduce = define
 `(nf_ec_reduce (k:A ring) P NONE = NONE) /\
  (nf_ec_reduce k P (SOME(x:A,y:A)) =
        if nf_pint k P x /\ nf_pint k P y
        then SOME(nf_residue k P x,nf_residue k P y) else NONE)`;;

(* The prime ideal pZ of the ring of integers of Q.                         *)

let rat_prime = new_definition
 `rat_prime p = ideal_generated (ring_of_integers rational_field) {&p}`;;

(* ------------------------------------------------------------------------- *)
(* P-integrality, P-adic levels and the residue map into O/P (from the       *)
(* valuations of ANT/nf_valuation.ml; the representation lemma via           *)
(* (d) = P^m J with J not inside P).                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The level algebra.                                                        *)
(* ------------------------------------------------------------------------- *)

let NF_PINT_INTEGER = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k)
        ==> nf_pint k P x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_pint] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ASM_CASES_TAC `x:A = ring_0 k` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; INT_POS]]);;

let NF_PMULT_0 = prove
 (`!k:A ring P x. nf_pmult k P 0 x <=> nf_pint k P x`,
  REWRITE_TAC[nf_pmult; nf_pint]);;

let NF_PMULT_ZERO = prove
 (`!k:A ring P n. nf_pmult k P n (ring_0 k)`,
  REWRITE_TAC[nf_pmult; RING_0]);;

let NF_PMULT_MONO = prove
 (`!k:A ring P m n x.
        m <= n /\ nf_pmult k P n x ==> nf_pmult k P m x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pmult] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[INT_LE_TRANS; INT_OF_NUM_LE]);;

let NF_PMULT_NEG = prove
 (`!k:A ring P n x.
        nf_pmult k P n x ==> nf_pmult k P n (ring_neg k x)`,
  REWRITE_TAC[nf_pmult] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_0; RING_0; NUMBER_FIELD_VALUATION_NEG]);;

let NF_PMULT_ADD = prove
 (`!k:A ring P n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P n x /\ nf_pmult k P n y
        ==> nf_pmult k P n (ring_add k x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pmult] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_ADD_LZERO; RING_ADD_RZERO; RING_0] THEN
  ASM_CASES_TAC `ring_add k x y:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `y:A`]
    NUMBER_FIELD_VALUATION_ADD) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let NF_PMULT_SUB = prove
 (`!k:A ring P n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P n x /\ nf_pmult k P n y
        ==> nf_pmult k P n (ring_sub k x y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_SIMP_TAC[NF_PMULT_NEG]);;

let NF_PMULT_MUL = prove
 (`!k:A ring P m n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P m x /\ nf_pmult k P n y
        ==> nf_pmult k P (m + n) (ring_mul k x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pmult] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
  ASM_CASES_TAC `y:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_0] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN DISJ2_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; GSYM INT_OF_NUM_ADD] THEN
  ASM_INT_ARITH_TAC);;

let NF_PMULT_POW = prove
 (`!k:A ring P n x m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P n x
        ==> nf_pmult k P (m * n) (ring_pow k x m)`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; MULT_CLAUSES; nf_pmult; RING_1] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_1; NUMBER_FIELD_IMP_FIELD;
                 INT_LE_REFL];
    REWRITE_TAC[ring_pow; MULT_CLAUSES] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[]]);;

let NF_PMULT_NUM = prove
 (`!k:A ring P m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_pmult k P 0 (ring_of_num k m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NF_PMULT_0] THEN
  MATCH_MP_TAC NF_PINT_INTEGER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m:num`] RING_OF_NUM) THEN
  REWRITE_TAC[RING_OF_INTEGERS]);;

let NF_PMULT_VALUATION = prove
 (`!k:A ring P n x.
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> (nf_pmult k P n x <=> &n <=
             dedekind_valuation (ring_of_integers k,k) I P x)`,
  SIMP_TAC[nf_pmult]);;

let NF_PINT_UNIT = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ ~nf_pmult k P 1 x
        ==> ~(x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x = &0 /\
            nf_pint k P (ring_inv k x) /\ ~nf_pmult k P 1 (ring_inv k x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pint; nf_pmult] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; NUMBER_FIELD_VALUATION_INV] THEN
  ASM_INT_ARITH_TAC);;

let NF_PMULT_UNIT_MUL = prove
 (`!k:A ring P n u x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ x IN ring_carrier k
        ==> (nf_pmult k P n (ring_mul k u x) <=> nf_pmult k P n x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; NF_PMULT_ZERO] THEN
  ASM_SIMP_TAC[nf_pmult; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL] THEN
  REWRITE_TAC[INT_ADD_LID]);;

let NF_PMULT_ONE_ADD = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P 1 x
        ==> nf_pint k P (ring_add k (ring_1 k) x) /\
            ~nf_pmult k P 1 (ring_add k (ring_1 k) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_SIMP_TAC[nf_pint; nf_pmult; RING_ADD_RZERO; RING_1;
                 FIELD_NONTRIVIAL; NUMBER_FIELD_VALUATION_1] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= dedekind_valuation (ring_of_integers k,k) I P (x:A)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add k (ring_1 k) x = ring_0 k:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `x:A = ring_neg k (ring_1 k)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_add k (ring_1 k) x = ring_0 k:A` THEN
      UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REPEAT DISCH_TAC THEN RING_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `&1 <= dedekind_valuation (ring_of_integers k,k) I P
      (ring_neg k (ring_1 k):A)` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG; RING_1;
                 NUMBER_FIELD_VALUATION_1] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `x:A`]
    NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; NUMBER_FIELD_VALUATION_1;
               nf_pint; nf_pmult; RING_ADD] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A uniformizer, and representations x = a / b with b outside P.            *)
(* ------------------------------------------------------------------------- *)

let NF_UNIFORMIZER = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?pi. pi IN ring_carrier(ring_of_integers k) /\ ~(pi = ring_0 k) /\
                 dedekind_valuation (ring_of_integers k,k) I P pi = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `~(P = ring_carrier(ring_of_integers k):A->bool)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL_ALT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `1`; `2`]
    DEDEKIND_IDEAL_POW_SUBSET) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; IDEAL_POW_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:A` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(u:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_0 k IN ideal_pow (ring_of_integers k) P 2:A->bool)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ideal_pow (ring_of_integers k) P 2:A->bool`]
      IN_RING_IDEAL_0) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ideal_generated (ring_of_integers k) {u:A}`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                  RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL_EQ; RING_IDEAL_IDEAL_POW;
               IDEAL_POW_1; SET_RULE
   `(x:A) IN s ==> (s INTER {x} SUBSET t <=> x IN t)`] THEN
  ARITH_TAC);;

let NF_PINT_REPRESENTATION = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> ?a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k IN (P:A->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      PRIME_IMP_PROPER_IDEAL) THEN
    ASM_REWRITE_TAC[PROPER_IDEAL; RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_1 k:A`] THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_1) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] RING_OF_INTEGERS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k d x = ring_0 k:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `m = ideal_valuation (ring_of_integers k) P
                    (ideal_generated (ring_of_integers k) {d:A})` THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ideal_generated (ring_of_integers k) {d:A}`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                  RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `SUC m` th) THEN
                       MP_TAC(SPEC `m:num` th)) THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `~(SUC m <= m)`] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {d:A}`;
                 `ideal_pow (ring_of_integers k) P m:A->bool`]
    DEDEKIND_IDEAL_SUBSET_IFF_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jd"))) THEN
  SUBGOAL_THEN `~((j:A->bool) SUBSET P)` MP_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ideal_generated (ring_of_integers k) {d:A} SUBSET
                   ideal_pow (ring_of_integers k) P (SUC m))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ideal_pow (ring_of_integers k) P (SUC m) =
                  ideal_prod (ring_of_integers k)
                    (ideal_pow (ring_of_integers k) P m) (P:A->bool)`
    SUBST1_TAC THENL
     [REWRITE_TAC[IDEAL_POW_SUC] THEN MATCH_MP_TAC IDEAL_PROD_COMM THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    USE_THEN "jd" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDEAL_PROD_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k d x IN ideal_pow (ring_of_integers k) P m:A->bool`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ideal_generated (ring_of_integers k) {ring_mul k d x:A}`;
                   `m:num`]
      DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                    RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL_EQ; RING_IDEAL_IDEAL_POW; SET_RULE
     `(x:A) IN s ==> (s INTER {x} SUBSET t <=> x IN t)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `ring_mul k d x:A`; `d:A`]
      NUMBER_FIELD_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[nf_pint] THEN
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k c (ring_mul k d x) IN
                ideal_generated (ring_of_integers k) {d:A}` MP_TAC THENL
   [USE_THEN "jd" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ideal_pow (ring_of_integers k) P m:A->bool`;
                   `j:A->bool`] IDEAL_PROD_COMM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`;
                   `ideal_pow (ring_of_integers k) P m:A->bool`;
                   `c:A`; `ring_mul k d x:A`] RING_MUL_IN_IDEAL_PROD) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`y:A`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `d:A`] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The residue field O/P and the cosets of elements of O.                    *)
(* ------------------------------------------------------------------------- *)

let NFV_INTEGERS = prove
 (`!k:A ring.
        ring_0 k IN ring_carrier(ring_of_integers k) /\
        ring_1 k IN ring_carrier(ring_of_integers k) /\
        (!n. ring_of_num k n IN ring_carrier(ring_of_integers k)) /\
        (!a. a IN ring_carrier(ring_of_integers k)
             ==> ring_neg k a IN ring_carrier(ring_of_integers k)) /\
        (!a b. a IN ring_carrier(ring_of_integers k) /\
               b IN ring_carrier(ring_of_integers k)
               ==> ring_add k a b IN ring_carrier(ring_of_integers k)) /\
        (!a b. a IN ring_carrier(ring_of_integers k) /\
               b IN ring_carrier(ring_of_integers k)
               ==> ring_sub k a b IN ring_carrier(ring_of_integers k)) /\
        (!a b. a IN ring_carrier(ring_of_integers k) /\
               b IN ring_carrier(ring_of_integers k)
               ==> ring_mul k a b IN ring_carrier(ring_of_integers k)) /\
        (!a. a IN ring_carrier(ring_of_integers k) ==> a IN ring_carrier k)`,
  GEN_TAC THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` RING_1) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` RING_OF_NUM) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` RING_NEG) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` RING_ADD) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` RING_SUB) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` RING_MUL) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

let NFV_PRIME = prove
 (`!k:A ring P.
        prime_ideal (ring_of_integers k) P
        ==> ring_0 k IN P /\ ~(ring_1 k IN P) /\
            (!a. a IN P ==> a IN ring_carrier(ring_of_integers k)) /\
            (!a b. a IN ring_carrier(ring_of_integers k) /\
                   b IN ring_carrier(ring_of_integers k)
                   ==> (ring_mul k a b IN P <=> a IN P \/ b IN P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
  REWRITE_TAC[PROPER_IDEAL; RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    REPEAT STRIP_TAC THEN EQ_TAC THENL
     [UNDISCH_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
      REWRITE_TAC[prime_ideal; RING_OF_INTEGERS] THEN
      ASM_MESON_TAC[];
      STRIP_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `a:A`;
                       `b:A`] IN_RING_IDEAL_RMUL);
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `a:A`;
                       `b:A`] IN_RING_IDEAL_LMUL)] THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]]]);;

let NFV_PMULT_ONE_INTEGER = prove
 (`!k:A ring P a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ a IN ring_carrier(ring_of_integers k)
        ==> (nf_pmult k P 1 a <=> a IN P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PRIME) THEN
  ASM_CASES_TAC `a:A = ring_0 k` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; NFV_INTEGERS;
               NUMBER_FIELD_VALUATION_PRIME_IDEAL] THEN
  INT_ARITH_TAC);;

let NFV_COSET = prove
 (`!k:A ring P.
        prime_ideal (ring_of_integers k) P
        ==> (!a. a IN ring_carrier(ring_of_integers k)
                 ==> ring_coset (ring_of_integers k) P a IN
                     ring_carrier(nf_residue_field k P)) /\
            (!a. a IN ring_carrier(ring_of_integers k)
                 ==> (ring_coset (ring_of_integers k) P a =
                      ring_0(nf_residue_field k P) <=> a IN P)) /\
            ring_coset (ring_of_integers k) P (ring_0 k) =
            ring_0(nf_residue_field k P) /\
            ring_coset (ring_of_integers k) P (ring_1 k) =
            ring_1(nf_residue_field k P) /\
            (!n. ring_coset (ring_of_integers k) P (ring_of_num k n) =
                 ring_of_num (nf_residue_field k P) n) /\
            (!a. a IN ring_carrier(ring_of_integers k)
                 ==> ring_coset (ring_of_integers k) P (ring_neg k a) =
                     ring_neg (nf_residue_field k P)
                       (ring_coset (ring_of_integers k) P a)) /\
            (!a b. a IN ring_carrier(ring_of_integers k) /\
                   b IN ring_carrier(ring_of_integers k)
                   ==> ring_coset (ring_of_integers k) P (ring_add k a b) =
                       ring_add (nf_residue_field k P)
                         (ring_coset (ring_of_integers k) P a)
                         (ring_coset (ring_of_integers k) P b)) /\
            (!a b. a IN ring_carrier(ring_of_integers k) /\
                   b IN ring_carrier(ring_of_integers k)
                   ==> ring_coset (ring_of_integers k) P (ring_mul k a b) =
                       ring_mul (nf_residue_field k P)
                         (ring_coset (ring_of_integers k) P a)
                         (ring_coset (ring_of_integers k) P b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[nf_residue_field; RING_OF_INTEGERS; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

let NF_RESIDUE_FIELD = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> field(nf_residue_field k P) /\
            FINITE(ring_carrier(nf_residue_field k P))`,
  REWRITE_TAC[nf_residue_field; RING_OF_INTEGERS_RESIDUE_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The residue of a P-integral element.                                      *)
(* ------------------------------------------------------------------------- *)

let NFV_FIELD_DIV = prove
 (`!f:A ring a b a0 b0.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        a0 IN ring_carrier f /\ b0 IN ring_carrier f /\ ~(b0 = ring_0 f) /\
        ring_mul f b a0 = ring_mul f b0 a
        ==> ring_mul f b (ring_div f a0 b0) = a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `b0:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `b0:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f b0:A`,`v:A`) THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let NFV_REP_CROSS = prove
 (`!r:A ring b b0 x a a0.
        b IN ring_carrier r /\ b0 IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r b x = a /\ ring_mul r b0 x = a0
        ==> ring_mul r b a0 = ring_mul r b0 a`,
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  RING_TAC);;

let NFV_REP_ADD = prove
 (`!r:A ring b1 b2 x y a1 a2.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r b1 x = a1 /\ ring_mul r b2 y = a2
        ==> ring_mul r (ring_mul r b1 b2) (ring_add r x y) =
            ring_add r (ring_mul r b2 a1) (ring_mul r b1 a2)`,
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  RING_TAC);;

let NFV_REP_NEG = prove
 (`!r:A ring b x a.
        b IN ring_carrier r /\ x IN ring_carrier r /\ ring_mul r b x = a
        ==> ring_mul r b (ring_neg r x) = ring_neg r a`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

let NF_RESIDUE = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> nf_residue k P x IN
            ring_carrier(nf_residue_field k P) /\
            !a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a
                  ==> ring_mul (nf_residue_field k P)
                        (ring_coset (ring_of_integers k) P b)
                        (nf_residue k P x) =
                      ring_coset (ring_of_integers k) P a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_residue] THEN
  CONV_TAC SELECT_CONV THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_PINT_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_div (nf_residue_field k P)
               (ring_coset (ring_of_integers k) P a0)
               (ring_coset (ring_of_integers k) P b0):A->bool` THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NFV_FIELD_DIV THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`; `b0:A`; `x:A`; `a:A`; `a0:A`]
    NFV_REP_CROSS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_coset (ring_of_integers k) (P:A->bool)`) THEN
  ASM_SIMP_TAC[]);;

let NFV_RESIDUE_UNIQUE = prove
 (`!k:A ring P x a b z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
        ring_mul k b x = a /\
        z IN ring_carrier(nf_residue_field k P) /\
        ring_mul (nf_residue_field k P)
          (ring_coset (ring_of_integers k) P b) z =
        ring_coset (ring_of_integers k) P a
        ==> nf_residue k P x = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`a:A`; `b:A`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`nf_residue_field k P:(A->bool)ring`;
    `ring_coset (ring_of_integers k) P (b:A)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let NFV_RESIDUE_REP = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x
        ==> ?a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a /\
                  ring_mul (nf_residue_field k P)
                    (ring_coset (ring_of_integers k) P b)
                    (nf_residue k P x) =
                  ring_coset (ring_of_integers k) P a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_PINT_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let NFV_PINT_CLOSED = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_pint k P (ring_0 k) /\ nf_pint k P (ring_1 k) /\
            (!n. nf_pint k P (ring_of_num k n)) /\
            (!x. nf_pint k P x ==> nf_pint k P (ring_neg k x)) /\
            (!x y. nf_pint k P x /\ nf_pint k P y
                   ==> nf_pint k P (ring_add k x y)) /\
            (!x y. nf_pint k P x /\ nf_pint k P y
                   ==> nf_pint k P (ring_sub k x y)) /\
            (!x y. nf_pint k P x /\ nf_pint k P y
                   ==> nf_pint k P (ring_mul k x y)) /\
            (!x n. nf_pint k P x ==> nf_pint k P (ring_pow k x n)) /\
            (!x. x IN ring_carrier(ring_of_integers k) ==> nf_pint k P x) /\
            (!x. nf_pint k P x ==> x IN ring_carrier k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM NF_PMULT_0] THEN
  ASM_SIMP_TAC[NF_PMULT_ZERO; NF_PMULT_NUM; NF_PMULT_NEG; NF_PMULT_ADD;
               NF_PMULT_SUB] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`] NF_PMULT_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_1];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `0`; `x:A`; `y:A`]
      NF_PMULT_MUL) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `x:A`; `n:num`]
      NF_PMULT_POW) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ASM_SIMP_TAC[NF_PMULT_0; NF_PINT_INTEGER];
    SIMP_TAC[nf_pmult]]);;

let NF_RESIDUE_INTEGER = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k)
        ==> nf_residue k P x = ring_coset (ring_of_integers k) P x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NFV_RESIDUE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `ring_1 k:A`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PRIME) THEN
  ASM_SIMP_TAC[NF_PINT_INTEGER; NFV_INTEGERS; RING_MUL_LID]);;

let NF_RESIDUE_SURJECTIVE = prove
 (`!k:A ring P z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        z IN ring_carrier(nf_residue_field k P)
        ==> ?x. x IN ring_carrier(ring_of_integers k) /\
                nf_residue k P x = z`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `z IN ring_carrier(nf_residue_field k (P:A->bool))` THEN
  ASM_SIMP_TAC[nf_residue_field; QUOTIENT_RING_CARRIER;
               PRIME_IMP_RING_IDEAL] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[NF_RESIDUE_INTEGER]);;

let NF_RESIDUE_0 = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_residue k P (ring_0 k) =
            ring_0(nf_residue_field k P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  ASM_SIMP_TAC[NF_RESIDUE_INTEGER; NFV_INTEGERS]);;

let NF_RESIDUE_1 = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_residue k P (ring_1 k) = ring_1(nf_residue_field k P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  ASM_SIMP_TAC[NF_RESIDUE_INTEGER; NFV_INTEGERS]);;

let NF_RESIDUE_NUM = prove
 (`!k:A ring P n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_residue k P (ring_of_num k n) =
            ring_of_num (nf_residue_field k P) n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  ASM_SIMP_TAC[NF_RESIDUE_INTEGER; NFV_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The residue map is a ring homomorphism on the P-integral elements.        *)
(* ------------------------------------------------------------------------- *)

let NF_RESIDUE_NEG = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> nf_residue k P (ring_neg k x) =
            ring_neg (nf_residue_field k P) (nf_residue k P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NFV_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC NFV_RESIDUE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`ring_neg k a1:A`; `b1:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (b1:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[NFV_INTEGERS; RING_NEG] THEN
  CONJ_TAC THEN MATCH_MP_TAC NFV_REP_NEG THEN ASM_SIMP_TAC[]);;

let NF_RESIDUE_ADD = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> nf_residue k P (ring_add k x y) =
            ring_add (nf_residue_field k P)
              (nf_residue k P x) (nf_residue k P y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NFV_RESIDUE_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NFV_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC NFV_RESIDUE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add k (ring_mul k b2 a1) (ring_mul k b1 a2):A`;
    `ring_mul k b1 b2:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
                (b1:A) IN ring_carrier k /\ (b2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[NFV_INTEGERS; RING_ADD] THEN
  CONJ_TAC THEN MATCH_MP_TAC NFV_REP_ADD THEN ASM_SIMP_TAC[]);;

let NF_RESIDUE_SUB = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> nf_residue k P (ring_sub k x y) =
            ring_sub (nf_residue_field k P)
              (nf_residue k P x) (nf_residue k P y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NF_RESIDUE_ADD; NF_RESIDUE_NEG]);;

let NF_RESIDUE_MUL = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> nf_residue k P (ring_mul k x y) =
            ring_mul (nf_residue_field k P)
              (nf_residue k P x) (nf_residue k P y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NFV_RESIDUE_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NFV_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC NFV_RESIDUE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`ring_mul k a1 a2:A`; `ring_mul k b1 b2:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
                (b1:A) IN ring_carrier k /\ (b2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[NFV_INTEGERS; RING_MUL] THEN
  CONJ_TAC THEN MATCH_MP_TAC EC_FORD_MUL_LEMMA THEN ASM_SIMP_TAC[]);;

let NF_RESIDUE_POW = prove
 (`!k:A ring P x n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> nf_residue k P (ring_pow k x n) =
            ring_pow (nf_residue_field k P) (nf_residue k P x) n`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; NF_RESIDUE_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NF_RESIDUE_MUL]);;

let NF_RESIDUE_INV = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ ~nf_pmult k P 1 x
        ==> nf_residue k P (ring_inv k x) =
            ring_inv (nf_residue_field k P) (nf_residue k P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[NF_RESIDUE] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `ring_inv k x:A`]
    NF_RESIDUE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_1]);;

let NF_RESIDUE_EQ_0 = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> (nf_residue k P x = ring_0(nf_residue_field k P) <=>
             nf_pmult k P 1 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NFV_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_coset (ring_of_integers k) P (a:A) =
    ring_0 (nf_residue_field k P)` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_mul (nf_residue_field k P)
        (ring_coset (ring_of_integers k) P b) (nf_residue k P x) =
      ring_coset (ring_of_integers k) P (a:A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`]
      NFV_PMULT_ONE_INTEGER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "a" THEN MATCH_MP_TAC NF_PMULT_UNIT_MUL THEN
    ASM_SIMP_TAC[NF_PINT_INTEGER; NFV_PMULT_ONE_INTEGER]]);;

let NF_RESIDUE_EQ = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> (nf_residue k P x = nf_residue k P y <=>
             nf_pmult k P 1 (ring_sub k x y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM NF_RESIDUE_EQ_0; NF_RESIDUE_SUB] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; NF_RESIDUE]);;

let NF_RESIDUE_CHAR = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> prime(ring_char(nf_residue_field k P)) /\
            (!m. nf_pmult k P 1 (ring_of_num k m) <=>
                 ring_char(nf_residue_field k P) divides m) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k (ring_char(nf_residue_field k P))) =
            &(ramification_index (integer_ring,ring_of_integers k)
                (ring_of_int k) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(nf_residue_field k (P:A->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k m:A`]
      NF_RESIDUE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[NF_RESIDUE_NUM; RING_OF_NUM_EQ_0];
    SUBST1_TAC(SYM(SPEC `k:A ring` (last(CONJUNCTS RING_OF_INTEGERS)))) THEN
    ASM_SIMP_TAC[RAMIFICATION_INDEX_INTEGER_RING; PRIME_IMP_RING_IDEAL] THEN
    REWRITE_TAC[RING_OF_INTEGERS; GSYM nf_residue_field] THEN
    MATCH_MP_TAC NUMBER_FIELD_VALUATION_RING_OF_INTEGERS THEN
    ASM_REWRITE_TAC[NFV_INTEGERS; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* NF_PMULT_RULE and NF_PMULT_TAC: P-adic levels of ring polynomials.        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* NF_PMULT_RULE nu hth ths tm proves |- nf_pmult k P (c * nu) tm for a ring *)
(* polynomial tm over k (ring_add, ring_sub, ring_neg, ring_mul, ring_pow    *)
(* with a numeral exponent, ring_of_num with a numeral, ring_0, ring_1; a    *)
(* summand ring_0 takes the level of the other summand),                     *)
(* given hth = |- number_field k /\ prime_ideal (ring_of_integers k) P /\    *)
(* ~(P = {ring_0 k}) and facts ths of the form |- nf_pmult k P n v (with     *)
(* n = nu, c * nu or 0, or any numeral when nu is a numeral) or              *)
(* |- nf_pint k P v for the atoms; the coefficient c is the best the facts   *)
(* give. NF_PMULT_TAC proves a goal nf_pmult k P n tm by lowering the level. *)
(* The analogue of RAT_PMULT_RULE of nagell.ml.                              *)
(* ------------------------------------------------------------------------- *)

let NF_PMULT_RULE =
  let lev th = rand(rator(concl th)) in
  fun nu hth ths ->
    let hyps = CONJUNCTS hth in
    let k = rand(concl(el 0 hyps)) in
    let pp = lhand(rand(concl(el 2 hyps))) in
    let symb = is_var nu in
    let coeff t = dest_small_numeral(if symb then lhand t else t) in
    let mk_lvl c = if symb then mk_binop `( * ):num->num->num`
                                  (mk_small_numeral c) nu
                   else mk_small_numeral c in
    let canon th =
      if not symb then CONV_RULE(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV)) th
      else
      let n = lev th in
      let c = if n = nu then 1
              else if is_numeral n && dest_small_numeral n = 0 then 0
              else if is_binop `( * ):num->num->num` n && rand n = nu
              then dest_small_numeral(lhand n)
              else failwith "NF_PMULT_RULE: bad level" in
      let n' = mk_lvl c in
      let eq = ARITH_RULE(mk_eq(n,n')) in
      CONV_RULE(RATOR_CONV(RAND_CONV(K eq))) th in
    let to_pmult th =
      if can (term_match [] `nf_pint k P (x:A)`) (concl th)
      then EQ_MP (SYM(PART_MATCH rand NF_PMULT_0 (concl th))) th
      else th in
    let ths' = map (canon o to_pmult) ths in
    let reduce = CONV_RULE(RATOR_CONV(RAND_CONV
      (REWRITE_CONV[GSYM RIGHT_ADD_DISTRIB; MULT_ASSOC] THENC
       NUM_REDUCE_CONV))) in
    let mp th ants = MP th (end_itlist CONJ (hyps @ ants)) in
    let lower th c =
      let c0 = coeff(lev th) in
      if c0 = c then th else
      let n = mk_lvl c in
      let le = EQT_ELIM((REWRITE_CONV[LE_MULT_RCANCEL] THENC
                         NUM_REDUCE_CONV)
                        (mk_binop `(<=):num->num->bool` n (lev th))) in
      MP (ISPECL [k; pp; n; lev th; rand(concl th)] NF_PMULT_MONO)
         (CONJ le th) in
    let num_fact n = canon(MP (ISPECL [k; pp; n] NF_PMULT_NUM) hth) in
    let rec rule tm =
      try find (fun th -> rand(concl th) = tm) ths' with Failure _ ->
      match tm with
        Comb(Comb(Const("ring_of_num",_),_),n) when is_numeral n ->
          num_fact n
      | Comb(Const("ring_0",_),_) ->
          canon(ISPECL [k; pp; `0`] NF_PMULT_ZERO)
      | Comb(Const("ring_1",_),_) ->
          canon(CONV_RULE(RAND_CONV(REWRITE_CONV[RING_OF_NUM_1]))
                         (num_fact `1`))
      | Comb(Comb(Comb(Const("ring_add",_),_),x),y) -> binop NF_PMULT_ADD x y
      | Comb(Comb(Comb(Const("ring_sub",_),_),x),y) -> binop NF_PMULT_SUB x y
      | Comb(Comb(Const("ring_neg",_),_),x) ->
          MATCH_MP NF_PMULT_NEG (rule x)
      | Comb(Comb(Comb(Const("ring_mul",_),_),x),y) ->
          let thx = rule x and thy = rule y in
          reduce(mp (ISPECL [k; pp; lev thx; lev thy; x; y] NF_PMULT_MUL)
                    [thx; thy])
      | Comb(Comb(Comb(Const("ring_pow",_),_),x),n) when is_numeral n ->
          let thx = rule x in
          reduce(mp (ISPECL [k; pp; lev thx; x; n] NF_PMULT_POW) [thx])
      | _ -> failwith ("NF_PMULT_RULE: no fact for "^string_of_term tm)
    and binop pth2 x y =
      let is0 t =
        match t with Comb(Const("ring_0",_),_) -> true | _ -> false in
      if is0 x && not(is0 y) then
        let thy = rule y in
        let thx = ISPECL [k; pp; lev thy] NF_PMULT_ZERO in
        mp (ISPECL [k; pp; lev thy; x; y] pth2) [thx; thy]
      else if is0 y && not(is0 x) then
        let thx = rule x in
        let thy = ISPECL [k; pp; lev thx] NF_PMULT_ZERO in
        mp (ISPECL [k; pp; lev thx; x; y] pth2) [thx; thy]
      else
      let thx = rule x and thy = rule y in
      let c = min (coeff(lev thx)) (coeff(lev thy)) in
      let thx' = lower thx c and thy' = lower thy c in
      mp (ISPECL [k; pp; lev thx'; x; y] pth2) [thx'; thy'] in
    fun tm -> rule tm;;

let NF_PMULT_TAC nu hth ths : tactic =
  fun (asl,w as gl) ->
    let tm = rand w in
    let th = NF_PMULT_RULE nu hth ths tm in
    let n0 = rand(rator(concl th)) in
    (MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC n0 THEN
     REWRITE_TAC[th] THEN
     REWRITE_TAC[LE_MULT_RCANCEL] THEN ARITH_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* The filtration E_nu at P: the (t,s) algebra of the chord and tangent      *)
(* constructions as ring identities, and the valuation steps of nagell.ml    *)
(* (EC_PFILT) with abstract ring arithmetic in k.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tactics: NF_PMULT_RULE with the facts taken from the assumptions.         *)
(* ------------------------------------------------------------------------- *)

(* NFF_PMULT_ASM_TAC nu proves a goal nf_pmult k P n tm like NF_PMULT_TAC,   *)
(* with the setting (number_field k, prime_ideal ... P and ~(P = {ring_0     *)
(* k})) and the facts nf_pmult k P m v and nf_pint k P v about the atoms     *)
(* taken from the assumptions. Facts whose level is not 0, nu or c * nu      *)
(* (any closed numeral when nu is a numeral) are ignored, and stronger       *)
(* facts are tried first. The final comparison of levels may use             *)
(* assumptions m <= nu with m a numeral.                                     *)

let NFF_PMULT_ASM_TAC nu : tactic =
  let mul_tm = `( * ):num->num->num` and le_tm = `(<=):num->num->bool` in
  fun (asl,w as gl) ->
    let ths = map snd asl in
    let headc th = try fst(dest_const(fst(strip_comb(concl th))))
                   with Failure _ -> "" in
    let k = lhand(rator(rator w)) in
    let f1 = find (fun th -> headc th = "number_field" &&
                             rand(concl th) = k) ths
    and f2 = find (fun th -> headc th = "prime_ideal" &&
                             rand(lhand(concl th)) = k) ths
    and f3 = find (fun th ->
                     can (term_match [] `~(P:A->bool = {ring_0 r})`)
                         (concl th) &&
                     rand(lhand(rand(rand(concl th)))) = k) ths in
    let hth = end_itlist CONJ [f1;f2;f3] in
    let symb = is_var nu in
    let strength th =
      if headc th = "nf_pint" then Some 0 else
      if headc th <> "nf_pmult" then None else
      let n = rand(rator(concl th)) in
      if symb then
        if n = nu then Some 1
        else if is_numeral n && dest_small_numeral n = 0 then Some 0
        else if is_binop mul_tm n && rand n = nu && is_numeral(lhand n)
        then Some(dest_small_numeral(lhand n)) else None
      else if frees n = [] then
        (try Some(dest_small_numeral(rand(concl(NUM_REDUCE_CONV n))))
         with Failure _ ->
           try Some(dest_small_numeral n) with Failure _ -> None)
      else None in
    let facts = mapfilter (fun th ->
      match strength th with Some c -> (c,th) | None -> failwith "") ths in
    let facts = map snd (sort (fun (c1,_) (c2,_) -> c1 > c2) facts) in
    let th = NF_PMULT_RULE nu hth facts (rand w) in
    let n0 = rand(rator(concl th)) in
    let numle th =
      try let l,r = dest_binop le_tm (concl th) in is_numeral l && is_var r
      with Failure _ -> false in
    let arith_tac =
      (REWRITE_TAC[LE_MULT_RCANCEL] THEN ARITH_TAC) ORELSE
      (MAP_EVERY MP_TAC (filter numle ths) THEN ARITH_TAC) in
    (MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC n0 THEN
     REWRITE_TAC[th] THEN arith_tac) gl;;

let NFF_ACC_TAC = REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* Basic facts.                                                              *)
(* ------------------------------------------------------------------------- *)

let NFF_CURVE = prove
 (`!k a b c x y:A.
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) <=>
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_pow k y 2 =
        ring_add k (ring_pow k x 3)
         (ring_add k (ring_mul k a (ring_pow k x 2))
                     (ring_add k (ring_mul k b x) c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN
  MATCH_MP_TAC(TAUT `(p /\ q ==> (r <=> s))
                     ==> (p /\ q /\ r <=> p /\ q /\ s)`) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_ADD_RZERO;
                              RING_ADD_LZERO; RING_0; RING_POW]);;

let NFF_PINT_CARRIER = prove
 (`!k:A ring P x. nf_pint k P x ==> x IN ring_carrier k`,
  SIMP_TAC[nf_pint]);;

let NFF_PMULT_CARRIER = prove
 (`!k:A ring P n x. nf_pmult k P n x ==> x IN ring_carrier k`,
  SIMP_TAC[nf_pmult]);;

let NFF_ID_CANCEL = prove
 (`!f u x y:A.
        integral_domain f /\ u IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\ ~(u = ring_0 f) /\
        ring_mul f u (ring_sub f x y) = ring_0 f
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_mul f u (ring_sub f x y) = ring_0 (f:A ring)` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]);;

let NFF_FIELD_SOLVE = prove
 (`!f d x r:A.
        field f /\ d IN ring_carrier f /\ x IN ring_carrier f /\
        ~(d = ring_0 f) /\ ring_mul f d x = r
        ==> x = ring_mul f (ring_inv f d) r`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV; RING_MUL_LID]);;

let NFF_FIELD_SOLVE_R = prove
 (`!f d x r:A.
        field f /\ d IN ring_carrier f /\ x IN ring_carrier f /\
        ~(d = ring_0 f) /\ ring_mul f x d = r
        ==> x = ring_mul f (ring_inv f d) r`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv f d:A`,`e:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let NFF_UNIT = prove
 (`!k:A ring P e.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pmult k P 1 e
        ==> ~(ring_add k (ring_1 k) e = ring_0 k) /\
            nf_pint k P (ring_inv k (ring_add k (ring_1 k) e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `e:A`] NF_PMULT_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_add k (ring_1 k) e:A`]
    NF_PINT_UNIT) THEN
  ASM_SIMP_TAC[]);;

let NFF_PMULT_NOT_ONE = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ~nf_pmult k P 1 (ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`] NF_PMULT_ONE_ADD) THEN
  ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  SIMP_TAC[RING_ADD_RZERO; RING_1]);;

(* NFF_UNIT_TAC: from the last assumption nf_pmult k P 1 e, the facts        *)
(* ~(1 + e = 0) and nf_pint k P (inv(1 + e)) (NFF_UNIT).                     *)

let NFF_UNIT_TAC : tactic =
  POP_ASSUM(fun th ->
    let c = concl th in
    let k = rand(rator(rator(rator c))) and p = rand(rator(rator c)) in
    ASSUME_TAC th THEN
    MP_TAC(ISPECL [k; p; rand c] NFF_UNIT) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC]);;

(* NFF_SOLVE_TAC v: with an assumption v * d = r or d * v = r (d nonzero,    *)
(* v in the carrier), replace v in the goal by inv(d) * r.                   *)

let NFF_SOLVE_TAC v : tactic =
  fun (asl,w as gl) ->
    let ok th =
      let c = concl th in
      is_eq c &&
      (match strip_comb(lhs c) with
         Const("ring_mul",_),[_;x;y] -> x = v || y = v
       | _ -> false) in
    let th = snd(find (fun (_,th) -> ok th) asl) in
    let k,x,y = match strip_comb(lhs(concl th)) with
                  _,[k;x;y] -> k,x,y | _ -> failwith "NFF_SOLVE_TAC" in
    let lemma,d = if x = v then NFF_FIELD_SOLVE_R,y else NFF_FIELD_SOLVE,x in
    (MP_TAC(ISPECL [k; d; v; rhs(concl th)] lemma) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC;
       DISCH_THEN SUBST1_TAC]) gl;;

(* For a goal with assumptions number_field k, nf_pint k P a (b, c) and      *)
(* points on the curve: field k, the carrier facts and the curve equations.  *)

let NFF_POINT_SETUP_TAC =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]));;

(* ------------------------------------------------------------------------- *)
(* The algebra in (t,s) = (x / y,1 / y) coordinates, in any ring, with       *)
(* inverses as variables (y s = 1, x s = t, n be = 1).                       *)
(* ------------------------------------------------------------------------- *)

let NFF_TS_CURVE = prove
 (`!f a b c x y s t:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ring_pow f y 2 =
        ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a (ring_pow f x 2))
                     (ring_add f (ring_mul f b x) c)) /\
        ring_mul f y s = ring_1 f /\ ring_mul f x s = t
        ==> s = ring_add f (ring_pow f t 3)
                 (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s))
                   (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s 2)))
                     (ring_mul f c (ring_pow f s 3))))`,
  RING_TAC);;

let NFF_TS_SAME = prove
 (`!f a b c t s1 s2:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        t IN ring_carrier f /\ s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        s1 = ring_add f (ring_pow f t 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s1))
                (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s1 2)))
                  (ring_mul f c (ring_pow f s1 3)))) /\
        s2 = ring_add f (ring_pow f t 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s2))
                (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s2 2)))
                  (ring_mul f c (ring_pow f s2 3))))
        ==> ring_mul f (ring_sub f s1 s2)
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t 2))
                   (ring_add f (ring_mul f b (ring_mul f t (ring_add f s1 s2)))
                     (ring_mul f c
                       (ring_add f (ring_pow f s1 2)
                         (ring_add f (ring_mul f s1 s2)
                                     (ring_pow f s2 2)))))))) =
            ring_0 f`,
  RING_TAC);;

let NFF_TS_CHORD_ALPHA = prove
 (`!f a b c al be t1 t2 s1 s2:A.
        integral_domain f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        t1 IN ring_carrier f /\ t2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        s1 = ring_add f (ring_pow f t1 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t1 2) s1))
                (ring_add f (ring_mul f b (ring_mul f t1 (ring_pow f s1 2)))
                  (ring_mul f c (ring_pow f s1 3)))) /\
        s2 = ring_add f (ring_pow f t2 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t2 2) s2))
                (ring_add f (ring_mul f b (ring_mul f t2 (ring_pow f s2 2)))
                  (ring_mul f c (ring_pow f s2 3)))) /\
        s1 = ring_add f (ring_mul f al t1) be /\
        s2 = ring_add f (ring_mul f al t2) be /\ ~(t1 = t2)
        ==> ring_mul f al
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t1 2))
                   (ring_add f
                     (ring_mul f b (ring_mul f t1 (ring_add f s1 s2)))
                     (ring_mul f c
                       (ring_add f (ring_pow f s1 2)
                         (ring_add f (ring_mul f s1 s2)
                                     (ring_pow f s2 2)))))))) =
            ring_add f (ring_pow f t1 2)
             (ring_add f (ring_mul f t1 t2)
               (ring_add f (ring_pow f t2 2)
                 (ring_add f (ring_mul f a (ring_mul f (ring_add f t1 t2) s2))
                             (ring_mul f b (ring_pow f s2 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NFF_ID_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f t1 t2:A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    UNDISCH_TAC `~(t1:A = t2)` THEN DISCH_THEN(K ALL_TAC) THEN
    RING_TAC]);;

let NFF_TS_LINE = prove
 (`!f l n x y s t be al:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ be IN ring_carrier f /\
        y = ring_add f (ring_mul f l x) n /\
        ring_mul f y s = ring_1 f /\ ring_mul f x s = t /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> s = ring_add f (ring_mul f al t) be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NFF_TS_LINE0 = prove
 (`!f l n x1 y1 x2 y2 s1 t1 s2 t2:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\ n = ring_0 f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2
        ==> t1 = t2`,
  RING_TAC);;

let NFF_TS_T_EQ_LEMMA = prove
 (`!f l n x1 y1 x2 y2 s1 t1 s2 t2:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2 /\ t1 = t2
        ==> ring_mul f n (ring_sub f x1 x2) = ring_0 f`,
  RING_TAC);;

let NFF_TS_T_NE = prove
 (`!f l n x1 y1 x2 y2 s1 t1 s2 t2:A.
        integral_domain f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
        ~(n = ring_0 f) /\ ~(x1 = x2) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2
        ==> ~(t1 = t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                 `s1:A`; `t1:A`; `s2:A`; `t2:A`] NFF_TS_T_EQ_LEMMA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `n:A`; `ring_sub f x1 x2:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; RING_CARRIER_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `x1:A`; `x2:A`] RING_SUB_EQ_0) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

let NFF_TS_TANGENT_ALPHA = prove
 (`!f a b c l n x1 y1 s1 t1 be al:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\ be IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f))) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b))
         (ring_mul f (ring_0 f) y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> ring_mul f al
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t1 2))
                   (ring_add f
                     (ring_mul f (ring_of_num f 2)
                                 (ring_mul f b (ring_mul f t1 s1)))
                     (ring_mul f (ring_of_num f 3)
                                 (ring_mul f c (ring_pow f s1 2))))))) =
            ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f t1 2))
             (ring_add f
               (ring_mul f (ring_of_num f 2) (ring_mul f a (ring_mul f t1 s1)))
               (ring_mul f b (ring_pow f s1 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(rand(concl th))))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NFF_TS_TANGENT_ZERO = prove
 (`!f a b c l n x1 y1 s1 t1:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f))) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b))
         (ring_mul f (ring_0 f) y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\ n = ring_0 f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1
        ==> ring_add f (ring_1 f)
             (ring_neg f
               (ring_add f (ring_mul f a (ring_pow f t1 2))
                 (ring_add f
                   (ring_mul f (ring_of_num f 2)
                               (ring_mul f b (ring_mul f t1 s1)))
                   (ring_mul f (ring_of_num f 3)
                               (ring_mul f c (ring_pow f s1 2)))))) =
            ring_0 f`,
  RING_TAC);;

let NFF_TS_S_IDENTITY = prove
 (`!f a b c t s:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        t IN ring_carrier f /\ s IN ring_carrier f /\
        s = ring_add f (ring_pow f t 3)
             (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s))
               (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s 2)))
                 (ring_mul f c (ring_pow f s 3))))
        ==> ring_mul f
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t 2))
                   (ring_add f (ring_mul f b (ring_mul f t s))
                               (ring_mul f c (ring_pow f s 2))))))
             s =
            ring_pow f t 3`,
  RING_TAC);;

let NFF_POINT_IDENTITY = prove
 (`!f a b c x y u:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ u IN ring_carrier f /\
        ring_pow f y 2 =
        ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a (ring_pow f x 2))
                     (ring_add f (ring_mul f b x) c)) /\
        ring_mul f x u = ring_1 f
        ==> ring_mul f (ring_pow f y 2) (ring_pow f u 3) =
            ring_add f (ring_1 f)
             (ring_add f (ring_mul f a u)
               (ring_add f (ring_mul f b (ring_pow f u 2))
                           (ring_mul f c (ring_pow f u 3))))`,
  RING_TAC);;

let NFF_TS_CHORD_SOLVED_LEMMA = prove
 (`!f a b c l n x1 y1 x2 y2 x3:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_pow f y2 2 =
        ring_add f (ring_pow f x2 3)
         (ring_add f (ring_mul f a (ring_pow f x2 2))
                     (ring_add f (ring_mul f b x2) c)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x2))
        ==> ring_mul f (ring_sub f x1 x2)
             (ring_sub f b
               (ring_add f
                 (ring_add f (ring_mul f x1 x2)
                   (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f l n)))) =
            ring_0 f`,
  RING_TAC);;

let NFF_TS_CHORD_SOLVED_B = prove
 (`!f a b c l n x1 y1 x2 y2 x3:A.
        integral_domain f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_pow f y2 2 =
        ring_add f (ring_pow f x2 3)
         (ring_add f (ring_mul f a (ring_pow f x2 2))
                     (ring_add f (ring_mul f b x2) c)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\ ~(x1 = x2) /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x2))
        ==> b = ring_add f
                 (ring_add f (ring_mul f x1 x2)
                   (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f l n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NFF_ID_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f x1 x2:A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    MATCH_MP_TAC NFF_TS_CHORD_SOLVED_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `c:A`; `y1:A`; `y2:A`] THEN NFF_ACC_TAC]);;

let NFF_TS_SOLVED_A = prove
 (`!f a l x1 x2 x3:A.
        a IN ring_carrier f /\ l IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x2))
        ==> a = ring_sub f (ring_pow f l 2)
                           (ring_add f x1 (ring_add f x2 x3))`,
  RING_TAC);;

let NFF_TS_SOLVED_C = prove
 (`!f a b c l n x1 y1 x2 x3:A.
        c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        a = ring_sub f (ring_pow f l 2) (ring_add f x1 (ring_add f x2 x3)) /\
        b = ring_add f
             (ring_add f (ring_mul f x1 x2)
               (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
             (ring_mul f (ring_of_num f 2) (ring_mul f l n))
        ==> c = ring_sub f (ring_pow f n 2)
                           (ring_mul f x1 (ring_mul f x2 x3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let NFF_TS_SOLVED_B_TANGENT = prove
 (`!f a b l n x1 y1 x3:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f))) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b))
         (ring_mul f (ring_0 f) y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x1))
        ==> b = ring_add f
                 (ring_add f (ring_mul f x1 x1)
                   (ring_add f (ring_mul f x1 x3) (ring_mul f x1 x3)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f l n))`,
  RING_TAC);;

let NFF_TS_THIRD = prove
 (`!f a b c l n x1 y1 x2 y2 x3 y3 s1 t1 s2 t2 al be:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\ be IN ring_carrier f /\
        a = ring_sub f (ring_pow f l 2) (ring_add f x1 (ring_add f x2 x3)) /\
        b = ring_add f
             (ring_add f (ring_mul f x1 x2)
               (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
             (ring_mul f (ring_of_num f 2) (ring_mul f l n)) /\
        c = ring_sub f (ring_pow f n 2) (ring_mul f x1 (ring_mul f x2 x3)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        y3 = ring_neg f (ring_add f (ring_mul f l x3) n) /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2 /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> ring_add f (ring_1 f)
             (ring_add f (ring_mul f a al)
               (ring_add f (ring_mul f b (ring_pow f al 2))
                           (ring_mul f c (ring_pow f al 3)))) =
            ring_neg f (ring_mul f (ring_pow f be 3)
                                   (ring_mul f y1 (ring_mul f y2 y3))) /\
            !s3 t3. s3 IN ring_carrier f /\
                    ring_mul f y3 s3 = ring_1 f /\ ring_mul f x3 s3 = t3
                    ==> ring_mul f
                         (ring_add f (ring_1 f)
                           (ring_add f (ring_mul f a al)
                             (ring_add f (ring_mul f b (ring_pow f al 2))
                                         (ring_mul f c (ring_pow f al 3)))))
                         (ring_sub f (ring_sub f t3 t1) t2) =
                        ring_mul f be
                         (ring_add f a
                           (ring_add f
                             (ring_mul f (ring_of_num f 2) (ring_mul f b al))
                             (ring_mul f (ring_of_num f 3)
                                         (ring_mul f c (ring_pow f al 2))))) /\
                        s3 = ring_sub f (ring_mul f al t3) be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rhs o concl))) THEN
  CONJ_TAC THENL [RING_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  CONJ_TAC THEN RING_TAC);;

let NFF_LINE_EQ = prove
 (`!f l n x y:A.
        l IN ring_carrier f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_sub f y (ring_mul f l x) = n
        ==> y = ring_add f (ring_mul f l x) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  RING_TAC);;

let NFF_LINE_EQ2 = prove
 (`!f l n x1 y1 x2 y2:A.
        l IN ring_carrier f /\ x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1 /\
        ring_sub f y1 (ring_mul f l x1) = n
        ==> y2 = ring_add f (ring_mul f l x2) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let NFF_BE_EQ = prove
 (`!f s al t be:A.
        al IN ring_carrier f /\ t IN ring_carrier f /\ be IN ring_carrier f /\
        s = ring_add f (ring_mul f al t) be
        ==> be = ring_sub f s (ring_mul f al t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  RING_TAC);;

let NFF_Y3_EQ = prove
 (`!f l x3 n y3:A.
        l IN ring_carrier f /\ x3 IN ring_carrier f /\ n IN ring_carrier f /\
        y3 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l (ring_0 f)) x3)
                                      n))
              (ring_0 f)
        ==> y3 = ring_neg f (ring_add f (ring_mul f l x3) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  RING_TAC);;

let NFF_D_ZERO = prove
 (`!f d be y1 y2 y3:A.
        be IN ring_carrier f /\ y1 IN ring_carrier f /\ y2 IN ring_carrier f /\
        d = ring_neg f (ring_mul f (ring_pow f be 3)
                                   (ring_mul f y1 (ring_mul f y2 y3)))
        ==> y3 = ring_0 f ==> d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN RING_TAC);;

let NFF_TCOORD_NEG_SUM = prove
 (`!f x1 y1 x2 y2:A.
        field f /\ x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ x1 = x2 /\
        ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f (ring_0 f) x2)
                                                (ring_0 f))) = ring_0 f
        ==> ring_sub f (ring_sub f (ring_0 f) (ring_div f x1 y1))
                       (ring_div f x2 y2) = ring_0 f`,
  FIELD_TAC);;

let NFF_NEG_LEMMA = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> ring_neg f (ring_add f y (ring_add f (ring_mul f (ring_0 f) x)
                                                (ring_0 f))) =
            ring_neg f y /\
            ring_div f x (ring_neg f y) = ring_neg f (ring_div f x y) /\
            ring_inv f (ring_neg f y) = ring_neg f (ring_inv f y)`,
  FIELD_TAC);;

let NFF_UNIQUE_LEMMA = prove
 (`!f x1 y1 x2 y2 s1 s2 t:A.
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\ t IN ring_carrier f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f y2 s2 = ring_1 f /\
        ring_mul f x1 s1 = t /\ ring_mul f x2 s2 = t /\ s1 = s2
        ==> x1 = x2 /\ y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NFF_MUL_LEMMA = prove
 (`!r t3 t tr:A n.
        t3 IN ring_carrier r /\ t IN ring_carrier r /\ tr IN ring_carrier r
        ==> ring_sub r t3 (ring_mul r (ring_of_num r (SUC n)) t) =
            ring_add r (ring_sub r (ring_sub r t3 t) tr)
                       (ring_sub r tr (ring_mul r (ring_of_num r n) t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_of_num] THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] RING_OF_NUM) THEN
  SPEC_TAC(`ring_of_num r n:A`,`m:A`) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let NFF_TCOORD_CARRIER = prove
 (`!k a b c Q:(A#A)option.
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
        ==> nf_ec_tcoord k Q IN ring_carrier k`,
  GEN_TAC THEN REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_tcoord; RING_0] THEN
  SIMP_TAC[NFF_CURVE; RING_DIV]);;

(* ------------------------------------------------------------------------- *)
(* Points with non-P-integral coordinates, and negation.                     *)
(* ------------------------------------------------------------------------- *)

let NFF_PINT_SQUARE = prove
 (`!k:A ring P y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        y IN ring_carrier k /\ nf_pint k P (ring_pow k y 2)
        ==> nf_pint k P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_REWRITE_TAC[nf_pint] THEN
  ASM_CASES_TAC `y:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `nf_pint k P (ring_pow k (y:A) 2)` THEN
  ASM_SIMP_TAC[nf_pint; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_POW; ARITH_EQ; RING_POW] THEN
  INT_ARITH_TAC);;

let NFF_POINT_INT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\ nf_pint k P x
        ==> nf_pint k P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFF_POINT_SETUP_TAC THEN
  MATCH_MP_TAC NFF_PINT_SQUARE THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM NF_PMULT_0] THEN NFF_PMULT_ASM_TAC `0`);;

let NFF_FILT_NONINT = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_ec_filt k P 1 (SOME(x,y))
        ==> ~nf_pint k P y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_filt] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER) THEN
  SUBGOAL_THEN `nf_pmult k P 3 (ring_mul k y (ring_inv k (y:A)))` MP_TAC THENL
   [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3` THEN
  ASM_REWRITE_TAC[ARITH]);;

let NFF_POINT_UNIT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\ ~nf_pint k P x
        ==> ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x < &0 /\
            &2 * dedekind_valuation (ring_of_integers k,k) I P y =
            &3 * dedekind_valuation (ring_of_integers k,k) I P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFF_POINT_SETUP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 k) /\
                dedekind_valuation (ring_of_integers k,k) I P x < &0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[nf_pint] THEN
    REWRITE_TAC[DE_MORGAN_THM; INT_NOT_LE];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_inv k x IN ring_carrier k /\ ~(ring_inv k x = ring_0 k) /\
    ring_mul k x (ring_inv k x) = ring_1 (k:A ring) /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_inv k x) =
    --(dedekind_valuation (ring_of_integers k,k) I P x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV;
                 NUMBER_FIELD_VALUATION_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_inv k (x:A))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_pmult] THEN
    UNDISCH_TAC `dedekind_valuation (ring_of_integers k,k) I P (x:A) < &0` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
   `ring_add k (ring_mul k a (ring_inv k x))
     (ring_add k (ring_mul k b (ring_pow k (ring_inv k x) 2))
                 (ring_mul k c (ring_pow k (ring_inv k (x:A)) 3)))`]
   NF_PMULT_ONE_ADD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    NFF_PMULT_ASM_TAC `1`;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
   `ring_add k (ring_1 k) (ring_add k (ring_mul k a (ring_inv k x))
     (ring_add k (ring_mul k b (ring_pow k (ring_inv k x) 2))
                 (ring_mul k c (ring_pow k (ring_inv k (x:A)) 3))))`]
   NF_PINT_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`;
                 `ring_inv k x:A`] NFF_POINT_IDENTITY) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(lhs(concl th)) = `ring_pow k (ring_0 k:A) 2`)) THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_INV] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
                `dedekind_valuation (ring_of_integers k,k) I (P:A->bool)` o
    check (fun th -> is_eq(concl th) &&
      lhand(lhs(concl th)) = `ring_pow k (y:A) 2`)) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
               RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ] THEN
  INT_ARITH_TAC);;

let NFF_POINT_NONINT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\ ~nf_pint k P x
        ==> ~nf_pint k P y /\ nf_ec_filt k P 1 (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NFF_POINT_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  NFF_POINT_SETUP_TAC THEN
  SUBGOAL_THEN
   `ring_div k x y IN ring_carrier k /\ ~(ring_div k x y = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_div k x y) =
    dedekind_valuation (ring_of_integers k,k) I P x -
    dedekind_valuation (ring_of_integers k,k) I P y /\
    ring_inv k y IN ring_carrier k /\ ~(ring_inv k y = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_inv k y) =
    --(dedekind_valuation (ring_of_integers k,k) I P (y:A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_INV; FIELD_DIV_EQ_0; FIELD_INV_EQ_0;
                 NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_VALUATION_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= dedekind_valuation (ring_of_integers k,k) I P x -
    dedekind_valuation (ring_of_integers k,k) I P (y:A)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`dedekind_valuation (ring_of_integers k,k) I P (x:A) < &0`;
      `&2 * dedekind_valuation (ring_of_integers k,k) I P y =
       &3 * dedekind_valuation (ring_of_integers k,k) I P (x:A)`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[nf_pint; nf_ec_filt; nf_pmult] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY UNDISCH_TAC
   [`&1 <= dedekind_valuation (ring_of_integers k,k) I P x -
     dedekind_valuation (ring_of_integers k,k) I P (y:A)`;
    `dedekind_valuation (ring_of_integers k,k) I P (x:A) < &0`;
    `&2 * dedekind_valuation (ring_of_integers k,k) I P y =
     &3 * dedekind_valuation (ring_of_integers k,k) I P (x:A)`] THEN
  INT_ARITH_TAC);;

let NF_EC_FILT_POINT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y))
        ==> (nf_pint k P x <=> nf_pint k P y) /\
            (nf_ec_filt k P 1 (SOME(x,y)) <=> ~nf_pint k P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NFF_POINT_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NFF_POINT_NONINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `y:A`] NFF_FILT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let NF_EC_FILT_NEG = prove
 (`!k:A ring P nu a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> nf_ec_filt k P nu (ec_neg(k,ring_0 k,a,ring_0 k,b,c) Q) /\
            nf_ec_tcoord k (ec_neg(k,ring_0 k,a,ring_0 k,b,c) Q) =
            ring_neg k (nf_ec_tcoord k Q)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; nf_ec_tcoord;
              nf_ec_filt; RING_NEG_0] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  NFF_POINT_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `y:A`] NFF_NEG_LEMMA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    SUBST1_TAC)) THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; NF_PMULT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The level of a point: s = t^3 / (1 - a t^2 - b t s - c s^2).              *)
(* ------------------------------------------------------------------------- *)

let NFF_S_UNIT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y))
        ==> ?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\
                nf_pint k P (ring_inv k d) /\
                ring_mul k d (ring_inv k y) = ring_pow k (ring_div k x y) 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFF_POINT_SETUP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt]) THEN
  SUBGOAL_THEN
   `ring_inv k y IN ring_carrier k /\ ring_div k x y IN ring_carrier k /\
    ring_mul k y (ring_inv k y) = ring_1 k /\
    ring_mul k x (ring_inv k y) = ring_div k x (y:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
    REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`;
    `ring_inv k y:A`; `ring_div k x y:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ring_div k x y:A`;
    `ring_inv k y:A`] NFF_TS_S_IDENTITY) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k (ring_div k x y) 2))
         (ring_add k (ring_mul k b (ring_mul k (ring_div k x y)
                                               (ring_inv k y)))
                     (ring_mul k c (ring_pow k (ring_inv k (y:A)) 2)))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
               rhs(concl th) = `ring_pow k (ring_div k x y) 3:A`) asl) in
    EXISTS_TAC (lhand(lhs(concl th)))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC);;

let NFF_S_FROM_T = prove
 (`!k:A ring P m a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y)) /\ nf_pmult k P m (ring_div k x y)
        ==> nf_pmult k P (3 * m) (ring_inv k y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NFF_S_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  NFF_POINT_SETUP_TAC THEN
  SUBGOAL_THEN `ring_inv k y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  NFF_SOLVE_TAC `ring_inv k y:A` THEN NFF_PMULT_ASM_TAC `m:num`);;

let NF_EC_FILT_LEVEL = prove
 (`!k:A ring P nu a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y)) /\ nf_pmult k P nu (ring_div k x y)
        ==> nf_ec_filt k P nu (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `x:A`; `y:A`] NFF_S_FROM_T) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  REWRITE_TAC[nf_ec_filt] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `nf_ec_filt k P 1 (SOME(x:A,y))` THEN
  SIMP_TAC[nf_ec_filt]);;

let NF_EC_FILT_MAXLEVEL = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y))
        ==> ~(ring_div k x y = ring_0 k) /\
            ?nu. 1 <= nu /\ nf_ec_filt k P nu (SOME(x,y)) /\
                 ~nf_pmult k P (nu + 1) (ring_div k x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NFF_S_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt] o
    check (fun th -> concl th = `nf_ec_filt k P 1 (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN `~(ring_div k x y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_pow k (ring_div k x y) 3:A`)) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_div k x y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  UNDISCH_TAC `nf_pmult k P 1 (ring_div k x (y:A))` THEN
  ASM_REWRITE_TAC[nf_pmult] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. dedekind_valuation (ring_of_integers k,k) I P
                (ring_div k x (y:A)) = &n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN
    UNDISCH_TAC `&1 <= dedekind_valuation (ring_of_integers k,k) I P
                 (ring_div k x (y:A))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN
  UNDISCH_TAC `&1 <= dedekind_valuation (ring_of_integers k,k) I P
               (ring_div k x (y:A))` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_ADD] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `~(n + 1 <= n)`] THEN
  MATCH_MP_TAC NF_EC_FILT_LEVEL THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN
  ASM_REWRITE_TAC[nf_pmult; INT_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Addition: the third intersection of the line s = al t + be.               *)
(* ------------------------------------------------------------------------- *)

let NFF_CORE = prove
 (`!k:A ring P nu a b c t1 t2 al be x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P nu t1 /\ nf_pmult k P nu t2 /\
        nf_pmult k P (3 * nu) be /\ nf_pmult k P (2 * nu) al /\
        x3 IN ring_carrier k /\ y3 IN ring_carrier k /\
        (y3 = ring_0 k
         ==> ring_add k (ring_1 k)
              (ring_add k (ring_mul k a al)
                (ring_add k (ring_mul k b (ring_pow k al 2))
                            (ring_mul k c (ring_pow k al 3)))) = ring_0 k) /\
        (~(y3 = ring_0 k)
         ==> ring_mul k
              (ring_add k (ring_1 k)
                (ring_add k (ring_mul k a al)
                  (ring_add k (ring_mul k b (ring_pow k al 2))
                              (ring_mul k c (ring_pow k al 3)))))
              (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2) =
             ring_mul k be
              (ring_add k a
                (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b al))
                  (ring_mul k (ring_of_num k 3)
                              (ring_mul k c (ring_pow k al 2))))) /\
             ring_inv k y3 = ring_sub k (ring_mul k al (ring_div k x3 y3)) be)
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (3 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`t1:A`; `t2:A`; `al:A`; `be:A`] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * nu)
     (ring_add k (ring_mul k a al)
       (ring_add k (ring_mul k b (ring_pow k al 2))
                   (ring_mul k c (ring_pow k (al:A) 3))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `ring_add k (ring_mul k a al)
       (ring_add k (ring_mul k b (ring_pow k al 2))
                   (ring_mul k c (ring_pow k (al:A) 3)))`] NFF_UNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * nu` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `1 <= nu` THEN ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(y3:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_imp(concl th) && not(is_neg(lhand(concl th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_div k x3 y3 IN ring_carrier (k:A ring) /\
                ring_inv k y3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (3 * nu)
     (ring_sub k (ring_sub k (ring_div k x3 y3) t1) (t2:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
      `ring_add k (ring_1 k)
        (ring_add k (ring_mul k a al)
          (ring_add k (ring_mul k b (ring_pow k al 2))
                      (ring_mul k c (ring_pow k (al:A) 3))))`;
      `ring_sub k (ring_sub k (ring_div k x3 y3) t1) (t2:A)`;
      `ring_mul k be
        (ring_add k a
          (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b al))
            (ring_mul k (ring_of_num k 3)
                        (ring_mul k c (ring_pow k (al:A) 2)))))`]
      NFF_FIELD_SOLVE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC THEN NFF_PMULT_ASM_TAC `nu:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P nu (ring_div k x3 (y3:A))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k x3 y3 =
      ring_add k (ring_add k
        (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2) t1) (t2:A)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `t1 IN ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `t2 IN ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `ring_div k x3 y3 IN ring_carrier (k:A ring)` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      NFF_PMULT_ASM_TAC `nu:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (ring_inv k (y3:A))` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_inv k (y3:A)`)) THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  REWRITE_TAC[nf_ec_filt] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let NFF_ADD_TANGENT = prove
 (`!k:A ring P nu a b c x1 y1 t1 s1 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        l IN ring_carrier k /\
        ring_mul k l
         (ring_add k (ring_mul k (ring_of_num k 2) y1)
                     (ring_add k (ring_mul k (ring_0 k) x1) (ring_0 k))) =
        ring_sub k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
           (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a x1)) b))
         (ring_mul k (ring_0 k) y1) /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k (ring_0 k) l))
                        (ring_add k a (ring_add k x1 x1)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l (ring_0 k)) x3)
                                      n))
              (ring_0 k)
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (3 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t1)`,
  let tacA = MATCH_MP_TAC NFF_TS_SOLVED_A THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC NFF_TS_SOLVED_B_TANGENT THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacC = MATCH_MP_TAC NFF_TS_SOLVED_C THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB]
  and tacY = MATCH_MP_TAC NFF_Y3_EQ THEN NFF_ACC_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`t1:A`; `s1:A`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]) THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `1 <= nu` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k t1 2))
         (ring_add k
           (ring_mul k (ring_of_num k 2) (ring_mul k b (ring_mul k t1 s1)))
           (ring_mul k (ring_of_num k 3)
                       (ring_mul k c (ring_pow k (s1:A) 2))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `y1 = ring_add k (ring_mul k l x1) (n:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                   `y1:A`; `s1:A`; `t1:A`] NFF_TS_TANGENT_ZERO) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                 `y1:A`; `s1:A`; `t1:A`; `be:A`; `al:A`]
    NFF_TS_TANGENT_ALPHA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (2 * nu) (al:A)` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `al:A` THEN NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (be:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                 `y1:A`; `x1:A`; `y1:A`; `x3:A`; `y3:A`; `s1:A`; `t1:A`;
                 `s1:A`; `t1:A`; `al:A`; `be:A`] NFF_TS_THIRD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacC; tacY];
    STRIP_TAC] THEN
  MATCH_MP_TAC NFF_CORE THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`; `al:A`; `be:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC NFF_D_ZERO THEN
    MAP_EVERY EXISTS_TAC [`be:A`; `y1:A`; `y1:A`] THEN NFF_ACC_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
      REWRITE_TAC[ring_div]]]);;

let NFF_UNIQUE = prove
 (`!k:A ring P a b c x1 y1 x2 y2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x2,y2)) /\
        nf_ec_filt k P 1 (SOME(x1,y1)) /\ nf_ec_filt k P 1 (SOME(x2,y2)) /\
        ring_div k x1 y1 = ring_div k x2 y2
        ==> x1 = x2 /\ y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE])) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt])) THEN
  SUBGOAL_THEN
   `ring_inv k y1 IN ring_carrier k /\ ring_inv k y2 IN ring_carrier k /\
    ring_div k x1 y1 IN ring_carrier k /\
    ring_mul k y1 (ring_inv k y1) = ring_1 k /\
    ring_mul k y2 (ring_inv k y2) = ring_1 k /\
    ring_mul k x1 (ring_inv k y1) = ring_div k x1 y1 /\
    ring_mul k x2 (ring_inv k y2) = ring_div k x1 (y1:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
    ASM_REWRITE_TAC[GSYM ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k y1 = ring_inv k (y2:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`;
      `ring_inv k y1:A`; `ring_div k x1 y1:A`] NFF_TS_CURVE) THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x2:A`; `y2:A`;
      `ring_inv k y2:A`; `ring_div k x1 y1:A`] NFF_TS_CURVE) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ring_div k x1 y1:A`;
      `ring_inv k y1:A`; `ring_inv k y2:A`] NFF_TS_SAME) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `nf_pmult k P 1
       (ring_neg k
         (ring_add k (ring_mul k a (ring_pow k (ring_div k x1 y1) 2))
           (ring_add k
             (ring_mul k b (ring_mul k (ring_div k x1 y1)
                                       (ring_add k (ring_inv k y1)
                                                   (ring_inv k y2))))
             (ring_mul k c
               (ring_add k (ring_pow k (ring_inv k y1) 2)
                 (ring_add k (ring_mul k (ring_inv k y1) (ring_inv k y2))
                             (ring_pow k (ring_inv k (y2:A)) 2)))))))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `ring_div k x1 (y1:A)` &&
        rhs(concl th) = `ring_div k x2 (y2:A)`)) THEN
      NFF_PMULT_ASM_TAC `1`;
      ALL_TAC] THEN
    NFF_UNIT_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`k:A ring`; lhand(lhs(lhand w));
                                  rand(lhs(lhand w))]
                     INTEGRAL_DOMAIN_MUL_EQ_0)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC NFF_UNIQUE_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `ring_inv k y1:A`; `ring_inv k y2:A`;
    `ring_div k x1 y1:A`] THEN
  NFF_ACC_TAC);;

let NFF_ADD_CHORD = prove
 (`!k:A ring P nu a b c x1 y1 t1 s1 x2 y2 t2 s2 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x2,y2)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        ~(y2 = ring_0 k) /\ ring_div k x2 y2 = t2 /\ ring_inv k y2 = s2 /\
        nf_pmult k P nu t2 /\ nf_pmult k P (3 * nu) s2 /\
        ~(x1 = x2) /\ l IN ring_carrier k /\
        ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 y1 /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k (ring_0 k) l))
                        (ring_add k a (ring_add k x1 x2)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l (ring_0 k)) x3)
                                      n))
              (ring_0 k)
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (3 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2)`,
  let tacL1 = MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC
  and tacL2 = MATCH_MP_TAC NFF_LINE_EQ2 THEN
              MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacA = MATCH_MP_TAC NFF_TS_SOLVED_A THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC NFF_TS_CHORD_SOLVED_B THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `c:A`; `y1:A`; `y2:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  let tacC = MATCH_MP_TAC NFF_TS_SOLVED_C THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacL1]
  and tacY = MATCH_MP_TAC NFF_Y3_EQ THEN NFF_ACC_TAC in
  let tacS = REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`t1:A`; `s1:A`; `t2:A`; `s2:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE])) THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring) /\
                ring_mul k y2 s2 = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A) /\ ring_mul k x2 s2 = (t2:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"; "t2"; "s2"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A) /\
                nf_pmult k P 1 (t2:A) /\ nf_pmult k P 3 (s2:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`;
      EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `1 <= nu` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                   `s1:A`; `t1:A`; `s2:A`; `t2:A`] NFF_TS_LINE0) THEN
    ANTS_TAC THENL [tacS; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x1:A`;
                   `y1:A`; `x2:A`; `y2:A`] NFF_UNIQUE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[NFF_CURVE] THEN NFF_ACC_TAC;
        REWRITE_TAC[NFF_CURVE] THEN NFF_ACC_TAC;
        REWRITE_TAC[nf_ec_filt] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[nf_ec_filt] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x2:A`; `y2:A`; `s2:A`; `t2:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                 `s1:A`; `t1:A`; `s2:A`; `t2:A`] NFF_TS_T_NE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`;
                 `s1:A`; `t1:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x2:A`; `y2:A`;
                 `s2:A`; `t2:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `al:A`; `be:A`;
                 `t1:A`; `t2:A`; `s1:A`; `s2:A`] NFF_TS_CHORD_ALPHA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k t1 2))
         (ring_add k
           (ring_mul k b (ring_mul k t1 (ring_add k s1 s2)))
           (ring_mul k c
             (ring_add k (ring_pow k s1 2)
               (ring_add k (ring_mul k s1 s2) (ring_pow k (s2:A) 2)))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `nf_pmult k P (2 * nu) (al:A)` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `al:A` THEN NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (be:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                 `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`; `s1:A`; `t1:A`;
                 `s2:A`; `t2:A`; `al:A`; `be:A`] NFF_TS_THIRD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacC; tacY; tacL1; tacL2];
    STRIP_TAC] THEN
  MATCH_MP_TAC NFF_CORE THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`; `al:A`; `be:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC NFF_D_ZERO THEN
    MAP_EVERY EXISTS_TAC [`be:A`; `y1:A`; `y2:A`] THEN NFF_ACC_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
      REWRITE_TAC[ring_div]]]);;

let NF_EC_FILT_ADD = prove
 (`!k:A ring P nu a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        nf_ec_filt k P nu Q1 /\ nf_ec_filt k P nu Q2
        ==> nf_ec_filt k P nu (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (ring_sub k
                 (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2))
                 (nf_ec_tcoord k Q1))
               (nf_ec_tcoord k Q2))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v)) [`Q2:(A#A)option`; `Q1:(A#A)option`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
              nf_ec_tcoord; CONJUNCT1 nf_ec_filt] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_SUB_RZERO; RING_0; NF_PMULT_ZERO];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_SUB_REFL; RING_DIV; RING_0;
                 NF_PMULT_ZERO];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_SUB_REFL; RING_DIV; RING_0;
                 NF_PMULT_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier k /\ y1 IN ring_carrier k /\
                (x2:A) IN ring_carrier k /\ y2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NFF_CURVE]; ALL_TAC] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k (ring_0 k) x2)
                                             (ring_0 k))) = ring_0 (k:A ring)`
  THENL
   [SUBGOAL_THEN `ec_add(k:A ring,ring_0 k,a,ring_0 k,b,c)
                   (SOME(x1:A,y1)) (SOME(x2,y2)) = NONE` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; ALL_TAC] THEN
    REWRITE_TAC[nf_ec_filt; nf_ec_tcoord] THEN
    MP_TAC(ISPECL [`k:A ring`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      NFF_TCOORD_NEG_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[nf_ec_tcoord] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 nf_ec_filt]) THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC NFF_ADD_TANGENT THEN
    MAP_EVERY EXISTS_TAC
     [`a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`; `ring_inv k y1:A`; `l:A`;
      `ring_sub k y1 (ring_mul k l x1):A`;
      `ring_inv k (ring_sub k y1 (ring_mul k l x1)):A`;
      `ring_neg k (ring_mul k l
         (ring_inv k (ring_sub k y1 (ring_mul k l x1)))):A`]
    THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC NFF_ADD_CHORD THEN
    MAP_EVERY EXISTS_TAC
     [`a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`; `ring_inv k y1:A`;
      `x2:A`; `y2:A`; `ring_inv k y2:A`; `l:A`;
      `ring_sub k y1 (ring_mul k l x1):A`;
      `ring_inv k (ring_sub k y1 (ring_mul k l x1)):A`;
      `ring_neg k (ring_mul k l
         (ring_inv k (ring_sub k y1 (ring_mul k l x1)))):A`]
    THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Multiples; E_1 has no nonzero points of finite order when e = 1.          *)
(* ------------------------------------------------------------------------- *)

let NFF_MUL = prove
 (`!k:A ring P nu a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_ec_filt k P nu
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
               (ring_mul k (ring_of_num k n) (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_TCOORD_CARRIER) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 nf_ec_filt; nf_ec_tcoord;
                RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_0; NF_PMULT_ZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
     `Q:(A#A)option`;
     `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) n`]
    NF_EC_FILT_ADD) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q
       (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q
       (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) n))`;
    `nf_ec_tcoord k (Q:(A#A)option)`;
    `nf_ec_tcoord k
       (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) n)`;
    `n:num`] NFF_MUL_LEMMA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NFF_TCOORD_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  NFF_PMULT_ASM_TAC `nu:num`);;

let NF_EC_FILT_MUL = prove
 (`!k:A ring P nu a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> nf_ec_filt k P nu
              (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
               (ring_mul k (ring_of_num k n) (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `n:num`] NFF_MUL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; SIMP_TAC[]]);;

let NFF_MULT_NONE = prove
 (`!k:A ring P nu a b c x y m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P nu (SOME(x,y)) /\
        group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (SOME(x,y)) m = NONE
        ==> nf_pmult k P (3 * nu) (ring_mul k (ring_of_num k m)
                                              (ring_div k x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `SOME(x:A,y:A)`; `m:num`] NFF_MUL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ASM_REWRITE_TAC[nf_ec_tcoord]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN `ring_div k x y IN ring_carrier (k:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_OF_NUM) THEN
  SPEC_TAC(`ring_div k x y:A`,`t:A`) THEN
  SPEC_TAC(`ring_of_num k m:A`,`u:A`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let NF_EC_FILT_COPRIME_MULT = prove
 (`!k:A ring P a b c Q m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        nf_ec_filt k P 1 Q /\ ~(Q = NONE) /\
        ~(ring_char(nf_residue_field k P) divides m)
        ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q m = NONE)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `x:A`; `y:A`; `m:num`] NFF_MULT_NONE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `3 * nu`; `ring_of_num k m:A`;
                 `ring_div k x y:A`] NF_PMULT_UNIT_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; GSYM NF_PMULT_0; NF_PMULT_NUM];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  UNDISCH_TAC `~nf_pmult k P (nu + 1) (ring_div k x (y:A))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
  EXISTS_TAC `3 * nu` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `1 <= nu` THEN ARITH_TAC);;

let NF_EC_FILT_PRIME_MULT = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        nf_ec_filt k P 1 Q /\ ~(Q = NONE)
        ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                        (ring_char(nf_residue_field k P)) = NONE)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `x:A`; `y:A`; `ring_char(nf_residue_field k (P:A->bool))`]
    NFF_MULT_NONE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE] o
    check (fun th -> concl th =
     `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN
   `ring_of_num k (ring_char(nf_residue_field k P)) IN ring_carrier k /\
    ~(ring_of_num k (ring_char(nf_residue_field k P)) = ring_0 (k:A ring)) /\
    ring_div k x y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; RING_DIV] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (k:A ring)`)) THEN
    REWRITE_TAC[DIVIDES_ZERO] THEN MATCH_MP_TAC PRIME_IMP_NZ THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `nf_pmult k P (3 * nu)
     (ring_mul k (ring_of_num k (ring_char(nf_residue_field k P)))
                 (ring_div k x (y:A)))` THEN
  UNDISCH_TAC `~nf_pmult k P (nu + 1) (ring_div k x (y:A))` THEN
  ASM_SIMP_TAC[nf_pmult; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  UNDISCH_TAC `1 <= nu` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  INT_ARITH_TAC);;

let NF_EC_FILT_TORSION = prove
 (`!k:A ring P a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(n = 0) /\ group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n = NONE
        ==> Q = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                   `c:A`] EC_GROUP_NONSINGULAR) THEN
    ASM_REWRITE_TAC[RING_0; ec_nonsingular] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\m. ~(m = 0) /\
          group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q m =
          (NONE:(A#A)option)` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
   [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[TAUT `~((p /\ q) /\ r) <=> p /\ q ==> ~r`] THEN STRIP_TAC THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  ASM_CASES_TAC `ring_char(nf_residue_field k (P:A->bool)) divides m` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m':num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    EXISTS_TAC `m':num` THEN
    SUBGOAL_THEN `~(m' = 0) /\ 2 <= ring_char(nf_residue_field k (P:A->bool))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MULT_CLAUSES; PRIME_GE_2]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE
       `m' < p * m' <=> 1 * m' < p * m'`] THEN
      ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
      UNDISCH_TAC `2 <= ring_char(nf_residue_field k (P:A->bool))` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                   `Q:(A#A)option`; `m':num`] NFF_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
      `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) m'`]
      NF_EC_FILT_PRIME_MULT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)`;
                   `Q:(A#A)option`; `m':num`;
                   `ring_char(nf_residue_field k (P:A->bool))`]
      GROUP_POW_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                   `Q:(A#A)option`; `m:num`] NF_EC_FILT_COPRIME_MULT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction of points (ecreduce.ml): the curve, negation, addition (both    *)
(* points outside E_1, one inside, both inside), the homomorphism and its    *)
(* kernel; NFR_RESIDUE_RULE computes residues of ring polynomials.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Closure of P-integrality and the residue map under ring operations.       *)
(* ------------------------------------------------------------------------- *)

let NFR_RESIDUE_CLAUSES = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (nf_pint k P (ring_0 k) /\
             nf_residue k P (ring_0 k) = ring_0(nf_residue_field k P)) /\
            (nf_pint k P (ring_1 k) /\
             nf_residue k P (ring_1 k) = ring_1(nf_residue_field k P)) /\
            (!n. nf_pint k P (ring_of_num k n) /\
                 nf_residue k P (ring_of_num k n) =
                 ring_of_num (nf_residue_field k P) n) /\
            (!x x'. nf_pint k P x /\ nf_residue k P x = x'
                    ==> nf_pint k P (ring_neg k x) /\
                        nf_residue k P (ring_neg k x) =
                        ring_neg (nf_residue_field k P) x') /\
            (!n x x'. nf_pint k P x /\ nf_residue k P x = x'
                      ==> nf_pint k P (ring_pow k x n) /\
                          nf_residue k P (ring_pow k x n) =
                          ring_pow (nf_residue_field k P) x' n) /\
            (!x x' y y'. (nf_pint k P x /\ nf_residue k P x = x') /\
                         (nf_pint k P y /\ nf_residue k P y = y')
                         ==> nf_pint k P (ring_add k x y) /\
                             nf_residue k P (ring_add k x y) =
                             ring_add (nf_residue_field k P) x' y') /\
            (!x x' y y'. (nf_pint k P x /\ nf_residue k P x = x') /\
                         (nf_pint k P y /\ nf_residue k P y = y')
                         ==> nf_pint k P (ring_sub k x y) /\
                             nf_residue k P (ring_sub k x y) =
                             ring_sub (nf_residue_field k P) x' y') /\
            (!x x' y y'. (nf_pint k P x /\ nf_residue k P x = x') /\
                         (nf_pint k P y /\ nf_residue k P y = y')
                         ==> nf_pint k P (ring_mul k x y) /\
                             nf_residue k P (ring_mul k x y) =
                             ring_mul (nf_residue_field k P) x' y')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PINT_CLOSED) THEN
  ASM_SIMP_TAC[NF_RESIDUE_0; NF_RESIDUE_1; NF_RESIDUE_NUM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  ASM_SIMP_TAC[NF_RESIDUE_NEG; NF_RESIDUE_POW; NF_RESIDUE_ADD;
               NF_RESIDUE_SUB; NF_RESIDUE_MUL]);;

(* NFR_RESIDUE_RULE hth ths tm, for hth = |- number_field k /\              *)
(* prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}), facts ths of the *)
(* form |- nf_pint k P v and a ring polynomial tm over k in the atoms v,     *)
(* returns |- nf_pint k P tm /\ nf_residue k P tm = tm' with tm' the         *)
(* corresponding expression over nf_residue_field k P. Facts are only used   *)
(* for subterms that cannot be decomposed further.                           *)

let NFR_RESIDUE_RULE =
  fun hth ths ->
    let cth = MATCH_MP NFR_RESIDUE_CLAUSES hth in
    let c_0,cth = CONJ_PAIR cth in
    let c_1,cth = CONJ_PAIR cth in
    let c_num,cth = CONJ_PAIR cth in
    let c_neg,cth = CONJ_PAIR cth in
    let c_pow,cth = CONJ_PAIR cth in
    let c_add,cth = CONJ_PAIR cth in
    let c_sub,c_mul = CONJ_PAIR cth in
    let k = rand(concl(CONJUNCT1 hth)) in
    let res = rator(lhs(concl(CONJUNCT2 c_0))) in
    let rec mterm tm =
      try match tm with
            Comb(Const("ring_0",_),r) when r = k -> c_0
          | Comb(Const("ring_1",_),r) when r = k -> c_1
          | Comb(Comb(Const("ring_of_num",_),r),n) when r = k -> SPEC n c_num
          | Comb(Comb(Const("ring_neg",_),r),s) when r = k ->
              MATCH_MP c_neg (mterm s)
          | Comb(Comb(Comb(Const("ring_pow",_),r),s),n) when r = k ->
              MATCH_MP (SPEC n c_pow) (mterm s)
          | Comb(Comb(Comb(Const("ring_add",_),r),s),t) when r = k ->
              MATCH_MP c_add (CONJ (mterm s) (mterm t))
          | Comb(Comb(Comb(Const("ring_sub",_),r),s),t) when r = k ->
              MATCH_MP c_sub (CONJ (mterm s) (mterm t))
          | Comb(Comb(Comb(Const("ring_mul",_),r),s),t) when r = k ->
              MATCH_MP c_mul (CONJ (mterm s) (mterm t))
          | _ -> fail()
      with Failure _ ->
        try CONJ (find (fun th -> rand(concl th) = tm) ths)
                 (REFL(mk_comb(res,tm)))
        with Failure _ ->
          failwith ("NFR_RESIDUE_RULE: no fact for "^string_of_term tm) in
    mterm;;

(* Curried forms of NF_RESIDUE_EQ_0 and NF_RESIDUE_EQ for the tactics.       *)

let NFR_RESIDUE_EQ_0 = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> !x. nf_pint k P x
                ==> (nf_residue k P x = ring_0(nf_residue_field k P) <=>
                     nf_pmult k P 1 x)`,
  MESON_TAC[NF_RESIDUE_EQ_0]);;

let NFR_RESIDUE_EQ = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> !x y. nf_pint k P x /\ nf_pint k P y
                  ==> (nf_residue k P x = nf_residue k P y <=>
                       nf_pmult k P 1 (ring_sub k x y))`,
  MESON_TAC[NF_RESIDUE_EQ]);;

(* The standing hypotheses on k and P, found among the assumptions.          *)

let NFR_HYPS (asl:(string*thm)list) =
  let fnd pat = snd(find (fun (_,th) -> can (term_match [] pat) (concl th))
                         asl) in
  let th1 = fnd `number_field (k:A ring)` in
  let k = rand(concl th1) in
  let th2 = find (fun th -> can (term_match [] `prime_ideal (r:A ring) P`)
                                (concl th) &&
                            rand(rator(concl th)) =
                            mk_icomb(`ring_of_integers:A ring->A ring`,k))
                 (map snd asl) in
  let pp = rand(concl th2) in
  let th3 = find (fun th -> can (term_match [] `~((P:A->bool) = {x})`)
                                (concl th) &&
                            lhs(rand(concl th)) = pp)
                 (map snd asl) in
  CONJ th1 (CONJ th2 th3);;

let NFR_PINT_FACTS (asl:(string*thm)list) =
  filter (fun th -> can (term_match [] `nf_pint (k:A ring) P x`) (concl th))
         (map snd asl);;

(* NFR_CARRIER_TAC adds x IN ring_carrier k for the nf_pint assumptions.     *)

let NFR_CARRIER_TAC : tactic =
  fun (asl,w as gl) ->
    let ths = mapfilter (MATCH_MP NFF_PINT_CARRIER) (NFR_PINT_FACTS asl) in
    let new_ths = filter (fun th -> not(exists (fun (_,th') ->
                            concl th' = concl th) asl)) ths in
    MAP_EVERY ASSUME_TAC new_ths gl;;

(* NFR_PINT_TAC proves nf_pint k P tm from the nf_pint assumptions;          *)
(* NFR_RESIDUE_TAC ths rewrites the residues nf_residue k P tm in the goal;  *)
(* NFR_RESIDUE_FOLD_TAC tms folds the expansions of the terms tms over the   *)
(* residue field back into nf_residue k P tm; NFR_RESIDUE_EQ_TAC turns       *)
(* equations nf_residue k P s = nf_residue k P t and                         *)
(* nf_residue k P s = ring_0(nf_residue_field k P) into nf_pmult k P 1       *)
(* statements.                                                               *)

let NFR_PINT_TAC : tactic =
  fun (asl,w as gl) ->
    ACCEPT_TAC(CONJUNCT1(NFR_RESIDUE_RULE (NFR_HYPS asl) (NFR_PINT_FACTS asl)
                          (rand w))) gl;;

let NFR_RESIDUE_TAC ths : tactic =
  fun (asl,w as gl) ->
    let hth = NFR_HYPS asl in
    let facts = NFR_PINT_FACTS asl @ ths in
    let tms = find_terms (fun t -> is_comb t && is_comb(rator t) &&
                                   is_comb(rator(rator t)) &&
                                   is_const(rator(rator(rator t))) &&
                                   fst(dest_const(rator(rator(rator t)))) =
                                   "nf_residue" &&
                                   not(is_var(rand t))) w in
    let rths = mapfilter (NFR_RESIDUE_RULE hth facts o rand) tms in
    (MP_TAC(end_itlist CONJ rths) THEN
     REWRITE_TAC[IMP_CONJ] THEN REPEAT(DISCH_THEN(fun th ->
       if is_eq(concl th) then SUBST1_TAC th else ASSUME_TAC th))) gl;;

let NFR_RESIDUE_FOLD_TAC tms : tactic =
  fun (asl,w as gl) ->
    let hth = NFR_HYPS asl in
    let facts = NFR_PINT_FACTS asl in
    let ths = map (fun t -> GSYM(CONJUNCT2(NFR_RESIDUE_RULE hth facts t)))
                  tms in
    EVERY (map (fun th -> GEN_REWRITE_TAC DEPTH_CONV [th]) ths) gl;;

let NFR_RESIDUE_EQ_TAC : tactic =
  let is_res t = is_comb t && is_comb(rator t) && is_comb(rator(rator t)) &&
                 is_const(rator(rator(rator t))) &&
                 fst(dest_const(rator(rator(rator t)))) = "nf_residue" in
  let is_res0 t = is_comb t && is_const(rator t) &&
                  fst(dest_const(rator t)) = "ring_0" &&
                  is_comb(rand t) && is_comb(rator(rand t)) &&
                  is_const(rator(rator(rand t))) &&
                  fst(dest_const(rator(rator(rand t)))) = "nf_residue_field" in
  fun (asl,w as gl) ->
    let hth = NFR_HYPS asl in
    let facts = NFR_PINT_FACTS asl in
    let pint t = CONJUNCT1(NFR_RESIDUE_RULE hth facts t) in
    let eqs = find_terms (fun t -> is_eq t && is_res(lhs t) &&
                                   (is_res0(rhs t) || is_res(rhs t))) w in
    let mk t =
      if is_res0(rhs t) then
        MP (ISPEC (rand(lhand t)) (MATCH_MP NFR_RESIDUE_EQ_0 hth))
           (pint(rand(lhand t)))
      else
        MP (ISPECL [rand(lhand t); rand(rhs t)]
                   (MATCH_MP NFR_RESIDUE_EQ hth))
           (CONJ (pint(rand(lhand t))) (pint(rand(rhs t)))) in
    REWRITE_TAC (mapfilter mk eqs) gl;;

(* NFR_PMULT_TAC nu proves nf_pmult k P n tm with NF_PMULT_TAC, taking the  *)
(* standing hypotheses and the nf_pmult and nf_pint facts from the           *)
(* assumptions (nf_pmult facts first, as whole subterms are looked up        *)
(* before decomposing).                                                      *)

let NFR_PMULT_TAC nu : tactic =
  fun (asl,w as gl) ->
    let pm = filter (fun th -> can (term_match [] `nf_pmult (k:A ring) P n x`)
                                   (concl th)) (map snd asl) in
    NF_PMULT_TAC nu (NFR_HYPS asl) (pm @ NFR_PINT_FACTS asl) gl;;

(* ------------------------------------------------------------------------- *)
(* Reduction of the discriminant, of points, of the curve equation and of    *)
(* negation (any Weierstrass model with P-integral coefficients).            *)
(* ------------------------------------------------------------------------- *)

let NF_EC_REDUCE_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6
        ==> nf_pint k P (ec_disc(k,a1,a2,a3,a4,a6)) /\
            ec_disc(nf_residue_field k P,
                    nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                    nf_residue k P a4,nf_residue k P a6) =
            nf_residue k P (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  W(fun (asl,w) ->
    MP_TAC(NFR_RESIDUE_RULE (NFR_HYPS asl) (NFR_PINT_FACTS asl)
            (rand(lhand w)))) THEN
  SIMP_TAC[]);;

let NFR_EC_REDUCE_SOME = prove
 (`!k:A ring P x y.
        nf_pint k P x /\ nf_pint k P y
        ==> nf_ec_reduce k P (SOME(x,y)) =
            SOME(nf_residue k P x,nf_residue k P y)`,
  SIMP_TAC[nf_ec_reduce]);;

let NFR_EC_REDUCE_CURVE_POINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\ nf_pint k P x /\ nf_pint k P y /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_curve(nf_residue_field k P,
                     nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                     nf_residue k P a4,nf_residue k P a6)
                    (SOME(nf_residue k P x,nf_residue k P y))`,
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NF_RESIDUE] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `nf_residue (k:A ring) P` o
    check (is_eq o concl)) THEN
  NFR_RESIDUE_TAC[] THEN REWRITE_TAC[]);;

let NF_EC_REDUCE_CURVE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) Q
        ==> ec_curve(nf_residue_field k P,
                     nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                     nf_residue k P a4,nf_residue k P a6)
                    (nf_ec_reduce k P Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[nf_ec_reduce; ec_curve] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC NFR_EC_REDUCE_CURVE_POINT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ec_curve]]);;

let NF_EC_REDUCE_NEG = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) Q
        ==> nf_ec_reduce k P (ec_neg(k,a1,a2,a3,a4,a6) Q) =
            ec_neg(nf_residue_field k P,
                   nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[nf_ec_reduce; ec_neg] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
  NFR_CARRIER_TAC THEN
  ASM_CASES_TAC `nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[ec_neg] THEN
  ASM_CASES_TAC `nf_pint k P (y:A)` THEN ASM_REWRITE_TAC[ec_neg] THENL
   [SUBGOAL_THEN
     `nf_pint k P (ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x)
                                                        (a3:A))))`
    ASSUME_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN NFR_RESIDUE_TAC[] THEN
    REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    UNDISCH_TAC `~nf_pint k P (y:A)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(y:A) = ring_sub k
               (ring_sub k (ring_neg k (ring_neg k (ring_add k y
                  (ring_add k (ring_mul k a1 x) a3)))) (ring_mul k a1 x)) a3`
    SUBST1_TAC THENL [RING_TAC; NFR_PINT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts for the reduction of sums.                                *)
(* ------------------------------------------------------------------------- *)

let NFR_PMULT_SUB_SYM = prove
 (`!k:A ring P n x y.
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> (nf_pmult k P n (ring_sub k x y) <=>
             nf_pmult k P n (ring_sub k y x))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  ASM_SIMP_TAC[RING_NEG_SUB]);;

let NFR_PINT_NONINT = prove
 (`!k:A ring P l.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        l IN ring_carrier k /\ ~nf_pint k P l
        ==> ~(l = ring_0 k) /\ nf_pmult k P 1 (ring_inv k l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_pint; nf_pmult] THEN
  ASM_CASES_TAC `(l:A) IN ring_carrier k` THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_INV] THEN DISJ2_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INV] THEN ASM_INT_ARITH_TAC);;

let NFR_QUADRATIC_IDENTITY = prove
 (`!r l u a m:A.
        l IN ring_carrier r /\ u IN ring_carrier r /\
        a IN ring_carrier r /\ m IN ring_carrier r /\
        ring_mul r l u = ring_1 r
        ==> ring_1 r =
            ring_add r
             (ring_sub r
               (ring_mul r
                 (ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r a l)) m)
                 (ring_pow r u 2))
               (ring_mul r a u))
             (ring_mul r m (ring_pow r u 2))`,
  RING_TAC);;

let NFR_PINT_QUADRATIC_NONINT = prove
 (`!k:A ring P l a m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        l IN ring_carrier k /\ ~nf_pint k P l /\ nf_pint k P a /\
        nf_pint k P m
        ==> ~nf_pint k P
              (ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k a l)) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `l:A`] NFR_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `ring_inv k l:A`; `a:A`; `m:A`]
    NFR_QUADRATIC_IDENTITY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
  DISCH_THEN SUBST1_TAC THEN NFR_PMULT_TAC `1`);;

let NFR_RESIDUE_SLOPE = prove
 (`!k:A ring P l d n l'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        l IN ring_carrier k /\ nf_pint k P d /\ ~nf_pmult k P 1 d /\
        nf_pint k P n /\ ring_mul k l d = n /\
        l' IN ring_carrier(nf_residue_field k P) /\
        ring_mul (nf_residue_field k P) l' (nf_residue k P d) =
        nf_residue k P n
        ==> nf_pint k P l /\ nf_residue k P l = l'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n:A`)) THEN
  SUBGOAL_THEN `nf_pint k P (l:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `d:A`; `l:A`]
      NF_PMULT_UNIT_MUL) THEN
    ASM_REWRITE_TAC[NF_PMULT_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `l:A`] RING_MUL_SYM) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  EXISTS_TAC `nf_residue_field k (P:A->bool)` THEN
  EXISTS_TAC `nf_residue k P (d:A)` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; NF_RESIDUE; NF_RESIDUE_EQ_0] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NF_RESIDUE_MUL THEN
  ASM_REWRITE_TAC[]);;

(* The slope l of the line through two points with sum not O: y2 - y1 =      *)
(* l (x2 - x1) and l (y1 + y2 + a1 x2 + a3) = x1^2 + x1 x2 + x2^2 +          *)
(* a2 (x1 + x2) + a4 - a1 y1, in both the chord and the tangent case.        *)

let NFR_EC_SLOPE_FACTS = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2 l:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        l IN ring_carrier f /\
        (if x1 = x2
         then y2 = y1 /\
              ring_mul f l (ring_add f (ring_mul f (ring_of_num f 2) y1)
                                       (ring_add f (ring_mul f a1 x1) a3)) =
              ring_sub f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                             a4))
               (ring_mul f a1 y1)
         else ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1)
        ==> ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1 /\
            ring_mul f l
             (ring_add f y1
               (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3))) =
            ring_sub f
             (ring_add f (ring_pow f x1 2)
               (ring_add f (ring_mul f x1 x2)
                 (ring_add f (ring_pow f x2 2)
                   (ring_add f (ring_mul f a2 (ring_add f x1 x2)) a4))))
             (ring_mul f a1 y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
    EC_SLOPE_PARAMETRIZE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_cond o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  CONJ_TAC THEN RING_TAC);;

(* A reduced point on the reduced curve is nonsingular when the             *)
(* discriminant is prime to P.                                               *)

let NFR_EC_REDUCE_NONSINGULAR = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        nf_pint k P x /\ nf_pint k P y /\
        nf_pmult k P 1 (ring_add k (ring_mul k (ring_of_num k 2) y)
                                   (ring_add k (ring_mul k a1 x) a3))
        ==> ~nf_pmult k P 1
              (ring_sub k (ring_mul k a1 y)
                (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                  (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))
                              a4)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`] NF_EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
    `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
    `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
    `SOME(nf_residue k P (x:A),nf_residue k P (y:A))`]
   EC_POINTS_NONSINGULAR) THEN
  ASM_SIMP_TAC[NF_RESIDUE; ec_nonsingular; NF_RESIDUE_EQ_0] THEN
  REWRITE_TAC[ec_points] THEN ASM_REWRITE_TAC[] THEN
  NFR_RESIDUE_FOLD_TAC
   [`ring_add k (ring_mul k (ring_of_num k 2) y)
                (ring_add k (ring_mul k a1 x) (a3:A))`;
    `ring_mul k a1 (y:A)`;
    `ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))
                            (a4:A))`] THEN
  NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with addition of points with P-integral coordinates    *)
(* on any Weierstrass model with discriminant prime to P.                    *)
(* ------------------------------------------------------------------------- *)

let NFR_EC_REDUCE_ADD_INTEGRAL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x1 y1 x2 y2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        nf_pint k P x1 /\ nf_pint k P y1 /\ nf_pint k P x2 /\ nf_pint k P y2
        ==> nf_ec_reduce k P
              (ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(nf_residue_field k P,
                   nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6)
                  (SOME(nf_residue k P x1,nf_residue k P y1))
                  (SOME(nf_residue k P x2,nf_residue k P y2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(nf_residue_field k (P:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x1:A`; `y1:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x2:A`; `y2:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_residue k P (a1:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a2:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a3:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a4:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a6:A) IN ring_carrier(nf_residue_field k P)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NF_RESIDUE]; ALL_TAC] THEN
  ASM_CASES_TAC
   `nf_pmult k P 1 (ring_sub k x1 (x2:A)) /\
    nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                      (ring_add k (ring_mul k a1 x2) (a3:A))))`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ec_add(nf_residue_field k P,
             nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
             nf_residue k P a4,nf_residue k P a6)
            (SOME(nf_residue k P x1,nf_residue k P y1))
            (SOME(nf_residue k P x2,nf_residue k P (y2:A))) = NONE`
    SUBST1_TAC THENL
     [REWRITE_TAC[EC_ADD_EQ_NONE] THEN
      NFR_RESIDUE_FOLD_TAC
       [`ring_add k y1 (ring_add k y2
           (ring_add k (ring_mul k a1 x2) (a3:A)))`] THEN
      NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `x1:A = x2 /\
      ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
      ring_0 k`
    THENL
     [SUBGOAL_THEN
       `ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2:A)) = NONE`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; REWRITE_TAC[nf_ec_reduce]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
      NFR_EC_SLOPE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~nf_pint k P (l:A)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                     `a4:A`; `a6:A`; `x1:A`; `y1:A`]
        NFR_EC_REDUCE_NONSINGULAR) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_add k (ring_mul k (ring_of_num k 2) y1)
                     (ring_add k (ring_mul k a1 x1) a3) =
          ring_add k
           (ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)))
           (ring_add k (ring_mul k l (ring_sub k x1 x2))
                       (ring_mul k a1 (ring_sub k x1 (x2:A))))`
        SUBST1_TAC THENL [RING_TAC; NFR_PMULT_TAC `1`];
        SUBGOAL_THEN
         `ring_sub k (ring_mul k a1 y1)
           (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
             (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x1))
                         a4)) =
          ring_neg k
           (ring_add k
             (ring_mul k l
               (ring_add k y1
                 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3))))
             (ring_mul k (ring_sub k x1 x2)
               (ring_add k x2
                 (ring_add k (ring_mul k (ring_of_num k 2) x1) (a2:A)))))`
        SUBST1_TAC THENL [RING_TAC; NFR_PMULT_TAC `1`]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `l:A`; `a1:A`;
                   `ring_add k a2 (ring_add k x1 (x2:A))`]
      NFR_PINT_QUADRATIC_NONINT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NFR_PINT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[nf_ec_reduce];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(x1:A = x2 /\
      ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
      ring_0 k)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC
     `~(nf_pmult k P 1 (ring_sub k x1 (x2:A)) /\
        nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                          (ring_add k (ring_mul k a1 x2) (a3:A)))))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `nf_residue k P (x1:A)`; `nf_residue k P (y1:A)`;
                 `nf_residue k P (x2:A)`; `nf_residue k P (y2:A)`]
    EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [NFR_RESIDUE_FOLD_TAC
     [`ring_add k y1 (ring_add k y2
         (ring_add k (ring_mul k a1 x2) (a3:A)))`] THEN
    NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `nf_residue k P (x1:A)`; `nf_residue k P (y1:A)`;
                 `nf_residue k P (x2:A)`; `nf_residue k P (y2:A)`;
                 `l':A->bool`]
    NFR_EC_SLOPE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
    NFR_EC_SLOPE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (l:A) /\ nf_residue k P l = l'`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `nf_pmult k P 1 (ring_sub k x1 (x2:A))` THENL
     [SUBGOAL_THEN
       `~nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                          (ring_add k (ring_mul k a1 x2) (a3:A))))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `~(nf_pmult k P 1 (ring_sub k x1 (x2:A)) /\
            nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                              (ring_add k (ring_mul k a1 x2) (a3:A)))))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NFR_RESIDUE_SLOPE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add k y1 (ring_add k y2
           (ring_add k (ring_mul k a1 x2) (a3:A)))`;
        `ring_sub k
          (ring_add k (ring_pow k x1 2)
            (ring_add k (ring_mul k x1 x2)
              (ring_add k (ring_pow k x2 2)
                (ring_add k (ring_mul k a2 (ring_add k x1 x2)) a4))))
          (ring_mul k a1 (y1:A))`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NFR_PINT_TAC THEN
      NFR_RESIDUE_TAC[] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~nf_pmult k P 1 (ring_sub k x2 (x1:A))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `x1:A`; `x2:A`]
          NFR_PMULT_SUB_SYM) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NFR_RESIDUE_SLOPE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sub k x2 (x1:A)`; `ring_sub k y2 (y1:A)`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NFR_PINT_TAC THEN
      NFR_RESIDUE_TAC[] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `l':A->bool`)) THEN
  W(fun (asl,w) ->
    let xy = rand(lhand w) in
    let x3 = lhand(rand xy) and y3 = rand(rand xy) in
    SUBGOAL_THEN (mk_conj(mk_comb(`nf_pint (k:A ring) P`,x3),
                          mk_comb(`nf_pint (k:A ring) P`,y3)))
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NFR_PINT_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[NFR_EC_REDUCE_SOME; option_INJ; PAIR_EQ] THEN
  NFR_RESIDUE_TAC[] THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The homomorphism E(k) -> E~(O/P) for y^2 = x^3 + a x^2 + b x + c, with    *)
(* kernel the filtration E_1 at P.                                           *)
(* ------------------------------------------------------------------------- *)

let NF_EC_REDUCE_EQ_NONE = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
        ==> (nf_ec_reduce k P Q = NONE <=> nf_ec_filt k P 1 Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))) THENL
   [REWRITE_TAC[nf_ec_reduce; nf_ec_filt]; ALL_TAC] THEN
  REWRITE_TAC[nf_ec_reduce] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC) THEN
  ASM_CASES_TAC `nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let NFR_EC_REDUCE_GROUPS = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))
        ==> field k /\ ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
            abelian_group(ec_group(k,ring_0 k,a,ring_0 k,b,c)) /\
            group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c)) =
            ec_curve(k,ring_0 k,a,ring_0 k,b,c) /\
            group_id(ec_group(k,ring_0 k,a,ring_0 k,b,c)) = NONE /\
            group_inv(ec_group(k,ring_0 k,a,ring_0 k,b,c)) =
            ec_neg(k,ring_0 k,a,ring_0 k,b,c) /\
            group_mul(ec_group(k,ring_0 k,a,ring_0 k,b,c)) =
            ec_add(k,ring_0 k,a,ring_0 k,b,c) /\
            field(nf_residue_field k P) /\
            ~(ec_disc(nf_residue_field k P,
                      ring_0(nf_residue_field k P),nf_residue k P a,
                      ring_0(nf_residue_field k P),nf_residue k P b,
                      nf_residue k P c) = ring_0(nf_residue_field k P)) /\
            abelian_group(ec_group(nf_residue_field k P,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P a,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P b,nf_residue k P c)) /\
            group_carrier(ec_group(nf_residue_field k P,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P a,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P b,nf_residue k P c)) =
            ec_curve(nf_residue_field k P,
                     ring_0(nf_residue_field k P),nf_residue k P a,
                     ring_0(nf_residue_field k P),nf_residue k P b,
                     nf_residue k P c) /\
            group_id(ec_group(nf_residue_field k P,
                              ring_0(nf_residue_field k P),nf_residue k P a,
                              ring_0(nf_residue_field k P),nf_residue k P b,
                              nf_residue k P c)) = NONE /\
            group_inv(ec_group(nf_residue_field k P,
                               ring_0(nf_residue_field k P),nf_residue k P a,
                               ring_0(nf_residue_field k P),nf_residue k P b,
                               nf_residue k P c)) =
            ec_neg(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c) /\
            group_mul(ec_group(nf_residue_field k P,
                               ring_0(nf_residue_field k P),nf_residue k P a,
                               ring_0(nf_residue_field k P),nf_residue k P b,
                               nf_residue k P c)) =
            ec_add(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(nf_residue_field k (P:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,(c:A)))` THEN
    ASM_REWRITE_TAC[NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `b:A`; `c:A`] NF_EC_REDUCE_DISC) THEN
  ASM_SIMP_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_CURVE; ABELIAN_EC_GROUP; RING_0; NF_RESIDUE;
               NF_RESIDUE_EQ_0]);;

let NFR_EC_REDUCE_ADD_NONFILT = prove
 (`!k:A ring P a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        ~nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2
        ==> nf_ec_reduce k P (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) =
            ec_add(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c)
                  (nf_ec_reduce k P Q1) (nf_ec_reduce k P Q2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x1 y1 x2 y2. Q1 = SOME(x1:A,y1:A) /\ Q2 = SOME(x2:A,y2:A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `Q1:(A#A)option` (cases "option")) THEN
    MP_TAC(ISPEC `Q2:(A#A)option` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_MESON_TAC[nf_ec_filt];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:(A#A)option`))) THEN
  SUBGOAL_THEN
   `nf_pint k P (x1:A) /\ nf_pint k P (y1:A) /\
    nf_pint k P (x2:A) /\ nf_pint k P (y2:A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                   `x1:A`; `y1:A`] NF_EC_FILT_POINT) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                   `x2:A`; `y2:A`] NF_EC_FILT_POINT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NFR_EC_REDUCE_SOME] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `b:A`; `c:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    NFR_EC_REDUCE_ADD_INTEGRAL) THEN
  ASM_SIMP_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0]);;

let NFR_GROUP_MUL_SUB = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G x y) (group_inv G y) = x /\
            group_mul G (group_mul G x y) (group_inv G x) = y`,
  REPEAT STRIP_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `abelian_group(G:A group)` THEN REWRITE_TAC[abelian_group] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID]);;

let NFR_EC_ADD_SUB = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)
             (ec_neg(f,a1,a2,a3,a4,a6) q) = p /\
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)
             (ec_neg(f,a1,a2,a3,a4,a6) p) = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                 `q:(A#A)option`] NFR_GROUP_MUL_SUB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN ASM_REWRITE_TAC[IN];
    ASM_REWRITE_TAC[]]);;

let NFR_EC_REDUCE_ADD_FILT = prove
 (`!k:A ring P a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2
        ==> nf_ec_reduce k P (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) =
            nf_ec_reduce k P Q2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
      NFR_EC_REDUCE_GROUPS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `Q1:(A#A)option`; `Q2:(A#A)option`]
    NFR_EC_ADD_SUB) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ABBREV_TAC `R = ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 (Q2:(A#A)option)` THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\
    ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_neg(k,ring_0 k,a,ring_0 k,b,c) Q1) /\
    ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (Q2:(A#A)option))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~nf_ec_filt k P 1 (R:(A#A)option)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~nf_ec_filt k P 1 (Q2:(A#A)option)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Q2:(A#A)option`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                   `R:(A#A)option`;
                   `ec_neg(k:A ring,ring_0 k,a,ring_0 k,b,c) Q1`]
      NF_EC_FILT_ADD) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                   `Q1:(A#A)option`] NF_EC_FILT_NEG) THEN
    ASM_SIMP_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~nf_ec_filt k P 1
     (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (Q2:(A#A)option))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~nf_ec_filt k P 1 (Q2:(A#A)option)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                   `ec_neg(k:A ring,ring_0 k,a,ring_0 k,b,c) Q2`]
      NF_EC_FILT_NEG) THEN
    ASM_SIMP_TAC[EC_NEG_NEG; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`;
                 `ec_neg(k:A ring,ring_0 k,a,ring_0 k,b,c) Q2`]
    NFR_EC_REDUCE_ADD_NONFILT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q1:(A#A)option`] NF_EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `b:A`; `c:A`; `Q2:(A#A)option`] NF_EC_REDUCE_NEG) THEN
  ASM_SIMP_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `b:A`; `c:A`; `R:(A#A)option`] NF_EC_REDUCE_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `b:A`; `c:A`; `Q2:(A#A)option`] NF_EC_REDUCE_CURVE) THEN
  ASM_SIMP_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `H = ec_group(nf_residue_field k P,
                           ring_0(nf_residue_field k P),nf_residue k P a,
                           ring_0(nf_residue_field k P),nf_residue k P b,
                           nf_residue k P (c:A))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(((A->bool)#(A->bool))option)group`;
                 `nf_ec_reduce k P (R:(A#A)option)`;
                 `nf_ec_reduce k P (Q2:(A#A)option)`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[group_div; IN] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[th]));;

let NF_EC_REDUCE_ADD = prove
 (`!k:A ring P a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2
        ==> nf_ec_reduce k P (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) =
            ec_add(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c)
                  (nf_ec_reduce k P Q1) (nf_ec_reduce k P Q2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 (Q2:(A#A)option))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_CURVE_ADD; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 (Q2:(A#A)option)`]
    NF_EC_REDUCE_EQ_NONE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q2:(A#A)option`] NF_EC_REDUCE_EQ_NONE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q1:(A#A)option`] NF_EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `nf_ec_filt k P 1 (Q1:(A#A)option)` THEN
  ASM_CASES_TAC `nf_ec_filt k P 1 (Q2:(A#A)option)` THENL
   [SUBGOAL_THEN
     `nf_ec_filt k P 1
       (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 (Q2:(A#A)option))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                     `Q1:(A#A)option`; `Q2:(A#A)option`] NF_EC_FILT_ADD) THEN
      ASM_SIMP_TAC[LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nf_ec_reduce k P Q1 = NONE /\ nf_ec_reduce k P Q2 = NONE /\
      nf_ec_reduce k P
       (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 (Q2:(A#A)option)) = NONE`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[ec_add]];
    SUBGOAL_THEN `nf_ec_reduce k P (Q1:(A#A)option) = NONE` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN MATCH_MP_TAC NFR_EC_REDUCE_ADD_FILT THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `nf_ec_reduce k P (Q2:(A#A)option) = NONE` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                   `c:A`; `Q1:(A#A)option`; `Q2:(A#A)option`] EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NFR_EC_REDUCE_ADD_FILT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NFR_EC_REDUCE_ADD_NONFILT THEN ASM_REWRITE_TAC[]]);;

let NF_EC_REDUCE_GROUP_HOMOMORPHISM = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))
        ==> group_homomorphism
             (ec_group(k,ring_0 k,a,ring_0 k,b,c),
              ec_group(nf_residue_field k P,
                       ring_0(nf_residue_field k P),nf_residue k P a,
                       ring_0(nf_residue_field k P),nf_residue k P b,
                       nf_residue k P c))
             (nf_ec_reduce k P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFR_EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN; nf_ec_reduce] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`;
                   `ring_0 k:A`; `b:A`; `c:A`; `Q:(A#A)option`]
      NF_EC_REDUCE_CURVE) THEN
    ASM_SIMP_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0];
    X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`;
                   `ring_0 k:A`; `b:A`; `c:A`; `Q:(A#A)option`]
      NF_EC_REDUCE_NEG) THEN
    ASM_SIMP_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0];
    MAP_EVERY X_GEN_TAC [`Q1:(A#A)option`; `Q2:(A#A)option`] THEN
    STRIP_TAC THEN MATCH_MP_TAC NF_EC_REDUCE_ADD THEN ASM_REWRITE_TAC[]]);;

let NF_EC_REDUCE_KERNEL = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))
        ==> group_kernel
             (ec_group(k,ring_0 k,a,ring_0 k,b,c),
              ec_group(nf_residue_field k P,
                       ring_0(nf_residue_field k P),nf_residue k P a,
                       ring_0(nf_residue_field k P),nf_residue k P b,
                       nf_residue k P c))
             (nf_ec_reduce k P) =
            {Q | ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFR_EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
  REWRITE_TAC[IN] THEN X_GEN_TAC `Q:(A#A)option` THEN
  ASM_CASES_TAC `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (Q:(A#A)option)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_EC_REDUCE_EQ_NONE THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Torsion by reduction at a prime of ramification index 1 with good         *)
(* reduction.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Torsion by reduction: at a prime P with ramification index 1 and good     *)
(* reduction, reduction is injective on the torsion of E(k), so #E(k)_tors   *)
(* divides #E~(O/P).                                                         *)
(* ------------------------------------------------------------------------- *)

let NF_EC_REDUCE_TORSION_INJECTIVE = prove
 (`!k:A ring P a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        (?m. ~(m = 0) /\
             group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q1 m = NONE) /\
        (?n. ~(n = 0) /\
             group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q2 n = NONE) /\
        nf_ec_reduce k P Q1 = nf_ec_reduce k P Q2
        ==> Q1 = Q2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NF_EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)` THEN
  ABBREV_TAC `H = ec_group(nf_residue_field (k:A ring) P,
                           ring_0(nf_residue_field k P),nf_residue k P a,
                           ring_0(nf_residue_field k P),nf_residue k P b,
                           nf_residue k P c)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Q1:(A#A)option) IN group_carrier G /\
                (Q2:(A#A)option) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `Q1:(A#A)option`;
                 `Q2:(A#A)option`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `R = group_div G Q1 (Q2:(A#A)option)` THEN
  SUBGOAL_THEN `(R:(A#A)option) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `~(group_element_order G (R:(A#A)option) = 0)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_TORSION
     (ASSUME `abelian_group (G:((A#A)option)group)`)) THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(group_element_order G (Q1:(A#A)option) = 0) /\
      ~(group_element_order G (Q2:(A#A)option) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_NONZERO] THEN
      CONJ_TAC THENL [EXISTS_TAC `m:num`; EXISTS_TAC `n:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[group_div] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`Q1:(A#A)option`; `group_inv G (Q2:(A#A)option)`] o
     check (fun th -> length(fst(strip_forall(concl th))) = 2)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q2:(A#A)option` o
     check (fun th -> length(fst(strip_forall(concl th))) = 1 &&
                      is_imp(snd(strip_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_ec_reduce k P (R:(A#A)option) = NONE` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:((A#A)option)group`;
                   `H:(((A->bool)#(A->bool))option)group`;
                   `nf_ec_reduce (k:A ring) P`] GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`Q1:(A#A)option`; `Q2:(A#A)option`]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`H:(((A->bool)#(A->bool))option)group`;
                   `nf_ec_reduce (k:A ring) P Q2`] GROUP_DIV_REFL) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,H) (nf_ec_reduce (k:A ring) P)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [MATCH_MP GROUP_ELEMENT_ORDER_NONZERO
     (ASSUME `(R:(A#A)option) IN group_carrier G`)] o
   check (fun th ->
     concl th = `~(group_element_order G (R:(A#A)option) = 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NF_EC_FILT_TORSION THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_curve(k:A ring,ring_0 k,a,ring_0 k,b,c) R` ASSUME_TAC THENL
   [UNDISCH_TAC `(R:(A#A)option) IN group_carrier G` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`] NF_EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_TORSION_REDUCTION_DIVIDES = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))
        ==> FINITE {Q | ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                      Q n = NONE} /\
            CARD {Q | ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                    Q n = NONE}
            divides
            CARD(group_carrier(ec_group(nf_residue_field k P,
                                        ring_0(nf_residue_field k P),
                                        nf_residue k P a,
                                        ring_0(nf_residue_field k P),
                                        nf_residue k P b,
                                        nf_residue k P c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NF_EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)` THEN
  ABBREV_TAC `H = ec_group(nf_residue_field (k:A ring) P,
                           ring_0(nf_residue_field k P),nf_residue k P a,
                           ring_0(nf_residue_field k P),nf_residue k P b,
                           nf_residue k P c)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `tors = {Q | ec_curve(k:A ring,ring_0 k,a,ring_0 k,b,c) Q /\
                ?n. ~(n = 0) /\ group_pow G Q n = NONE}` THEN
  SUBGOAL_THEN
   `tors = {x | x IN group_carrier (G:((A#A)option)group) /\
                ~(group_element_order G x = 0)}`
  ASSUME_TAC THENL
   [EXPAND_TAC "tors" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN] THEN
    ASM_CASES_TAC `ec_curve(k:A ring,ring_0 k,a,ring_0 k,b,c) Q` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`; `Q:(A#A)option`]
      GROUP_ELEMENT_ORDER_NONZERO) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tors:(A#A)option->bool) subgroup_of G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `tors = {x | x IN group_carrier (G:((A#A)option)group) /\
                  ~(group_element_order G x = 0)}` THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUBGROUP_OF_TORSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(H:(((A->bool)#(A->bool))option)group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC EC_GROUP_FINITE THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
    ASM_SIMP_TAC[RING_0; NF_RESIDUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism(subgroup_generated G tors,H)
                      (nf_ec_reduce (k:A ring) P)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_monomorphism;
                  GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                  CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM; IN] THEN
    MAP_EVERY X_GEN_TAC [`Q1:(A#A)option`; `Q2:(A#A)option`] THEN
    STRIP_TAC THEN MATCH_MP_TAC NF_EC_REDUCE_TORSION_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`; `Q1:(A#A)option`]
      GROUP_ELEMENT_ORDER_NONZERO) THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`; `Q2:(A#A)option`]
      GROUP_ELEMENT_ORDER_NONZERO) THEN
    ASM_REWRITE_TAC[IN] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G tors) =
    (tors:(A#A)option->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (tors:(A#A)option->bool)`;
                 `H:(((A->bool)#(A->bool))option)group`;
                 `nf_ec_reduce (k:A ring) P`]
    CARD_DIVIDES_GROUP_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `group_monomorphism(subgroup_generated G tors,H)
                      (nf_ec_reduce (k:A ring) P)` THEN
  ASM_REWRITE_TAC[group_monomorphism; group_homomorphism] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_ec_reduce (k:A ring) P`; `tors:(A#A)option->bool`]
    FINITE_IMAGE_INJ_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `group_carrier(H:(((A->bool)#(A->bool))option)group)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General Weierstrass models at primes not over 2: completing the square    *)
(* commutes with reduction.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* x + 2 (-(h x)) = 0 when 2 h = 1.                                          *)
(* ------------------------------------------------------------------------- *)

let NFRA_HALF = prove
 (`!r:A ring x h.
        x IN ring_carrier r /\ h IN ring_carrier r /\
        ring_mul r (ring_of_num r 2) h = ring_1 r
        ==> ring_add r x (ring_mul r (ring_of_num r 2)
                            (ring_neg r (ring_mul r h x))) = ring_0 r`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RNEG; RING_MUL; RING_OF_NUM; RING_MUL_ASSOC;
               RING_MUL_LID; RING_ADD_RNEG]);;

(* ------------------------------------------------------------------------- *)
(* The shear (1,0,s,t) commutes with the reduction of the coefficients.      *)
(* ------------------------------------------------------------------------- *)

let NFRA_RESIDUE_SHEAR = prove
 (`!k:A ring P a1 a2 a3 a4 a6 s t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\ nf_pint k P s /\ nf_pint k P t
        ==> ec_cov(nf_residue_field k P,
                   nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6)
                  (ring_1(nf_residue_field k P),ring_0(nf_residue_field k P),
                   nf_residue k P s,nf_residue k P t) =
            (nf_residue_field k P,
             nf_residue k P (ring_add k a1 (ring_mul k (ring_of_num k 2) s)),
             nf_residue k P
              (ring_sub k (ring_sub k a2 (ring_mul k s a1)) (ring_pow k s 2)),
             nf_residue k P (ring_add k a3 (ring_mul k (ring_of_num k 2) t)),
             nf_residue k P
              (ring_sub k
                (ring_sub k (ring_sub k a4 (ring_mul k s a3))
                            (ring_mul k t a1))
                (ring_mul k (ring_of_num k 2) (ring_mul k s t))),
             nf_residue k P
              (ring_sub k (ring_sub k a6 (ring_mul k t a3))
                          (ring_pow k t 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`;
                 `nf_residue k P (a1:A)`; `nf_residue k P (a2:A)`;
                 `nf_residue k P (a3:A)`; `nf_residue k P (a4:A)`;
                 `nf_residue k P (a6:A)`;
                 `nf_residue k P (s:A)`; `nf_residue k P (t:A)`]
    EC_COV_SHEAR) THEN
  ASM_SIMP_TAC[NF_RESIDUE] THEN DISCH_THEN SUBST1_TAC THEN
  NFR_RESIDUE_TAC[] THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General models at a prime P not over 2: complete the square.              *)
(* ------------------------------------------------------------------------- *)

let NF_EC_TORSION_REDUCTION_DIVIDES_ODD = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6))
        ==> FINITE {Q | ec_curve(k,a1,a2,a3,a4,a6) Q /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n =
                            NONE} /\
            CARD {Q | ec_curve(k,a1,a2,a3,a4,a6) Q /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n = NONE}
            divides
            CARD(group_carrier(ec_group(nf_residue_field k P,
                                        nf_residue k P a1,nf_residue k P a2,
                                        nf_residue k P a3,nf_residue k P a4,
                                        nf_residue k P a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ (a6:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* 2 is a P-unit *)
  SUBGOAL_THEN `~nf_pmult (k:A ring) P 1 (ring_of_num k 2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k 2:A`]
    NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `s = ring_neg k (ring_mul k (ring_inv k (ring_of_num k 2)) a1):A` THEN
  ABBREV_TAC
   `t = ring_neg k (ring_mul k (ring_inv k (ring_of_num k 2)) a3):A` THEN
  SUBGOAL_THEN `nf_pint (k:A ring) P s /\ nf_pint k P t` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN CONJ_TAC THEN NFR_PINT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier k /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k a1 (ring_mul k (ring_of_num k 2) s) = ring_0 k /\
    ring_add k a3 (ring_mul k (ring_of_num k 2) t) = ring_0 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN CONJ_TAC THEN
    MATCH_MP_TAC NFRA_HALF THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM; FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `b2 = ring_sub k (ring_sub k a2 (ring_mul k s a1))
                              (ring_pow k s 2):A` THEN
  ABBREV_TAC `b4 = ring_sub k (ring_sub k (ring_sub k a4 (ring_mul k s a3))
                                          (ring_mul k t a1))
                              (ring_mul k (ring_of_num k 2)
                                          (ring_mul k s t)):A` THEN
  ABBREV_TAC `b6 = ring_sub k (ring_sub k a6 (ring_mul k t a3))
                              (ring_pow k t 2):A` THEN
  SUBGOAL_THEN
   `ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,ring_0 k,s,t) =
    (k:A ring,ring_0 k,b2,ring_0 k,b4,b6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `s:A`; `t:A`] EC_COV_SHEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["b2"; "b4"; "b6"] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pint (k:A ring) P b2 /\ nf_pint k P b4 /\ nf_pint k P b6`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b2"; "b4"; "b6"] THEN
    REPEAT CONJ_TAC THEN NFR_PINT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `s:A`; `t:A`] EC_COV_DISC_1) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 k:A`; `ring_0 k:A`; `s:A`; `t:A`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b2:A`; `b4:A`; `b6:A`]
    NF_EC_TORSION_REDUCTION_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult (k:A ring) P 1 (ec_disc(k,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[NF_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,ring_0 k,b2,ring_0 k,b4,b6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `b2:A`; `ring_0 k:A`; `b4:A`;
                 `b6:A`] NF_EC_GROUP) THEN
  SUBGOAL_THEN
   `(b2:A) IN ring_carrier k /\ (b4:A) IN ring_carrier k /\
    (b6:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_0] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(k:A ring,ring_0 k,b2,ring_0 k,b4,b6)`]
   ISOMORPHIC_GROUP_TORSION_CARD) THEN
  ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(ec_group(nf_residue_field k P,
                                nf_residue k P a1,nf_residue k P a2,
                                nf_residue k P a3,nf_residue k P a4,
                                nf_residue k P a6))) =
    CARD(group_carrier(ec_group(nf_residue_field (k:A ring) P,
                                ring_0(nf_residue_field k P),
                                nf_residue k P b2,
                                ring_0(nf_residue_field k P),
                                nf_residue k P b4,nf_residue k P b6)))`
  SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `s:A`; `t:A`] NFRA_RESIDUE_SHEAR) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[NF_RESIDUE_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_COV_CARD_GROUP THEN
  ASM_SIMP_TAC[NF_RESIDUE; RING_0; RING_1; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The case k = Q and P = pZ: the p-adic notions over Q of nagell.ml,        *)
(* kodaira.ml and ecreduce.ml are the number-field notions above.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Q is a number field with O_Q = Z, and its nonzero primes are the pZ.      *)
(* ------------------------------------------------------------------------- *)

let SEX_RAT_IDEAL_INT = prove
 (`!p a. real_of_int a IN
         ideal_generated (ring_of_integers rational_field) {&p} <=>
         (&p:int) divides a`,
  (* Library/rational_field.ml *)
  ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED);;

let SEX_RAT_IDEAL_NUM = prove
 (`!p n. &n IN ideal_generated (ring_of_integers rational_field) {&p} <=>
         p divides n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`p:num`; `&n:int`] SEX_RAT_IDEAL_INT) THEN
  REWRITE_TAC[int_of_num_th; GSYM num_divides]);;

let SEX_RAT_PRIME_IDEAL = prove
 (`!p. prime p
       ==> prime_ideal (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) /\
           ~(ideal_generated (ring_of_integers rational_field) {&p} =
             {ring_0 rational_field})`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[prime_ideal; proper_ideal; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[PSUBSET; IDEAL_GENERATED_SUBSET] THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `real_of_int(&1)` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[SEX_RAT_IDEAL_INT; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                  INTEGER_REAL_OF_INT; GSYM num_divides; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1];
      REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; RING_OF_INTEGERS;
                  RATIONAL_FIELD_CLAUSES] THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_OF_INT_OF_REAL) THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_OF_INT_OF_REAL) THEN
      REWRITE_TAC[GSYM int_mul_th; SEX_RAT_IDEAL_INT] THEN
      ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]];
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `&p:real`]
      IDEAL_GENERATED_EQ_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                RATIONAL_FIELD_CLAUSES; INTEGER_CLOSED; REAL_OF_NUM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[PRIME_0]]);;

let RAT_PRIME_FACTS = prove
 (`!p. prime p
      ==> prime_ideal (ring_of_integers rational_field) (rat_prime p) /\
          ~(rat_prime p = {ring_0 rational_field}) /\
          ring_char(nf_residue_field rational_field (rat_prime p)) = p /\
          ramification_index (integer_ring,ring_of_integers rational_field)
            (ring_of_int rational_field) (rat_prime p) = 1 /\
          (!a. real_of_int a IN rat_prime p <=> &p divides a)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  REWRITE_TAC[rat_prime; SEX_RAT_IDEAL_INT] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_of_num (ring_of_integers rational_field) p IN
                ideal_generated (ring_of_integers rational_field) {&p}`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_OPS; SEX_RAT_IDEAL_NUM;
                DIVIDES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[nf_residue_field] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`;
                   `ideal_generated (ring_of_integers rational_field) {&p}`;
                   `p:num`] RING_OF_NUM_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
                 `ideal_generated (ring_of_integers rational_field) {&p}`;
                 `p:num`] RAMIFICATION_INDEX_PRIME) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_OPS] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
                 `ideal_generated (ring_of_integers rational_field) {&p}`;
                 `ideal_generated (ring_of_integers rational_field) {&p}`]
    IDEAL_VALUATION_PRIME) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
               RING_OF_INTEGERS]);;

let RAT_PRIME_IDEALS = prove
 (`(!P. prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0 rational_field})
       ==> ?p. prime p /\ P = rat_prime p) /\
  (!p q. prime p /\ prime q /\ rat_prime p = rat_prime q ==> p = q)`,
  CONJ_TAC THENL
   [MP_TAC(ISPEC `real_ring` RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR; REAL_RING_OF_NUM;
                REAL_RING_CLAUSES; RATIONAL_FIELD_CLAUSES; rat_prime] THEN
    MESON_TAC[];
    REWRITE_TAC[rat_prime] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `p:num`] SEX_RAT_IDEAL_NUM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SEX_RAT_IDEAL_NUM; DIVIDES_REFL] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN MESON_TAC[]]);;

(* O_Q = Z is a principal ideal domain (it is isomorphic to integer_ring).  *)

let PID_RING_OF_INTEGERS_RATIONAL_FIELD = prove
 (`PID(ring_of_integers rational_field)`,
  SUBGOAL_THEN
   `ring_isomorphism(integer_ring,ring_of_integers rational_field) real_of_int`
  MP_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISM; ring_homomorphism; RING_OF_INTEGERS;
                INTEGER_RING; RATIONAL_FIELD_CLAUSES;
                RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; EXTENSION; IN_IMAGE] THEN
    REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT;
                int_add_th; int_mul_th; int_neg_th; int_of_num_th] THEN
    REWRITE_TAC[INTEGER_AS_REAL_OF_INT; GSYM int_eq];
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_PIDNESS) THEN
    REWRITE_TAC[PID_INTEGER_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The bridges: p-integrality, p-adic levels, valuations and reduction.      *)
(* ------------------------------------------------------------------------- *)

let RAT_PINT_NF = prove
 (`!p x. prime p
         ==> (rat_pint p x <=> nf_pint rational_field (rat_prime p) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  EQ_TAC THENL
   [REWRITE_TAC[rat_pint; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `real_of_int n`]
      NF_PINT_UNIT) THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`] NFV_PINT_CLOSED) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; NFV_PMULT_ONE_INTEGER;
                 RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT]
                   THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `real_of_int m / real_of_int n =
                  ring_mul rational_field (real_of_int m)
                    (ring_inv rational_field (real_of_int n))`
    SUBST1_TAC THENL
     [SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
               RATIONAL_REAL_OF_INT; real_div];
      ASM_SIMP_TAC[INTEGER_REAL_OF_INT]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `x:real`]
      NF_PINT_REPRESENTATION) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                    RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                      RATIONAL_FIELD_CLAUSES;
                    INTEGER_AS_REAL_OF_INT] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:int`)
        (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:int`) STRIP_ASSUME_TAC)))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    REWRITE_TAC[rat_pint] THEN MAP_EVERY EXISTS_TAC [`m:int`; `n:int`] THEN
    SUBGOAL_THEN `~((&p:int) divides n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `~(real_of_int n = &0)` MP_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_MESON_TAC[INT_DIVIDES_0];
      UNDISCH_TAC `real_of_int n * x = real_of_int m` THEN
      CONV_TAC REAL_FIELD]]);;

let RAT_PMULT_NF = prove
 (`!p k x. prime p
           ==> (rat_pmult p k x <=>
                nf_pmult rational_field (rat_prime p) k x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rat_pmult; RAT_PINT_NF] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  SUBGOAL_THEN `~(&p:real = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
    `dedekind_valuation (ring_of_integers rational_field,rational_field) I
     (rat_prime p) (&p) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `rat_prime p`] NF_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; RATIONAL_FIELD_OPS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[nf_pint; nf_pmult; IN_RATIONAL_FIELD;
              RATIONAL_FIELD_CLAUSES] THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(&p pow k = &0) /\ rational(&p pow k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_NZ; RATIONAL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN `rational (x / &p pow k) <=> rational x` SUBST1_TAC THENL
   [EQ_TAC THEN SIMP_TAC[RATIONAL_CLOSED] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x = x / &p pow k * &p pow k` SUBST1_TAC THENL
     [UNDISCH_TAC `~(&p pow k = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[RATIONAL_CLOSED]];
    ALL_TAC] THEN
  ASM_CASES_TAC `rational x` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0] THEN
  SUBGOAL_THEN `x / &p pow k =
                ring_div rational_field x (ring_pow rational_field (&p) k)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RATIONAL_FIELD_OPS]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NUMBER_FIELD_VALUATION_DIV o
    rand o lhand o snd) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
               RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; RATIONAL_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `&p:real`; `k:num`]
    NUMBER_FIELD_VALUATION_POW) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                  RATIONAL_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let RAT_PORD_NF = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
         ==> &(rat_pord p x):int =
             dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rational x` ASSUME_TAC THENL
   [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dedekind_valuation
                (ring_of_integers rational_field,rational_field) I
                (rat_prime p) x`
  MP_TAC THENL
   [UNDISCH_TAC `rat_pint p x` THEN
    ASM_SIMP_TAC[RAT_PINT_NF; nf_pint; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN MATCH_MP_TAC RAT_PORD_UNIQUE THEN
  ASM_SIMP_TAC[RAT_PMULT_NF; NF_PMULT_VALUATION; IN_RATIONAL_FIELD;
               RATIONAL_FIELD_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* O/pZ is integer_mod_ring p, and the residue of a p-integral rational is   *)
(* the class of its reduction rat_reduce p x in 0..p-1.                      *)

let RAT_REDUCE_NF = prove
 (`!p. prime p
       ==> ring_isomorphism
             (integer_mod_ring p,nf_residue_field rational_field (rat_prime p))
             (\k. ring_coset (ring_of_integers rational_field) (rat_prime p)
                    (real_of_int k)) /\
           (!x. rat_pint p x
                ==> nf_residue rational_field (rat_prime p) x =
                    ring_coset (ring_of_integers rational_field) (rat_prime p)
                      (real_of_int(rat_reduce p x))) /\
           CARD(ring_carrier(nf_residue_field rational_field (rat_prime p))) =
           p`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(\k. ring_coset (ring_of_integers rational_field) (rat_prime p)
           (real_of_int k)) =
    ring_of_int (nf_residue_field rational_field (rat_prime p))`
  (LABEL_TAC "lam") THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `k:int` THEN
    REWRITE_TAC[nf_residue_field; GSYM RATIONAL_FIELD_OF_INT] THEN
    SUBST1_TAC(SYM(ISPEC `rational_field`
      (last(CONJUNCTS RING_OF_INTEGERS)))) THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`;
                   `quotient_ring (ring_of_integers rational_field)
                                  (rat_prime p)`;
                   `ring_coset (ring_of_integers rational_field)
                               (rat_prime p)`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
      (integer_mod_ring p,nf_residue_field rational_field (rat_prime p))
      (ring_of_int (nf_residue_field rational_field (rat_prime p)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM_ALT;
                    RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:real->bool` THEN
    REWRITE_TAC[nf_residue_field] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_AS_REAL_OF_INT]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` (CONJUNCTS_THEN2
      (X_CHOOSE_TAC `m:int`) SUBST1_TAC)) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    EXISTS_TAC `m rem &p` THEN
    REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM; GSYM nf_residue_field] THEN
    USE_THEN "lam" (MP_TAC o C AP_THM `m:int`) THEN
    DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN
    MP_TAC(ISPECL [`nf_residue_field rational_field (rat_prime p)`; `m:int`]
      RING_OF_INT_REM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `x:real`] RAT_REDUCE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `nf_residue rational_field (rat_prime p)
        (real_of_int(rat_reduce p x))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `x:real`;
                     `real_of_int(rat_reduce p x)`] NF_RESIDUE_EQ) THEN
      ASM_SIMP_TAC[GSYM RAT_PINT_NF; RAT_PINT_INT;
        NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                   RATIONAL_FIELD_OPS; GSYM RAT_PMULT_NF];
      MATCH_MP_TAC NF_RESIDUE_INTEGER THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                        INTEGER_REAL_OF_INT]];
    MP_TAC(ISPECL [`integer_mod_ring p`;
                   `nf_residue_field rational_field (rat_prime p)`]
      ISOMORPHIC_RING_CARD) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
                 PRIME_IMP_NZ] THEN
    REWRITE_TAC[isomorphic_ring] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[]; DISCH_THEN(ACCEPT_TAC o SYM)]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfreduce_iface;;
type_invention_error := ellport_nfreduce_tie;;
