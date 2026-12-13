(* ========================================================================= *)
(* Serre's observation for the Frey curve, the branch-swap case and the      *)
(* non-integral j-invariant at a prime of multiplicative reduction           *)
(*                                                                           *)
(* Three statements, in the setting of Elliptic/ecfreyp.ml (k algebraically  *)
(* closed of characteristic 0 and algebraic over its prime field, the Frey   *)
(* curve frey_curve_int (a,b,c,p) of a Frey package over k, its p-torsion    *)
(* ec_tors with the Galois action ec_map; submodules of E[p] are the         *)
(* subgroups of the curve group inside E[p]).                                *)
(*                                                                           *)
(* FREY_REDUCIBLE_HAS_COFIXED_LINE: if the mod p representation is reducible *)
(* (~ec_galois_irreducible), there is a Galois-stable line N with Galois     *)
(* acting trivially on E[p]/N, from CARD E[p] = p^2 (SER_EC_TORS_FACTS),     *)
(* FREY_STABLE_FIXED_OR_COFIXED and FREY_TORSION_RATIONAL_ZERO.              *)
(* NOT_EXISTS_COFIXED_LINE_OF_INERTIA_AND_BRANCH_SWAP: on a group t of order *)
(* p^2, p odd, no stable line can have a trivial quotient action when the    *)
(* inertia acts trivially modulo a proper subgroup M, nontrivially           *)
(* somewhere, and some element acts as -1 modulo M (for any group: no        *)
(* commutativity or p-torsion hypothesis); general lemmas                    *)
(* GROUP_POW_SUC_DOUBLE_EQ_ID and SUBGROUP_SQUARE_IN_PRIME_LINE.             *)
(* JINT_NOT_INTEGRAL_OF_DIVIDES_DISC_NOT_C4: for integers A1..A6 with        *)
(* nonzero discriminant and a prime l dividing it but not c4, c4^3 / disc is *)
(* not integral over the integers in any field of characteristic 0           *)
(* (INTEGRAL_ELEMENT_PRIME_SUBFIELD).                                        *)
(*                                                                           *)
(* No new constants. The file needs Elliptic/ecfreyp.ml, Elliptic/ecfrey2.ml *)
(* and Elliptic/ecgalq.ml.                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Elliptic/ecfreyp.ml";;
needs "Elliptic/ecfrey2.ml";;
needs "Elliptic/ecgalq.ml";;

let freycofix_saved_interface = !the_interface;;
prioritize_num();;

(* In the setting of FREY_STABLE_FIXED_OR_COFIXED, if the Galois action on   *)
(* E[p] of the Frey curve is not irreducible (~ec_galois_irreducible), some  *)
(* Galois-stable subgroup N of E[p], neither {NONE} nor E[p], has Galois     *)
(* acting trivially on E[p]/N. Proof: E[p] has p^2 > 1 points                *)
(* (SER_EC_TORS_FACTS, FRD_FREY_FACTS), so a stable proper line N exists;    *)
(* FREY_STABLE_FIXED_OR_COFIXED, where a fixed line is impossible by         *)
(* FREY_TORSION_RATIONAL_ZERO.                                               *)
let FREY_REDUCIBLE_HAS_COFIXED_LINE = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        ~ec_galois_irreducible (subfield_generated k {},k) I
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p
        ==> ?N. N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) /\
                N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k
                  A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p /\
                (!g R. g IN group_carrier(galois_group(subfield_generated k
                  {},k) I) /\ R IN N ==> ec_map g R IN N) /\
                ~(N = {NONE}) /\ ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k
                  A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p) /\
                (!g R. g IN group_carrier(galois_group(subfield_generated k
                  {},k) I) /\ R IN ec_tors (k,ring_of_int k
                    A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p
                       ==> ec_add (k,ring_of_int k A1,ring_of_int k
                         A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (ec_map g R) (ec_neg
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R) IN N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_galois_irreducible; DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP]
    THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `p:num`] SER_EC_TORS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CARD_SING; ARITH_RULE `1 = x <=> x = 1`;
                                EXP_EQ_1]) THEN
    ASM_ARITH_TAC;
    EXISTS_TAC `s:(A#A)option->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                   `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `s:(A#A)option->bool`] FREY_STABLE_FIXED_OR_COFIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `?R:(A#A)option. R IN s /\ ~(R = NONE)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `~(s:(A#A)option->bool = {})` MP_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY]; ALL_TAC] THEN
      UNDISCH_TAC `~(s:(A#A)option->bool = {NONE})` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                   `A2:int`; `A3:int`; `A4:int`; `A6:int`; `R:(A#A)option`]
      FREY_TORSION_RATIONAL_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

the_interface := freycofix_saved_interface;;
