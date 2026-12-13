(* ========================================================================= *)
(* Valuation subrings, continued: for a valuation subring v of an algebraic  *)
(* extension of Q lying over a prime q, the rationals in v are those whose   *)
(* denominator in lowest terms is prime to q, every nonzero element of the   *)
(* residue field is a root of unity, and every element a of the residue      *)
(* field satisfies a^(q^r) = a for some r > 0.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
needs "FLT/galrep.ml";;
needs "FLT/valuationext.ml";;
type_invention_error := true;;

let valuationtr24_saved_interface = !the_interface;;
prioritize_num();;

(* The prime subfield of a ring of prime characteristic is finite.           *)
let PRIME_SUBFIELD_FINITE = prove
 (`!r:A ring.
        prime(ring_char r)
        ==> FINITE(ring_carrier(subfield_generated r {}))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PRIME_SUBFIELD_EQ_SUBRING] THEN
  SUBGOAL_THEN `~(ring_char(r:A ring) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (ring_of_int (r:A ring))
                    {n:int | &0 <= n /\ n < &(ring_char r)}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_INT_SEG] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `n:int` THEN EXISTS_TAC `n rem &(ring_char(r:A ring))` THEN
  REWRITE_TAC[RING_OF_INT_REM] THEN
  MP_TAC(ISPECL [`n:int`; `&(ring_char(r:A ring)):int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN SIMP_TAC[]);;

(* In a field of prime characteristic p, an element x whose powers x^(p^n)   *)
(* lie in a finite set satisfies x^(p^e) = x for some e > 0.                 *)
let FIELD_FINITE_FROBENIUS_POWERS_FIXED = prove
 (`!(r:A ring) s x.
        field r /\ prime(ring_char r) /\ FINITE s /\ x IN ring_carrier r /\
        (!n. ring_pow r x (ring_char r EXP n) IN s)
        ==> ?e. 0 < e /\ ring_pow r x (ring_char r EXP e) = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i y z:A. y IN ring_carrier r /\ z IN ring_carrier r /\
              ring_pow r y (ring_char r EXP i) =
              ring_pow r z (ring_char r EXP i)
              ==> y = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `i:num`; `ring_sub r y (z:A)`; `z:A`]
      FROBENIUS_ADD_POWER) THEN
    ASM_SIMP_TAC[RING_SUB;
                 RING_RULE `ring_add (r:A ring) (ring_sub r y z) z = y`] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; RING_ADD_EQ_RIGHT] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i j. ~(i = j) /\
          ring_pow r (x:A) (ring_char r EXP i) =
          ring_pow r x (ring_char r EXP j)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `FINITE(IMAGE (\n. ring_pow r (x:A) (ring_char r EXP n)) (:num))`
    MP_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\n. ring_pow r (x:A) (ring_char r EXP n)`; `(:num)`]
      FINITE_IMAGE_INJ_EQ) THEN
    REWRITE_TAC[IN_UNIV; REWRITE_RULE[INFINITE] num_INFINITE] THEN
    BETA_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < j /\
          ring_pow r (x:A) (ring_char r EXP i) =
          ring_pow r x (ring_char r EXP j)
          ==> ?e. 0 < e /\ ring_pow r x (ring_char r EXP e) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `j - i:num` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW; GSYM EXP_ADD;
                 ARITH_RULE `(i:num) < j ==> (j - i) + i = j`];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`]);;

(* A rational number a/b in lowest terms lies in a valuation subring v of a  *)
(* field of characteristic 0 lying over the prime q iff q does not divide b. *)
(* The rational is ring_div l (ring_of_int l a) (ring_of_int l               *)
(* b) with b nonzero and coprime(a,b); stated for any field l of             *)
(* characteristic 0.                                                         *)
let VALUATION_LIES_OVER_RATIONAL_IN = prove
 (`!(l:A ring) v m q a b.
        ring_char l = 0 /\ prime q /\ valuation_lies_over l (v,m) q /\
        ~(b = &0) /\ coprime(a,b)
        ==> (ring_div l (ring_of_int l a) (ring_of_int l b) IN v <=>
             ~(&q divides b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int l n IN (v:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:A->bool)`; `n:int`] RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_OF_INT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_int l b = ring_0 (l:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&q divides (&1:int))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_of_int l a IN (m:A->bool)` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_of_int l a =
        ring_mul l (ring_div l (ring_of_int l a) (ring_of_int l b))
                   (ring_of_int (l:A ring) b)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; FIELD_MUL_LINV;
                     RING_OF_INT; RING_INV; RING_MUL_RID];
        ASM_MESON_TAC[]];
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(&q divides (&1:int))` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!a b d:int. coprime(a,b) /\ d divides a /\ d divides b
                    ==> d divides &1`) THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv l (ring_of_int l b) IN (v:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    ASM_SIMP_TAC[]]);;

(* For v lying over a prime p in a field k of characteristic 0 algebraic     *)
(* over its prime field, every element of the residue field has only         *)
(* finitely many powers.                                                     *)
let VALUATION_LIES_OVER_RESIDUE_FINITE_POWERS = prove
 (`!(k:A ring) v m p x.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        x IN ring_carrier(quotient_ring (subring_generated k v) m)
        ==> FINITE {ring_pow (quotient_ring (subring_generated k v) m) x n |
                    n IN (:num)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_RESIDUE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field(quotient_ring (subring_generated k v) (m:A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  ABBREV_TAC `R = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(subfield_generated (R:(A->bool)ring) {}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_SUBFIELD_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`I:(A->bool)->(A->bool)`;
                 `subfield_generated (R:(A->bool)ring) {}`;
                 `R:(A->bool)ring`; `x:A->bool`]
    FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  ASM_SIMP_TAC[FINITE_FINITE_FIELD_EXTENSION] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `ring_carrier(subring_generated (R:(A->bool)ring)
      ((x:A->bool) INSERT
       IMAGE (I:(A->bool)->(A->bool))
             (ring_carrier(subfield_generated (R:(A->bool)ring) {}))))` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`subring_generated (R:(A->bool)ring)
      ((x:A->bool) INSERT
       IMAGE (I:(A->bool)->(A->bool))
             (ring_carrier(subfield_generated R {})))`;
    `x:A->bool`; `n:num`] RING_POW) THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  ASM_REWRITE_TAC[IN_INSERT]);;

(* Every element a of that residue field satisfies a^(q^r) = a for some r >  *)
(* 0.                                                                        *)
(* k is a field of characteristic 0 algebraic over its prime                 *)
(* field, and the residue field is quotient_ring (subring_generated k v) m.  *)
let VALUATION_LIES_OVER_RESIDUE_FROBENIUS_FIXED = prove
 (`!(k:A ring) v m q a.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        a IN ring_carrier(quotient_ring (subring_generated k v) m)
        ==> ?r. 0 < r /\
                ring_pow (quotient_ring (subring_generated k v) m) a
                         (q EXP r) = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `a:A->bool`]
    VALUATION_LIES_OVER_RESIDUE_FINITE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ring_pow (quotient_ring (subring_generated k v) m) (a:A->bool)
                 (q EXP n) IN
        {ring_pow (quotient_ring (subring_generated k v) m) a n |
         n IN (:num)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `{ring_pow (quotient_ring (subring_generated k v) m) (a:A->bool) n |
      n IN (:num)}`;
    `a:A->bool`] FIELD_FINITE_FROBENIUS_POWERS_FIXED) THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL] THEN
  MESON_TAC[]);;

the_interface := valuationtr24_saved_interface;;
