(* ========================================================================= *)
(* AN ABSOLUTE VALUE WHOSE UNIT BALL IS A GIVEN VALUATION SUBRING OVER A     *)
(* PRIME, in an algebraic extension of the rationals.                        *)
(*                                                                           *)
(* Setting: a field k of characteristic 0 that is algebraic over its prime   *)
(* subfield (or: an algebraic extension h: rational_field -> k), a           *)
(* valuation subring v of k with maximal ideal m lying over a prime p        *)
(* (valuation_lies_over k (v,m) p of FLT/galrep.ml: the image of p           *)
(* lies in m). Nothing is asked of k beyond that: it need not be             *)
(* algebraically closed, nor of finite degree.                               *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  ALGEBRAIC_EXTENSION_PRIME_FIELD_PRIME_SUBFIELD: an algebraic extension   *)
(*     of a prime field is algebraic over its own prime subfield.            *)
(*  RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD: an algebraic extension of   *)
(*     rational_field has characteristic 0 and is algebraic over its prime   *)
(*     subfield (the two forms of "algebraic over Q" of the tree).           *)
(*  VALUATION_LIES_OVER_NONTRIVIAL: in characteristic 0 a valuation subring  *)
(*     over p <> 0 is not the whole field, and its maximal ideal is not      *)
(*     {0}: p is a nonzero element of m. (This is how the degenerate case    *)
(*     m = {0}, where every absolute value with unit ball v is trivial, is   *)
(*     excluded.)                                                            *)
(*  VALUATION_LIES_OVER_ABSOLUTE_VALUE: some nonarchimedean absolute value   *)
(*     f of k has unit ball v, open unit ball m and f p = 1 / p.             *)
(*  VALUATION_LIES_OVER_RANK_ONE: v has rank one: every nonzero x of k       *)
(*     divides in v some power of every y of m.                              *)
(*  RATIONAL_VALUATION_LIES_OVER_ABSOLUTE_VALUE: the same absolute value     *)
(*     for an algebraic extension h of rational_field.                       *)
(*  QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE: the form with the constant      *)
(*     absolute_value that the covering theory takes (there k is also        *)
(*     algebraically closed; that antecedent is not used).                   *)
(*                                                                           *)
(* The proofs: the absolute value is that of ANT/valuation_rank_one.ml       *)
(* (ALGEBRAIC_VALUATION_SUBRING_ABSOLUTE_VALUE, from the theory of number    *)
(* fields); its open unit ball is m by VALUATION_SUBRING_MAXIMAL_IDEAL_      *)
(* ABSOLUTE_VALUE and rank one follows by VALUATION_SUBRING_RANK_ONE_        *)
(* ABSOLUTE_VALUE of ANT/valuation_absolute.ml; the bridge from              *)
(* rational_field is PRIME_SUBFIELD_MONOMORPHIC_IMAGE with ALGEBRAIC_        *)
(* EXTENSION_TRANS_EQ.                                                       *)
(*                                                                           *)
(* Each needs line is read as in a fresh load of that file. The text is      *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_abv_exists_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := false;;
needs "ANT/valuation_absolute.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Library/rational_field.ml";;
type_invention_error := true;;

let mg_abv_exists_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An algebraic extension of a prime field is algebraic over its own prime   *)
(* subfield.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_EXTENSION_PRIME_FIELD_PRIME_SUBFIELD = prove
 (`!(k:A ring) (l:B ring) h.
        subfield_generated k {} = k /\ algebraic_extension (k,l) h
        ==> algebraic_extension (subfield_generated l {},l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field_extension (k,subfield_generated l {}) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
                 `subfield_generated (l:B ring) {}`; `l:B ring`]
    ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two forms of "algebraic over the rationals": an algebraic extension   *)
(* of rational_field has characteristic 0 and is algebraic over its prime    *)
(* subfield.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD = prove
 (`!(k:A ring) h.
        algebraic_extension (rational_field,k) h
        ==> ring_char k = 0 /\
            algebraic_extension (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[field_extension] o
      CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ;
                RING_CHAR_SUBFIELD_GENERATED; REAL_RING_CHAR];
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      ALGEBRAIC_EXTENSION_PRIME_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RATIONAL_FIELD_EMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* In characteristic 0 a valuation subring over p <> 0 is not the whole      *)
(* field: p is a nonzero element of its maximal ideal.                       *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_NONTRIVIAL = prove
 (`!(k:A ring) v m p.
        ring_char k = 0 /\ ~(p = 0) /\ valuation_lies_over k (v,m) p
        ==> ring_of_num k p IN m /\ ~(ring_of_num k p = ring_0 k) /\
            ~(m = {ring_0 k}) /\ ~(v = ring_carrier k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[valuation_lies_over; RING_OF_INT_OF_NUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) p = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_of_num (k:A ring) p IN {ring_0 k}` THEN
    ASM_REWRITE_TAC[IN_SING];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_carrier(k:A ring)`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num (k:A ring) p` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_OF_NUM; RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* THE ABSOLUTE VALUE of a valuation subring over a prime p, for a field of  *)
(* characteristic 0 algebraic over its prime subfield: unit ball v, open     *)
(* unit ball m, and the value 1 / p at p.                                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_ABSOLUTE_VALUE = prove
 (`!(k:A ring) v m p.
        ring_char k = 0 /\
        algebraic_extension (subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p
        ==> ?f. nonarchimedean_absolute_value k f /\
                (!x. x IN ring_carrier k ==> (x IN v <=> f x <= &1)) /\
                (!x. x IN ring_carrier k ==> (x IN m <=> f x < &1)) /\
                f(ring_of_num k p) = inv(&p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    ALGEBRAIC_VALUATION_SUBRING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:A->real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->real`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Such a valuation subring has rank one (the criterion of ANT/valuation_    *)
(* absolute.ml): every nonzero x divides in v a power of every y of m.       *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_RANK_ONE = prove
 (`!(k:A ring) v m p.
        ring_char k = 0 /\
        algebraic_extension (subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p
        ==> !x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
                  ==> ?n. ring_div k (ring_pow k y n) x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_NONTRIVIAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->real` STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RANK_ONE_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `f:A->real` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same absolute value for an algebraic extension of rational_field.     *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_VALUATION_LIES_OVER_ABSOLUTE_VALUE = prove
 (`!(k:A ring) h v m p.
        algebraic_extension (rational_field,k) h /\
        prime p /\ valuation_lies_over k (v,m) p
        ==> ?f. nonarchimedean_absolute_value k f /\
                (!x. x IN ring_carrier k ==> (x IN v <=> f x <= &1)) /\
                (!x. x IN ring_carrier k ==> (x IN m <=> f x < &1)) /\
                f(ring_of_num k p) = inv(&p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC VALUATION_LIES_OVER_ABSOLUTE_VALUE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD THEN
  EXISTS_TAC `h:real->A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The form that the theory of coverings takes: an absolute value (the       *)
(* constant absolute_value) with unit ball v. The field is algebraically     *)
(* closed there; that antecedent is not used.                                *)
(* ------------------------------------------------------------------------- *)

let QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE = prove
 (`!(k0:B ring) (hq:real->B) q v m.
        algebraically_closed_field k0 /\
        algebraic_extension (rational_field,k0) hq /\ prime q /\
        valuation_lies_over k0 (v,m) q
        ==> ?abv. absolute_value k0 abv /\
                  (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`;
                 `q:num`] RATIONAL_VALUATION_LIES_OVER_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:B->real` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

the_interface := mg_abv_exists_saved_interface;;
type_invention_error := mg_abv_exists_saved_tie;;
