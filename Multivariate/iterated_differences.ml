(* ========================================================================= *)
(* Iterated differences of functions of one real variable.                   *)
(*                                                                           *)
(* The m-th difference with step t of a function u is                        *)
(*   ITER m (\h x. h x - h(x + t)) u.                                        *)
(* If a family hh q (q in a set dom) of functions real^1 -> real^N is closed *)
(* under finitely many "derivations" dl l in the sense that the derivative   *)
(* of hh q is the combination sum over l in s of c l % hh (dl l q), and if   *)
(* all the members hh (dl l1 (... (dl lm q))) are bounded by b, then the     *)
(* m-th difference of hh q is bounded by (sum |c l| * |t|)^m * b             *)
(* (ITERATED_DIFFERENCE_BOUND). This is the estimate that replaces m         *)
(* integrations by parts in the decay of a Fourier transform when the        *)
(* translation by the step multiplies the character by -1: the transform of  *)
(* the m-th difference is then 2^m times the transform.                      *)
(*                                                                           *)
(* type_invention_error is switched off before every needs line (library     *)
(* files that invent type variables fail to load when a caller has it on)    *)
(* and put back after the last one. The file pins the numeral priority to    *)
(* the reals after its needs lines and restores the interface at the end.    *)
(* ========================================================================= *)

let iterated_differences_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Multivariate/derivatives.ml";;
type_invention_error := iterated_differences_saved_tie;;

let iterated_differences_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Derivatives of finite sums and of shifts.                                 *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_VSUM = prove
 (`!(f:A->real^1->real^N) (f':A->real^N) net s.
        FINITE s /\ (!a. a IN s ==> (f a has_vector_derivative f' a) net)
        ==> ((\x. vsum s (\a. f a x)) has_vector_derivative vsum s f') net`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; HAS_VECTOR_DERIVATIVE_CONST; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
  ASM_SIMP_TAC[ETA_AX]);;

let HAS_VECTOR_DERIVATIVE_SHIFT = prove
 (`!(f:real^1->real^N) f' x t.
        (f has_vector_derivative f') (at (x + t))
        ==> ((\x. f(x + t)) has_vector_derivative f') (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. x + t`; `f:real^1->real^N`; `vec 1:real^1`; `f':real^N`;
    `x:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; DROP_VEC; VECTOR_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. x`; `vec 1:real^1`; `\x:real^1. t:real^1`; `vec 0:real^1`;
    `at (x:real^1)`] HAS_VECTOR_DERIVATIVE_ADD) THEN
  REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
              VECTOR_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The derivative and the bound of an iterated difference.                   *)
(* ------------------------------------------------------------------------- *)

let ITERATED_DIFFERENCE_DERIVATIVE = prove
 (`!(s:J->bool) (c:J->real) (t:real^1) m (u:real^1->real^N)
    (ul:J->real^1->real^N).
        FINITE s /\
        (!x. (u has_vector_derivative vsum s (\l. c l % ul l x)) (at x))
        ==> !x. (ITER m (\h x. h x - h(x + t)) u has_vector_derivative
                 vsum s (\l. c l % ITER m (\h x. h x - h(x + t)) (ul l) x))
                (at x)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER] THENL [SIMP_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`u:real^1->real^N`; `ul:J->real^1->real^N`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:real^1` THEN
  ASM_SIMP_TAC[VECTOR_SUB_LDISTRIB; VSUM_SUB] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SHIFT THEN ASM_REWRITE_TAC[]]);;

let ITERATED_DIFFERENCE_BOUND = prove
 (`!(dom:Q->bool) (dl:J->Q->Q) (hh:Q->real^1->real^N) (s:J->bool)
    (c:J->real) (t:real^1).
        FINITE s /\
        (!q l. q IN dom /\ l IN s ==> dl l q IN dom) /\
        (!q x. q IN dom
               ==> (hh q has_vector_derivative
                    vsum s (\l. c l % hh (dl l q) x)) (at x))
        ==> !m q b.
              q IN dom /\
              (!ls x. LENGTH ls = m /\ ALL (\l. l IN s) ls
                      ==> norm(hh (ITLIST dl ls q) x) <= b)
              ==> !x. norm(ITER m (\h x. h x - h(x + t)) (hh q) x) <=
                      (sum s (\l. abs(c l)) * norm t) pow m * b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER; LENGTH_EQ_NIL; real_pow; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`[]:J list`; `x:real^1`]) THEN
    REWRITE_TAC[ALL; ITLIST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:Q`; `b:real`] THEN STRIP_TAC THEN
  X_GEN_TAC `x:real^1` THEN REWRITE_TAC[ITER] THEN
  MP_TAC(ISPECL
   [`ITER m (\h x. h x - h(x + t)) ((hh:Q->real^1->real^N) q)`;
    `\x. vsum (s:J->bool)
           (\l. c l % ITER m (\h x. h x - h(x + t))
                        ((hh:Q->real^1->real^N) ((dl:J->Q->Q) l q)) x)`;
    `(:real^1)`;
    `sum (s:J->bool) (\l. abs(c l)) *
     (sum s (\l. abs(c l)) * norm(t:real^1)) pow m * b`]
   VECTOR_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ITERATED_DIFFERENCE_DERIVATIVE THEN ASM_SIMP_TAC[];
      X_GEN_TAC `y:real^1` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum (s:J->bool)
            (\l. abs(c l) *
                 (sum s (\l. abs(c l)) * norm(t:real^1)) pow m * b)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `l:J` THEN DISCH_TAC THEN REWRITE_TAC[NORM_MUL] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(dl:J->Q->Q) l q`; `b:real`]) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_SIMP_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`ls:J list`; `z:real^1`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND ls [l:J]`; `z:real^1`]) THEN
        ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ALL_APPEND; ALL;
                        ITLIST_APPEND; ITLIST; ADD_CLAUSES];
        REWRITE_TAC[SUM_RMUL; REAL_LE_REFL]]];
    DISCH_THEN(MP_TAC o SPECL [`x:real^1`; `x + t:real^1`]) THEN
    REWRITE_TAC[VECTOR_ARITH `x - (x + t):real^1 = --t`; NORM_NEG] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_pow] THEN CONV_TAC REAL_RING]);;

the_interface := iterated_differences_saved_interface;;
