(* ========================================================================= *)
(* Polynomials over a field extension whose roots or values are forced into  *)
(* the base field, and irreducibility from a cyclic action on the roots.     *)
(*                                                                           *)
(* Theorems (the base map is a field extension h from k to l):               *)
(*   POLY_UNIQUE_COMMON_ROOT_IN_BASE                                         *)
(*   POLY_IRREDUCIBLE_CYCLIC_ROOTS (the text needs only an endomorphism)     *)
(*   POLY_CONSTANT_VALUES_IN_BASE                                            *)
(* Shared lemma (used by the first two): POLY_SPLITS_OVER_DIVISOR.           *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* A divisor of a nonzero polynomial that splits over l splits over l.       *)
(* ------------------------------------------------------------------------- *)

let POLY_SPLITS_OVER_DIVISOR = prove
 (`!(h:A->B) k l p q.
        field_extension (k,l) h /\
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(p = poly_0 k) /\ poly_splits_over (k,l) h p /\
        ring_divides (poly_ring k (:1)) q p
        ==> poly_splits_over (k,l) h q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension; poly_splits_over] THEN
  STRIP_TAC THEN MATCH_MP_TAC POLY_SPLITS_DIVISOR THEN
  EXISTS_TAC `(h:A->B) o (p:(1->num)->A)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(:1)`]
    RING_MONOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `poly_ring (l:B ring) (:1)`;
                   `\p:(1->num)->A. (h:A->B) o p`; `p:(1->num)->A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES];
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `poly_ring (l:B ring) (:1)`;
                   `\p:(1->num)->A. (h:A->B) o p`; `q:(1->num)->A`;
                   `p:(1->num)->A`]
      RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

(* ------------------------------------------------------------------------- *)
(* The unique common root in l of a split separable a and of b lies in       *)
(* the base field.                                                           *)
(* ------------------------------------------------------------------------- *)

let POLY_UNIQUE_COMMON_ROOT_IN_BASE = prove
 (`!(h:A->B) k l a b x.
        field_extension (k,l) h /\
        a IN ring_carrier(poly_ring k (:1)) /\
        b IN ring_carrier(poly_ring k (:1)) /\
        poly_splits_over (k,l) h a /\ poly_separable k a /\
        x IN ring_carrier l /\
        poly_eval l (h o a) x = ring_0 l /\ poly_eval l (h o b) x = ring_0 l /\
        (!y. y IN ring_carrier l /\
             poly_eval l (h o a) y = ring_0 l /\
             poly_eval l (h o b) y = ring_0 l
             ==> y = x)
        ==> x IN IMAGE h (ring_carrier k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{y:B | y IN ring_carrier l /\ poly_eval l ((h:A->B) o a) y = ring_0 l /\
           poly_eval l (h o (b:(1->num)->A)) y = ring_0 l} SUBSET {x:B}`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~((a:(1->num)->A) = poly_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `poly_separable (k:A ring) (a:(1->num)->A)` THEN
    ASM_REWRITE_TAC[poly_separable; POLY_DERIV_0] THEN
    MP_TAC(ISPEC `poly_ring (k:A ring) (:1)` RING_COPRIME_00) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; TRIVIAL_POLY_RING] THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) (x:B)` ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[POLY_RING_CLAUSES];
      ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL_DEG_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`;
                 `a:(1->num)->A`] MINIMAL_POLYNOMIAL_DIVIDES) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`;
                 `b:(1->num)->A`] MINIMAL_POLYNOMIAL_DIVIDES) THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `m = minimal_polynomial (k,l) (h:A->B) (x:B)` THEN
  SUBGOAL_THEN
   `!c y. c IN ring_carrier(poly_ring (k:A ring) (:1)) /\
          ring_divides (poly_ring k (:1)) (m:(1->num)->A) c /\
          y IN ring_carrier (l:B ring) /\
          poly_eval l ((h:A->B) o m) y = ring_0 l
          ==> poly_eval l (h o c) y = ring_0 l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
                   `poly_extend (k,l) (h:A->B) (\v:1. (y:B))`;
                   `m:(1->num)->A`; `c:(1->num)->A`]
      RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_EVALUATE;
                 GSYM poly_eval; RING_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_splits_over (k,l) (h:A->B) (m:(1->num)->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_SPLITS_OVER_DIVISOR THEN EXISTS_TAC `a:(1->num)->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_separable (k:A ring) (m:(1->num)->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_SEPARABLE_DIVISOR THEN
    EXISTS_TAC `a:(1->num)->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:(1->num)->A`]
    POLY_SPLITS_OVER_SEPARABLE_ROOT_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD {x:B}` THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      UNDISCH_TAC
       `{y:B | y IN ring_carrier l /\ poly_eval l ((h:A->B) o a) y = ring_0 l /\
               poly_eval l (h o (b:(1->num)->A)) y = ring_0 l}
       SUBSET {x:B}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[CARD_SING]]);;

(* ------------------------------------------------------------------------- *)
(* A monic split separable p with roots y0 and r 0, ..., r (n - 1), y0       *)
(* not in the base field, and an endomorphism of l fixing the base field     *)
(* and cycling the r i, is irreducible.                                      *)
(* ------------------------------------------------------------------------- *)

let POLY_IRREDUCIBLE_CYCLIC_ROOTS = prove
 (`!(h:A->B) k l p f y0 (r:num->B) (n:num).
        field_extension (k,l) h /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        poly_splits_over (k,l) h p /\ poly_separable k p /\
        {x | x IN ring_carrier l /\ poly_eval l (h o p) x = ring_0 l} =
        y0 INSERT IMAGE r {i | i < n} /\
        ring_homomorphism(l,l) f /\
        (!c. c IN ring_carrier k ==> f(h c) = h c) /\
        (!i. i < n ==> f(r i) = r((i + 1) MOD n)) /\
        ~(y0 IN IMAGE h (ring_carrier k))
        ==> ring_irreducible (poly_ring k (:1)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y0:B) IN ring_carrier l /\
    poly_eval l ((h:A->B) o (p:(1->num)->A)) y0 = ring_0 l`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial (k:A ring) (p:(1->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(p:(1->num)->A) IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:(1->num)->A) = poly_0 (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) (y0:B)` ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[POLY_RING_CLAUSES];
      ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y0:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y0:B`]
    MINIMAL_POLYNOMIAL_DEG_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y0:B`;
                 `p:(1->num)->A`] MINIMAL_POLYNOMIAL_DIVIDES) THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN DISCH_TAC THEN
  ABBREV_TAC `m = minimal_polynomial (k,l) (h:A->B) (y0:B)` THEN
  SUBGOAL_THEN `ring_polynomial (k:A ring) (m:(1->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(m:(1->num)->A) IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) o (m:(1->num)->A) IN ring_carrier(poly_ring (l:B ring) (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B) o (h:A->B) o (m:(1->num)->A) = h o m`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `i:1->num` THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:(1->num)->A`]
      RING_POLYNOMIAL_IMP_POWERSERIES) THEN
    ASM_REWRITE_TAC[ring_powerseries] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l /\
        poly_eval l ((h:A->B) o (m:(1->num)->A)) z = ring_0 l
        ==> (f:B->B) z IN ring_carrier l /\
            poly_eval l (h o m) (f z) = ring_0 l`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `z:B`; `f:B->B`;
                   `(h:A->B) o (m:(1->num)->A)`]
      POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (l:B ring) /\
        poly_eval l ((h:A->B) o (m:(1->num)->A)) y = ring_0 l
        ==> poly_eval l (h o (p:(1->num)->A)) y = ring_0 l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
                   `poly_extend (k,l) (h:A->B) (\v:1. (y:B))`;
                   `m:(1->num)->A`; `p:(1->num)->A`]
      RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_EVALUATE;
                 GSYM poly_eval; RING_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_splits_over (k,l) (h:A->B) (m:(1->num)->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_SPLITS_OVER_DIVISOR THEN EXISTS_TAC `p:(1->num)->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_separable (k:A ring) (m:(1->num)->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_SEPARABLE_DIVISOR THEN
    EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. j < (n:num) /\ (r:num->B) j IN ring_carrier l /\
        poly_eval l ((h:A->B) o (m:(1->num)->A)) (r j) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    UNDISCH_TAC `~(poly_deg (k:A ring) (m:(1->num)->A) = 1)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:(1->num)->A`]
      POLY_SPLITS_OVER_SEPARABLE_ROOT_COUNT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD {y0:B}` THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `z:B` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN
         `(z:B) IN ring_carrier l /\
          poly_eval l ((h:A->B) o (p:(1->num)->A)) z = ring_0 l`
        MP_TAC THENL
         [CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SMT_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[CARD_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (r:num->B)(((j:num) + i) MOD (n:num)) IN ring_carrier l /\
        poly_eval l ((h:A->B) o (m:(1->num)->A)) (r((j + i) MOD n)) =
        ring_0 l`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_SIMP_TAC[ADD_CLAUSES; MOD_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `((j:num) + (i:num)) MOD (n:num) < n` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `((j:num) + SUC (i:num)) MOD (n:num) = ((j + i) MOD n + 1) MOD n`
    SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; ADD1] THEN
      ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_MOD_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:num->B)((((j:num) + (i:num)) MOD (n:num) + 1) MOD n) =
      (f:B->B)(r((j + i) MOD n))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < (n:num) ==> (r:num->B) i IN ring_carrier l /\
        poly_eval l ((h:A->B) o (m:(1->num)->A)) (r i) = ring_0 l`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:num) = ((j:num) + ((n:num) - j + i)) MOD n`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(j:num) + ((n:num) - j + (i:num)) = 1 * n + i`
      SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_MULT_ADD; MOD_LT]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\
         poly_eval l ((h:A->B) o (m:(1->num)->A)) x = ring_0 l} =
    {x | x IN ring_carrier l /\
         poly_eval l (h o (p:(1->num)->A)) x = ring_0 l}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:(1->num)->A) = p` MP_TAC THENL
   [ALL_TAC; DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC MONIC_DIVIDES_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:(1->num)->A`]
    POLY_SPLITS_OVER_SEPARABLE_ROOT_COUNT) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:(1->num)->A`]
    POLY_SPLITS_OVER_SEPARABLE_ROOT_COUNT) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;
