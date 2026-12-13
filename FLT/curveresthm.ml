(* ========================================================================= *)
(* The residue theorem for function fields over an algebraically closed k,   *)
(* in every characteristic.                                                  *)
(*                                                                           *)
(* CURVE_RESIDUE_THEOREM_FAMILY: for any family u of elements of order 1     *)
(* and canonical residue data R for u, the traces of the residues of a       *)
(* differential om sum to 0. The route: the poles S of om are finitely many  *)
(* (the canonical divisor);                                                  *)
(* an adapted separating x has x = u w modulo m_w^(M+2) at each pole         *)
(* (CURVE_ADAPTED_ELEMENT_EXISTS), so each residue for u w is the residue    *)
(* for x (CURVE_CANONICAL_RESIDUE_CLOSE_UNIFORMIZERS); with om = g dx and G  *)
(* the trace of g to k(x), G is regular away from x = 0 and of degree at     *)
(* most -2 (the trace of a regular differential is regular,                  *)
(* CURVE_TRACE_DIFFERENTIAL_REGULAR), and at x = 0 the trace at the fibre    *)
(* modulo m^N (CURVE_TRACE_FIBRE_CONGRUENCE) gives the sum of the residues   *)
(* at the poles as the residue of G dx; the residue theorem on k(x) at x - a *)
(* (RATFUNC_RESIDUES_SUM_ZERO) ends it. No completions, Tate residues or     *)
(* Cartier operator.                                                         *)
(*                                                                           *)
(* The theorems: CURVE_RESIDUE_THEOREM_K, RATFUNC_RESIDUE_THEOREM_K,         *)
(* CURVE_RESIDUE_THEOREM_OF_K, CURVE_RESIDUE_THEOREM; then coordinate        *)
(* independence (CURVE_RESIDUE_COORDINATE_INDEPENDENT), the                  *)
(* polar-differential sum and the fibre-values theorem.                      *)
(*                                                                           *)
(* The residue theorem is written out with curve_residue_sum (k,l) h R om    *)
(* (\w. f), the diagonal adele of f being \w. f. Some hypotheses are kept    *)
(* where the proofs do not need them.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 57 of the 67 theorems of this file are kept.  *)

needs "FLT/curvelinsys.ml";;
needs "FLT/curveresdata.ml";;
needs "FLT/curvetracediff.ml";;

(* ------------------------------------------------------------------------- *)
(* Residue data at a place: sums, expansions, traces                         *)
(* ------------------------------------------------------------------------- *)

(* Local residue data with the lets unfolded                                 *)
let CURVE_LOCAL_RESIDUE_DATA_IFF = prove
 (`!k l (h:A->B) w t res.
        curve_local_residue_data (k,l) h w t res <=>
        (!x. x IN ring_carrier l
             ==> res x IN
                 ring_carrier
                  (quotient_ring (subring_generated l w)
                    {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})) /\
        (!x y. x IN ring_carrier l /\ y IN ring_carrier l
               ==> res(ring_add l x y) =
                   ring_add
                    (quotient_ring (subring_generated l w)
                      {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
                    (res x) (res y)) /\
        (!c x. c IN ring_carrier k /\ x IN ring_carrier l
               ==> res(ring_mul l (h c) x) =
                   ring_mul
                    (quotient_ring (subring_generated l w)
                      {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
                    (ring_coset (subring_generated l w)
                      {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
                      (h c))
                    (res x)) /\
        (!x. x IN w
             ==> res x =
                 ring_0
                  (quotient_ring (subring_generated l w)
                    {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})) /\
        (!x. x IN ring_carrier l /\ ring_mul l t x IN w
             ==> res x =
                 ring_coset (subring_generated l w)
                  {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
                  (ring_mul l t x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_local_residue_data] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* Local residue data commute with finite sums                               *)
let CURVE_LOCAL_RESIDUE_RING_SUM = prove
 (`!k l (h:A->B) w t res (s:K->bool) f.
        curve_place (k,l) h w /\ curve_local_residue_data (k,l) h w t res /\
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier l)
        ==> res(ring_sum l s f) =
            ring_sum (quotient_ring (subring_generated l w)
                       {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
                     s (\i. res(f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CURVE_LOCAL_RESIDUE_DATA_IFF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_SUM]);;

(* At a rational place the trace of the class of h c is c                    *)
let CURVE_RESIDUE_TRACE_CLASS_CONST = prove
 (`!k l (h:A->B) w c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ c IN ring_carrier k
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
              h)
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
                 (h c)) = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_coset (subring_generated l w)
      {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o (h:A->B)`;
    `k:A ring`;
    `quotient_ring (subring_generated l w)
      {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}:(B->bool)ring`;
    `c:A`] ALGEBRA_TRACE_NORM_BASE) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_OF_NUM_1; RING_MUL_LID]);;

let FIELD_INV_MUL_CANCEL_RIGHT = prove
 (`!(f:A ring) a b c.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(a = ring_0 f) /\ ~(b = ring_0 f)
        ==> ring_mul f (ring_inv f (ring_mul f a b)) (ring_mul f c b) =
            ring_mul f c (ring_inv f a)`,
  FIELD_TAC);;

(* The residue of t^-M z for a t-expansion of z below M                      *)
let CURVE_RESIDUE_EXPANSION = prove
 (`!k l (h:A->B) w t res c M z.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        curve_canonical_residue_data (k,l) h w t res /\
        1 <= M /\ (!i. c i IN ring_carrier k) /\ z IN ring_carrier l /\
        (ring_sub l z
          (ring_sum l {i | i < M}
            (\i. ring_mul l (h(c i)) (ring_pow l t i))) = ring_0 l \/
         &M <= curve_ord l w
                (ring_sub l z
                  (ring_sum l {i | i < M}
                    (\i. ring_mul l (h(c i)) (ring_pow l t i)))))
        ==> res(ring_mul l (ring_inv l (ring_pow l t M)) z) =
            ring_coset (subring_generated l w)
             {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
             (h(c(M - 1)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_canonical_residue_data]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CURVE_LOCAL_RESIDUE_DATA_IFF]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ABBREV_TAC `m = {y | y IN (w:B->bool) /\
                       (y = ring_0 (l:B ring) \/ ~(ring_inv l y IN w))}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  SUBGOAL_THEN `!n. ring_pow l (t:B) n IN ring_carrier l /\
                    ~(ring_pow l t n = ring_0 l)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < M
        ==> res(ring_mul l (ring_inv l (ring_pow l t M))
                 (ring_mul l (h((c:num->A) i)) (ring_pow l (t:B) i))) =
            if i = M - 1
            then ring_coset (subring_generated l w) m (h(c(M - 1)))
            else ring_0(quotient_ring (subring_generated l w) m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow l (t:B) M =
                  ring_mul l (ring_pow l t (M - i)) (ring_pow l t i)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(i:num) < M` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_pow l (t:B) (M - i)`;
                   `ring_pow l (t:B) i`; `(h:A->B)((c:num->A) i)`]
      FIELD_INV_MUL_CANCEL_RIGHT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(h:A->B)((c:num->A) i) IN w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B)((c:num->A) i) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `M - i = 1` SUBST1_TAC THENL
       [UNDISCH_TAC `i = M - 1` THEN UNDISCH_TAC `1 <= M` THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_1] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `ring_mul l ((h:A->B)((c:num->A) i)) (ring_inv l (t:B))`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_MUL_INV_CANCEL] THEN
      DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `M - i = (M - i - 1) + 1` SUBST1_TAC THENL
     [UNDISCH_TAC `(i:num) < M` THEN UNDISCH_TAC `~(i = M - 1)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN
    FIRST_ASSUM(MP_TAC o SPEC `M - i - 1` o CONJUNCT2 o
      GEN_REWRITE_RULE I [curve_canonical_residue_data]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(i:num) < M` THEN UNDISCH_TAC `~(i = M - 1)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `Sm = ring_sum l {i | i < M}
                    (\i. ring_mul l ((h:A->B)((c:num->A) i))
                                    (ring_pow l (t:B) i))` THEN
  SUBGOAL_THEN `(Sm:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "Sm" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (ring_inv l (ring_pow l (t:B) M)) = --(&M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_pow l (t:B) M`] CURVE_ORD_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `t:B`; `M:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_TAC THEN DISCH_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_inv l (ring_pow l t M)) (ring_sub l z Sm) IN (w:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `--(&M):int`; `&M:int`; `ring_inv l (ring_pow l (t:B) M)`;
      `ring_sub l z (Sm:B)`] CURVE_APPROX_NEAR_MUL) THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; INT_LE_REFL] THEN
    REWRITE_TAC[INT_ADD_LINV] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (ring_pow l (t:B) M) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_inv l (ring_pow l t M)) z =
    ring_add l
     (ring_sum l {i | i < M}
       (\i. ring_mul l (ring_inv l (ring_pow l t M))
             (ring_mul l ((h:A->B)((c:num->A) i)) (ring_pow l (t:B) i))))
     (ring_mul l (ring_inv l (ring_pow l t M)) (ring_sub l z Sm))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`;
      `\i. ring_mul l ((h:A->B)((c:num->A) i)) (ring_pow l (t:B) i)`;
      `ring_inv l (ring_pow l (t:B) M)`; `{i:num | i < M}`]
      RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(INST [`ring_inv l (ring_pow l (t:B) M)`,`a:B`] (RING_RULE
     `ring_mul l (a:B) z = ring_add l (ring_mul l a Sm)
                                      (ring_mul l a (ring_sub l z Sm))`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < M
        ==> ring_mul l (ring_inv l (ring_pow l t M))
             (ring_mul l ((h:A->B)((c:num->A) i)) (ring_pow l (t:B) i)) IN
            ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ASSUME
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l
          ==> res(ring_add l x y) =
              ring_add (quotient_ring (subring_generated l w) m)
                       ((res:B->B->bool) x) (res y)`) o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM; RING_MUL; RING_SUB]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
    `res:B->B->bool`; `{i:num | i < M}`;
    `\i. ring_mul l (ring_inv l (ring_pow l t M))
          (ring_mul l ((h:A->B)((c:num->A) i)) (ring_pow l (t:B) i))`]
    CURVE_LOCAL_RESIDUE_RING_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l w) m ((h:A->B)(c(M - 1))) IN
    ring_carrier (quotient_ring (subring_generated l w) m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (quotient_ring (subring_generated l w) m) {i | i < M}
     (\i. res(ring_mul l (ring_inv l (ring_pow l t M))
               (ring_mul l ((h:A->B)((c:num->A) i)) (ring_pow l (t:B) i)))) =
    ring_sum (quotient_ring (subring_generated l w) m) {i | i < M}
     (\i. if i = M - 1
          then ring_coset (subring_generated l w) m (h(c(M - 1)))
          else ring_0(quotient_ring (subring_generated l w) m))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_ADD_RZERO] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  UNDISCH_TAC `1 <= M` THEN UNDISCH_TAC `~(M - 1 < M)` THEN ARITH_TAC);;

(* Expansions in a uniformizer at a rational place                           *)
let CURVE_UNIFORMIZER_EXPANSION_EXISTS = prove
 (`!k l (h:A->B) w t z n.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\ z IN w
        ==> ?c. (!i. c i IN ring_carrier k) /\
                (ring_sub l z
                  (ring_sum l {i | i < n}
                    (\i. ring_mul l (h(c i)) (ring_pow l t i))) = ring_0 l \/
                 &n <= curve_ord l w
                        (ring_sub l z
                          (ring_sum l {i | i < n}
                            (\i. ring_mul l (h(c i)) (ring_pow l t i)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow l (t:B) n IN ring_carrier l /\
                    ~(ring_pow l t n = ring_0 l)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
 [EXISTS_TAC `\i:num. ring_0 (k:A ring)` THEN
    REWRITE_TAC[RING_0; LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    ASM_MESON_TAC[CURVE_PLACE_ORD_NONNEG];
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num->A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN
    SUBGOAL_THEN
     `!d:num->A. (!i. i < n ==> d i = c i) /\ d n IN ring_carrier k
                 ==> ring_sum l {i | i < SUC n}
                      (\i. ring_mul l ((h:A->B)(d i)) (ring_pow l (t:B) i)) =
                     ring_add l (ring_mul l (h(d n)) (ring_pow l t n))
                      (ring_sum l {i | i < n}
                        (\i. ring_mul l (h(c i)) (ring_pow l t i)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `d:num->A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `{i:num | i < SUC n} = n INSERT {i | i < n}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
                   RING_MUL; RING_HOMOMORPHISM_IN_CARRIER] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC
     `E = ring_sub l z (ring_sum l {i | i < n}
            (\i. ring_mul l ((h:A->B)((c:num->A) i)) (ring_pow l (t:B) i)))`
              THEN
    SUBGOAL_THEN `(E:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN ASM_SIMP_TAC[RING_SUB; RING_SUM]; ALL_TAC] THEN
    ASM_CASES_TAC `E:B = ring_0 l` THEN ASM_REWRITE_TAC[] THENL
  [EXISTS_TAC `\i:num. if i = n then ring_0 k else (c:num->A) i` THEN
     CONJ_TAC THENL
      [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
       ASM_REWRITE_TAC[RING_0];
       ALL_TAC] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. if i = n then ring_0 k else
       (c:num->A) i`) THEN
     REWRITE_TAC[] THEN ANTS_TAC THENL
      [REWRITE_TAC[RING_0] THEN GEN_TAC THEN DISCH_TAC THEN
       COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[LT_REFL];
       DISCH_THEN SUBST1_TAC] THEN
     FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
     ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_SUM];
   DISCH_TAC THEN
     ABBREV_TAC `r = ring_mul l (E:B) (ring_inv l (ring_pow l (t:B) n))` THEN
     SUBGOAL_THEN `(r:B) IN ring_carrier l` ASSUME_TAC THENL
      [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
     SUBGOAL_THEN `ring_mul l (ring_pow l (t:B) n) r = E` ASSUME_TAC THENL
      [EXPAND_TAC "r" THEN MATCH_MP_TAC FIELD_MUL_MUL_INV_CANCEL THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     SUBGOAL_THEN `(r:B) IN w` ASSUME_TAC THENL
      [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
         CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
       ASM_REWRITE_TAC[] THEN EXPAND_TAC "r" THEN
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `E:B`;
         `ring_inv l (ring_pow l (t:B) n)`] CURVE_ORD_MUL) THEN
       ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                      `ring_pow l (t:B) n`] CURVE_ORD_INV) THEN
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                      `t:B`; `n:num`] CURVE_ORD_POW) THEN
       ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
       UNDISCH_TAC `&n <= curve_ord l w (E:B)` THEN INT_ARITH_TAC;
       ALL_TAC] THEN
     ABBREV_TAC `b = curve_eval (k,l) (h:A->B) w r` THEN
     SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
      [EXPAND_TAC "b" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
     SUBGOAL_THEN
      `ring_sub l (r:B) (h(b:A)) = ring_0 l \/
       &1 <= curve_ord l w (ring_sub l r (h b))`
     ASSUME_TAC THENL
      [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
         CURVE_APPROX_NEAR_SUB_SYM) THEN
       ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN
       MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
         CURVE_APPROX_NEAR_IDEAL) THEN
       ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN
       MATCH_MP_TAC CURVE_EVAL_IN_IDEAL THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
         CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
   EXISTS_TAC `\i:num. if i = n then b else (c:num->A) i` THEN
     CONJ_TAC THENL
      [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. if i = n then b else (c:num->A) i`)
       THEN
     REWRITE_TAC[] THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
       COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[LT_REFL];
       DISCH_THEN SUBST1_TAC] THEN
     SUBGOAL_THEN `(h:A->B) b IN ring_carrier l` ASSUME_TAC THENL
      [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
   SUBGOAL_THEN
      `ring_sub l z
        (ring_add l (ring_mul l ((h:A->B) b) (ring_pow l (t:B) n))
         (ring_sum l {i | i < n}
           (\i. ring_mul l (h((c:num->A) i)) (ring_pow l t i)))) =
       ring_mul l (ring_pow l t n) (ring_sub l r (h b))`
     SUBST1_TAC THENL
      [MP_TAC(INST
        [`ring_mul l ((h:A->B) b) (ring_pow l (t:B) n)`,`a:B`;
         `ring_sum l {i | i < n}
           (\i. ring_mul l ((h:A->B)((c:num->A) i)) (ring_pow l (t:B)
             i))`,`s:B`]
        (RING_RULE `ring_sub l (z:B) (ring_add l a s) =
                    ring_sub l (ring_sub l z s) a`)) THEN
       ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM; RING_MUL]; ALL_TAC] THEN
       DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
       SUBST1_TAC(SYM(ASSUME `ring_mul l (ring_pow l (t:B) n) r = E`)) THEN
       MP_TAC(INST [`ring_pow l (t:B) n`,`a:B`; `(h:A->B) b`,`d:B`] (RING_RULE
         `ring_sub l (ring_mul l (a:B) r) (ring_mul l d a) =
          ring_mul l a (ring_sub l r d)`)) THEN
       ASM_SIMP_TAC[];
       ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
         `&n:int`; `&1:int`; `ring_pow l (t:B) n`;
         `ring_sub l r ((h:A->B) b)`] CURVE_APPROX_NEAR_MUL) THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                      `t:B`; `n:num`] CURVE_ORD_POW) THEN
     ASM_SIMP_TAC[RING_SUB; INT_MUL_RID; INT_LE_REFL; GSYM INT_OF_NUM_SUC]]]);;

(* ------------------------------------------------------------------------- *)
(* The base map, and R2 and R3 for a tower over k(x)                         *)
(* ------------------------------------------------------------------------- *)

(* Objects over k depend only on the base map on k                           *)
let CURVE_BASE_MAP_CONG = prove
 (`!k l (h:A->B) h'.
        (!c. c IN ring_carrier k ==> h' c = h c)
        ==> curve_place (k,l) h' = curve_place (k,l) h /\
            curve_place_degree (k,l) h' = curve_place_degree (k,l) h /\
            kahler_module (k,l) h' = kahler_module (k,l) h /\
            kahler_d (k,l) h' = kahler_d (k,l) h /\
            curve_kahler_coeff (k,l) h' = curve_kahler_coeff (k,l) h /\
            (field_extension (k,l) h' <=> field_extension (k,l) h) /\
            (finitely_generated_extension (k,l) h' <=>
             finitely_generated_extension (k,l) h) /\
            (curve_over (k,l) h' <=> curve_over (k,l) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (h':A->B) (ring_carrier k) = IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h':A->B`; `h:A->B`]
    CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `l:B ring`; `h':A->B`; `h:A->B`]
    KAHLER_MODULE_BASE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (k,l) (h':A->B) <=> field_extension (k,l) h`
  ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_EQ THENL
     [EXISTS_TAC `h':A->B`; EXISTS_TAC `h:A->B`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; curve_kahler_coeff; finitely_generated_extension;
              curve_over; curve_has_principal_divisors] THEN
  ASM_REWRITE_TAC[]);;

(* k(x) is a finitely generated curve over k                                 *)
let RATFUNC_TOWER_BASICS = prove
 (`!k:A ring.
        field k
        ==> field_extension (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) /\
            finitely_generated_extension (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) /\
            curve_over (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION; CURVE_OVER_RATFUNC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`] RATFUNC_TOWER_SUBFIELD) THEN
  ASM_SIMP_TAC[FINITE_EXTENSION_ISOMORPHISM; RING_ISOMORPHISM_I;
               SEPARABLE_EXTENSION_REFL; I_O_ID; I_THM; RATFUNC_BASICS] THEN
  STRIP_TAC THEN MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
  EXISTS_TAC
   `ring_fractionate (poly_ring (k:A ring) (:1))
      {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)` THEN
  ASM_SIMP_TAC[RATFUNC_X; RATFUNC_FIELD_EXTENSION]);;

(* R3 for a tower over k(x), with the base map of l                          *)
let CURVE_TOWER_TRACE_REGULAR = prove
 (`!k l (h:A->B) g v p gq.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        separable_extension (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        curve_place (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v /\
        p IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        curve_ord (fraction_ring(poly_ring k (:1))) v p = &1 /\
        gq IN ring_carrier l /\
        (!w. curve_place (k,l) h w /\
             (!y. y IN ring_carrier(fraction_ring(poly_ring k (:1)))
                  ==> (g y IN w <=> y IN v))
             ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                  (SND(kahler_module (k,l) h) gq (kahler_d (k,l) h (g p))) IN
                 w)
        ==> algebra_trace (fraction_ring(poly_ring k (:1)),l) g gq IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`]
    CURVE_BASE_MAP_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `l:B ring`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `v:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `p:((1->num)->A)#((1->num)->A)->bool`; `gq:B`]
    CURVE_TRACE_DIFFERENTIAL_REGULAR) THEN
  ASM_SIMP_TAC[RATFUNC_TOWER_BASICS]);;

(* R2 for a tower over k(x), with the base map of l                          *)
let CURVE_TOWER_TRACE_FIBRE = prove
 (`!k l (h:A->B) g v ps y z N.
        field_extension (k,l) h /\
        finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        separable_extension (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        curve_place (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v /\
        curve_place_degree (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v = 1 /\
        FINITE ps /\ 1 <= N /\
        (!w. w IN ps
             ==> curve_place (k,l) h w /\
                 (!x. x IN ring_carrier(fraction_ring(poly_ring k (:1)))
                      ==> (g x IN w <=> x IN v)) /\
                 curve_place_degree (k,l) h w = 1 /\
                 ramification_index
                  (subring_generated (fraction_ring(poly_ring k (:1))) v,
                   subring_generated l w) g
                  {u | u IN w /\ (u = ring_0 l \/ ~(ring_inv l u IN w))} =
                 1 /\
                 y w IN v /\
                 (ring_sub l z (g(y w)) = ring_0 l \/
                  &N <= curve_ord l w (ring_sub l z (g(y w))))) /\
        z IN ring_carrier l /\
        (!w. curve_place (k,l) h w /\
             (!x. x IN ring_carrier(fraction_ring(poly_ring k (:1)))
                  ==> (g x IN w <=> x IN v)) /\
             ~(w IN ps)
             ==> z = ring_0 l \/
                 &(ramification_index
                    (subring_generated (fraction_ring(poly_ring k (:1))) v,
                     subring_generated l w) g
                    {u | u IN w /\
                         (u = ring_0 l \/ ~(ring_inv l u IN w))} *
                   N) <= curve_ord l w z)
        ==> algebra_trace (fraction_ring(poly_ring k (:1)),l) g z IN v /\
            (ring_sub (fraction_ring(poly_ring k (:1)))
              (algebra_trace (fraction_ring(poly_ring k (:1)),l) g z)
              (ring_sum (fraction_ring(poly_ring k (:1))) ps y) =
             ring_0 (fraction_ring(poly_ring k (:1))) \/
             &N <= curve_ord (fraction_ring(poly_ring k (:1))) v
                    (ring_sub (fraction_ring(poly_ring k (:1)))
                      (algebra_trace (fraction_ring(poly_ring k (:1)),l) g z)
                      (ring_sum (fraction_ring(poly_ring k (:1))) ps y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`]
    CURVE_BASE_MAP_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `l:B ring`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `v:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `ps:(B->bool)->bool`;
    `y:(B->bool)->((1->num)->A)#((1->num)->A)->bool`; `z:B`; `N:num`]
    CURVE_TRACE_FIBRE_CONGRUENCE) THEN
  ASM_SIMP_TAC[RATFUNC_TOWER_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of differentials                                             *)
(* ------------------------------------------------------------------------- *)

(* Coefficients on dt are l-linear                                           *)
let CURVE_KAHLER_COEFF_LSMUL = prove
 (`!k l (h:A->B) w t f om.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        f IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> curve_kahler_coeff (k,l) h t (SND(kahler_module (k,l) h) f om) =
            ring_mul l f (curve_kahler_coeff (k,l) h t om)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `om:(B->B)->bool`]
    CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
    [SYM th]) THEN
  W(MP_TAC o PART_MATCH (rand o rand) KAHLER_MODULE_MUL_SMUL o
    rand o lhand o snd) THEN
  ASM_SIMP_TAC[CURVE_KAHLER_COEFF_IN_CARRIER; KAHLER_D_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_KAHLER_COEFF_EQ_UNIFORMIZER THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN
  ASM_SIMP_TAC[RING_MUL; CURVE_KAHLER_COEFF_IN_CARRIER]);;

(* A coefficient on dt is 0 exactly for the zero differential                *)
let CURVE_KAHLER_COEFF_EQ_0 = prove
 (`!k l (h:A->B) w t om.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> (curve_kahler_coeff (k,l) h t om = ring_0 l <=>
             om = group_id(FST(kahler_module (k,l) h)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `om:(B->B)->bool`]
    CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `ring_0 l:B`]
    CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
  ASM_SIMP_TAC[RING_0; KAHLER_MODULE_SMUL_0; KAHLER_D_IN_CARRIER] THEN
  DISCH_TAC THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [UNDISCH_TAC
     `SND(kahler_module (k,l) h) (curve_kahler_coeff (k,l) (h:A->B) t om)
       (kahler_d (k,l) h t) = om` THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0; KAHLER_D_IN_CARRIER] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

(* Regularity at w does not depend on the uniformizer                        *)
let CURVE_KAHLER_COEFF_MEM_INDEP = prove
 (`!k l (h:A->B) w t t' om.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        t' IN ring_carrier l /\ curve_ord l w t' = &1 /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> (curve_kahler_coeff (k,l) h t om IN w <=>
             curve_kahler_coeff (k,l) h t' om IN w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `om:(B->B)->bool`] CURVE_KAHLER_COEFF_EQ_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                 `om:(B->B)->bool`] CURVE_KAHLER_COEFF_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `om = group_id(FST(kahler_module (k,l) (h:A->B)))` THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`; `t':B`;
                 `om:(B->B)->bool`] CURVE_ORD_COEFF_UNIFORMIZER_INDEP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `curve_kahler_coeff (k,l) (h:A->B) t om`] CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `curve_kahler_coeff (k,l) (h:A->B) t' om`] CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Places of k(x) and the places of l over them                              *)
(* ------------------------------------------------------------------------- *)

(* The place x - a of k(x) and its uniformizer                               *)
let RATFUNC_TOWER_POINT = prove
 (`!k:A ring a.
        field k /\ a IN ring_carrier k
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y}
              (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))
            IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
            ~(ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y}
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k a)) =
              ring_0(fraction_ring(poly_ring k (:1)))) /\
            ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y}
              (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)) =
            ring_sub (fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))
             ((ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k) a) /\
            curve_place (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k a))) /\
            curve_ord (fraction_ring(poly_ring k (:1)))
             (ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k a)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}
                (ring_sub (poly_ring k (:1)) (poly_var k one)
                          (poly_const k a))) = &1 /\
            curve_place_degree (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k a))) = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k (a:A))`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE; RATFUNC_ORD_PLACE_SELF;
               RATFUNC_PLACE_POINT_DEGREE] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_irreducible (poly_ring k (:1))
                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                    (poly_const k (a:A)))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_irreducible] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUB th) o lhand o snd)) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST]);;

(* The uniformizer x - 0 is x                                                *)
let RATFUNC_TOWER_X0 = prove
 (`!k:A ring.
        field k
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y}
              (ring_sub (poly_ring k (:1)) (poly_var k one)
                        (poly_const k (ring_0 k))) =
            ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `poly_const k (ring_0 k) = ring_0 (poly_ring (k:A ring) (:1))`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_CONST_0; POLY_RING_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUB_RZERO THEN REWRITE_TAC[POLY_VAR_UNIV]);;

(* Elements of positive order stay of positive order upstairs                *)
let CURVE_TOWER_OVER_ORD_POS = prove
 (`!k (l:B ring) (l':C ring) (h:A->B) (h':A->C) j v w y.
        curve_place (k,l) h v /\ curve_place (k,l') h' w /\
        field_extension (l,l') j /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\ &0 < curve_ord l v y
        ==> &0 < curve_ord l' w (j y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(j:B->C) y IN ring_carrier l' /\ ~(j y = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((j:B->C)(ring_inv l y) IN w)` MP_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o rand o snd)) THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_inv l (y:B)`] CURVE_PLACE_MEM_ORD) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `y:B`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l v (y:B)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`] FIELD_HOMOMORPHISM_INV)
    THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `w:C->bool`;
                 `ring_inv l' ((j:B->C) y)`] CURVE_PLACE_MEM_ORD) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `w:C->bool`;
                 `(j:B->C) y`] CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* If x and x - h a have positive order then a = 0                           *)
let CURVE_ORD_POS_CONST = prove
 (`!k l (h:A->B) w x a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN ring_carrier l /\ &0 < curve_ord l w x /\ a IN ring_carrier k /\
        &0 < curve_ord l w (ring_sub l x (h a))
        ==> a = ring_0 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub l x (ring_sub l x ((h:A->B) a)) = ring_0 l \/
    &1 <= curve_ord l w (ring_sub l x (ring_sub l x (h a)))`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_APPROX_NEAR_SUB) THEN
    ASM_SIMP_TAC[RING_SUB; INT_ARITH `&0 < x ==> &1 <= x:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x (ring_sub l x ((h:A->B) a)) = h a`
  SUBST1_TAC THENL
   [MP_TAC(INST [`(h:A->B) a`,`b:B`]
     (RING_RULE `ring_sub l (x:B) (ring_sub l x b) = b`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_MONOMORPHISM_EQ_0) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN INT_ARITH_TAC);;

(* A place where x has positive order lies over x = 0                        *)
let CURVE_TOWER_OVER_P0 = prove
 (`!k l (h:A->B) g w.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        curve_place (k,l) h w /\
        &0 < curve_ord l w
              (g(ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)))
        ==> !y. y IN ring_carrier(fraction_ring(poly_ring k (:1)))
                ==> (g y IN w <=>
                     y IN ratfunc_place k
                           (ring_sub (poly_ring k (:1)) (poly_var k one)
                                     (poly_const k (ring_0 k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> rand(concl th) =
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`]
    CURVE_BASE_MAP_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `w:B->bool`]
    RATFUNC_PLACE_RESTRICT_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `v = {z | z IN ring_carrier(fraction_ring(poly_ring (k:A ring)
    (:1))) /\
                       (g:(((1->num)->A)#((1->num)->A)->bool)->B) z IN w}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one))
    IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one) IN
    (v:(((1->num)->A)#((1->num)->A)->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    RATFUNC_PLACE_POINT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [UNDISCH_TAC
     `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one) IN
      (v:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
    ASM_REWRITE_TAC[ratfunc_place_infty; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RATFUNC_DEGREE_X] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a = ring_0 (k:A ring)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
        (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one))`]
      CURVE_ORD_POS_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_TOWER_POINT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y}
       (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `v = ratfunc_place k
           (ring_sub (poly_ring k (:1)) (poly_var k one)
             (poly_const k (a:A)))` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `curve_ord (fraction_ring(poly_ring k (:1)))
       (ratfunc_place k
         (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)))
       (ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring (k:A ring) (:1)) y}
         (ring_sub (poly_ring k (:1)) (poly_var k one)
           (poly_const k a))) = &1` THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        aconv (rand(concl th)) `ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring (k:A ring) (:1)) y}
          (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`))
            THEN
    SUBGOAL_THEN
     `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
       (ring_sub (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one))
         ((ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k) a)) =
      ring_sub l
       (g(ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one)))
       (h a)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUB th) o lhand o snd)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_THM] THEN
        MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `0 < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "v" THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* Over x = 0 the order of x is the ramification index                       *)
let CURVE_TOWER_ORD_X_OVER_P0 = prove
 (`!k l (h:A->B) g w.
        field_extension (k,l) h /\
        finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        curve_place (k,l) h w /\
        (!y. y IN ring_carrier(fraction_ring(poly_ring k (:1)))
             ==> (g y IN w <=>
                  y IN ratfunc_place k
                        (ring_sub (poly_ring k (:1)) (poly_var k one)
                                  (poly_const k (ring_0 k)))))
        ==> curve_ord l w
             (g(ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))) =
            &(ramification_index
               (subring_generated (fraction_ring(poly_ring k (:1)))
                 (ratfunc_place k
                   (ring_sub (poly_ring k (:1)) (poly_var k one)
                             (poly_const k (ring_0 k)))),
                subring_generated l w) g
               {u | u IN w /\ (u = ring_0 l \/ ~(ring_inv l u IN w))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`]
    CURVE_BASE_MAP_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`] RATFUNC_TOWER_POINT) THEN
  ASM_SIMP_TAC[RING_0; RATFUNC_TOWER_X0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `l:B ring`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ratfunc_place k
      (ring_sub (poly_ring k (:1)) (poly_var k one)
        (poly_const k (ring_0 (k:A ring))))`;
    `w:B->bool`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one)`;
    `ring_1 l:B`] CURVE_ORD_RESTRICT_MUL) THEN
  ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION; RING_1; FIELD_NONTRIVIAL;
               RATFUNC_X] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one))
    IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RATFUNC_X]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_MUL_RID; INT_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Differentials of x - a and 1/x                                            *)
(* ------------------------------------------------------------------------- *)

(* d(x - h a) = dx                                                           *)
let KAHLER_D_SUB_CONST_LOCAL = prove
 (`!k l (h:A->B) x a.
        field_extension (k,l) h /\ x IN ring_carrier l /\ a IN ring_carrier k
        ==> kahler_d (k,l) h (ring_sub l x (h a)) = kahler_d (k,l) h x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DERIVATION_KAHLER_D) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP DERIVATION_SUB th) THEN
    ASSUME_TAC(MATCH_MP DERIVATION_ALGEBRA_MAP th) THEN
    ASSUME_TAC(MATCH_MP DERIVATION_IN_CARRIER th)) THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID]);;

let FIELD_INV_SQ_CANCEL = prove
 (`!(f:A ring) x g.
        field f /\ x IN ring_carrier f /\ g IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> ring_mul f
             (ring_mul f (ring_neg f (ring_pow f x 2)) g)
             (ring_neg f (ring_mul f (ring_inv f x) (ring_inv f x))) = g`,
  REWRITE_TAC[RING_POW_2] THEN FIELD_TAC);;

(* d(1/x) = -(1/x)^2 dx                                                      *)
let KAHLER_D_INV = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> kahler_d (k,l) h (ring_inv l x) =
            SND(kahler_module (k,l) h)
             (ring_neg l (ring_mul l (ring_inv l x) (ring_inv l x)))
             (kahler_d (k,l) h x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DERIVATION_KAHLER_D) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `kahler_module (k,l) (h:A->B)`; `kahler_d (k,l) (h:A->B)`; `x:B`]
    DERIVATION_INV) THEN
  ASM_SIMP_TAC[MODULE_KAHLER_MODULE; FIELD_UNIT] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM KAHLER_MODULE_MUL_SMUL; RING_INV; KAHLER_D_IN_CARRIER;
               GSYM KAHLER_MODULE_NEG_SMUL; RING_MUL]);;

(* The image of x - a in l                                                   *)
let RATFUNC_TOWER_X_SUB = prove
 (`!k l (h:A->B) g a.
        field k /\
        ring_homomorphism (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        a IN ring_carrier k
        ==> g(ring_sub (fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))
               ((ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                a)) =
            ring_sub l
             (g(ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)))
             (h a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUB th) o lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RATFUNC_X];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN
  ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The trace G of g to k(x): regularity and the part at 0                    *)
(* ------------------------------------------------------------------------- *)

(* The trace of g is regular at the places x = a, a nonzero                  *)
let CURVE_TOWER_TRACE_AWAY_POINT = prove
 (`!k l (h:A->B) g om gg S a.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        separable_extension (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        gg IN ring_carrier l /\
        om = SND(kahler_module (k,l) h) gg
              (kahler_d (k,l) h
                (g(ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}
                    (poly_var k one)))) /\
        (!w. w IN S
             ==> curve_place (k,l) h w /\
                 curve_ord l w
                  (g(ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (poly_var k one))) = &1) /\
        (!w. curve_place (k,l) h w /\ ~(w IN S)
             ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w) om IN w) /\
        a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> algebra_trace (fraction_ring(poly_ring k (:1)),l) g gg IN
            ratfunc_place k
             (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> rand(concl th) =
                     `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_TOWER_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ratfunc_place k
      (ring_sub (poly_ring k (:1)) (poly_var k one)
        (poly_const k (a:A)))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y}
      (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`;
    `gg:B`] CURVE_TOWER_TRACE_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `a:A`] RATFUNC_TOWER_X_SUB)
        THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one))
    IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RATFUNC_X]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
      (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one))`;
    `a:A`] KAHLER_D_SUB_CONST_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `om = SND(kahler_module (k,l) h) gg
          (kahler_d (k,l) (h:A->B)
            ((g:(((1->num)->A)#((1->num)->A)->bool)->B)
              (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring (k:A ring) (:1)) y}
                (poly_var k one))))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `l:B ring`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `h:A->B`; `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ratfunc_place k
      (ring_sub (poly_ring k (:1)) (poly_var k one)
        (poly_const k (a:A)))`; `w:B->bool`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y}
      (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`]
    CURVE_TOWER_OVER_ORD_POS) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `a:A`] RATFUNC_TOWER_X_SUB)
        THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(a = ring_0 (k:A ring))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
      (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one))`]
    CURVE_ORD_POS_CONST) THEN
  ASM_SIMP_TAC[INT_LT_01]);;

let FIELD_SHIFT_MUL_INV = prove
 (`!(f:A ring) p t1 t2 y.
        field f /\ p IN ring_carrier f /\ t1 IN ring_carrier f /\
        t2 IN ring_carrier f /\ y IN ring_carrier f /\ ~(p = ring_0 f)
        ==> ring_sub f (ring_add f t1 t2) (ring_mul f (ring_inv f p) y) =
            ring_add f
             (ring_mul f (ring_inv f p) (ring_sub f (ring_mul f p t1) y)) t2`,
  FIELD_TAC);;

(* The trace of g has degree at most -2                                      *)
let CURVE_TOWER_TRACE_AWAY_INFTY = prove
 (`!k l (h:A->B) g om gg S.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        separable_extension (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        gg IN ring_carrier l /\
        om = SND(kahler_module (k,l) h) gg
              (kahler_d (k,l) h
                (g(ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}
                    (poly_var k one)))) /\
        (!w. w IN S
             ==> curve_place (k,l) h w /\
                 curve_ord l w
                  (g(ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (poly_var k one))) = &1) /\
        (!w. curve_place (k,l) h w /\ ~(w IN S)
             ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w) om IN w)
        ==> algebra_trace (fraction_ring(poly_ring k (:1)),l) g gg =
            ring_0(fraction_ring(poly_ring k (:1))) \/
            ratfunc_degree k
             (algebra_trace (fraction_ring(poly_ring k (:1)),l) g gg) <=
            --(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `om:(B->B)->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> rand(concl th) =
                     `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `X = ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one)`
           THEN
  ABBREV_TAC `x = (g:(((1->num)->A)#((1->num)->A)->bool)->B) X` THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ ~(x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
      (ring_inv (fraction_ring(poly_ring (k:A ring) (:1))) X) =
    ring_inv l x`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN MATCH_MP_TAC(MP
     (ISPECL [`fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
              `g:(((1->num)->A)#((1->num)->A)->bool)->B`]
       FIELD_HOMOMORPHISM_INV) (CONJ (ASSUME
         `field(fraction_ring(poly_ring (k:A ring) (:1)))`)
       (ASSUME `ring_homomorphism
                 (fraction_ring(poly_ring (k:A ring) (:1)),l)
                 (g:(((1->num)->A)#((1->num)->A)->bool)->B)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg (fraction_ring(poly_ring (k:A ring) (:1)))
     (ring_pow (fraction_ring(poly_ring k (:1))) X 2) IN
    ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
    ~(ring_neg (fraction_ring(poly_ring (k:A ring) (:1)))
       (ring_pow (fraction_ring(poly_ring k (:1))) X 2) =
      ring_0(fraction_ring(poly_ring k (:1)))) /\
    ratfunc_degree k
     (ring_neg (fraction_ring(poly_ring (k:A ring) (:1)))
       (ring_pow (fraction_ring(poly_ring k (:1))) X 2)) = &2 /\
    (g:(((1->num)->A)#((1->num)->A)->bool)->B)
     (ring_neg (fraction_ring(poly_ring (k:A ring) (:1)))
       (ring_pow (fraction_ring(poly_ring k (:1))) X 2)) =
    ring_neg l (ring_pow l x 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_POW; RING_NEG_EQ_0; FIELD_POW_EQ_0;
                 RATFUNC_DEGREE_NEG] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_2] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RATFUNC_DEGREE_MUL o lhand o snd)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "X" THEN ASM_SIMP_TAC[RATFUNC_DEGREE_X] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]);
    ALL_TAC] THEN
  ABBREV_TAC
   `mX2 = ring_neg (fraction_ring(poly_ring (k:A ring) (:1)))
           (ring_pow (fraction_ring(poly_ring k (:1))) X 2)` THEN
  SUBGOAL_THEN
   `SND(kahler_module (k,l) (h:A->B))
     (ring_mul l ((g:(((1->num)->A)#((1->num)->A)->bool)->B) mX2) gg)
     (kahler_d (k,l) h
       (g(ring_inv (fraction_ring(poly_ring (k:A ring) (:1))) X))) =
    SND(kahler_module (k,l) h) gg (kahler_d (k,l) h x)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      KAHLER_D_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `ring_mul l (ring_neg l (ring_pow l x 2)) (gg:B)`;
      `ring_neg l (ring_mul l (ring_inv l x) (ring_inv l (x:B)))`;
      `kahler_d (k,l) (h:A->B) x`] KAHLER_MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER; RING_MUL; RING_NEG; RING_POW;
                 RING_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC FIELD_INV_SQ_CANCEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ratfunc_place_infty (k:A ring)`;
    `ring_inv (fraction_ring(poly_ring (k:A ring) (:1))) X`;
    `ring_mul l ((g:(((1->num)->A)#((1->num)->A)->bool)->B) mX2) gg`]
    CURVE_TOWER_TRACE_REGULAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY; RATFUNC_ORD_INFTY;
                 INT_NEG_NEG] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RING_NEG; RING_POW]; ALL_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `l:B ring`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
      `h:A->B`; `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `ratfunc_place_infty (k:A ring)`; `w:B->bool`;
      `ring_inv (fraction_ring(poly_ring (k:A ring) (:1))) X`]
      CURVE_TOWER_OVER_ORD_POS) THEN
    ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY; RATFUNC_ORD_INFTY;
                 INT_NEG_NEG; INT_LT_01] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `mX2:((1->num)->A)#((1->num)->A)->bool`; `gg:B`] ALGEBRA_TRACE_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ratfunc_place_infty; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `algebra_trace (fraction_ring(poly_ring k (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) gg =
    ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RATFUNC_DEGREE_MUL o
    lhand o rand o lhand o snd) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* The trace of g at x = 0: the principal parts at the poles                 *)
let CURVE_TOWER_TRACE_AT_POINT = prove
 (`!k l (h:A->B) g om gg S M y.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        separable_extension (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        gg IN ring_carrier l /\
        om = SND(kahler_module (k,l) h) gg
              (kahler_d (k,l) h
                (g(ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}
                    (poly_var k one)))) /\
        FINITE S /\
        (!w. w IN S
             ==> curve_place (k,l) h w /\
                 curve_ord l w
                  (g(ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (poly_var k one))) = &1) /\
        (!w. curve_place (k,l) h w /\ ~(w IN S)
             ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w) om IN w) /\
        1 <= M /\
        (!w. w IN S
             ==> y w IN ratfunc_place k
                         (ring_sub (poly_ring k (:1)) (poly_var k one)
                                   (poly_const k (ring_0 k))) /\
                 (ring_sub l
                   (ring_mul l
                     (ring_pow l
                       (g(ring_fractionate (poly_ring k (:1))
                           {y | ring_regular (poly_ring k (:1)) y}
                           (poly_var k one))) M) gg)
                   (g(y w)) = ring_0 l \/
                  &M <= curve_ord l w
                         (ring_sub l
                           (ring_mul l
                             (ring_pow l
                               (g(ring_fractionate (poly_ring k (:1))
                                   {y | ring_regular (poly_ring k (:1)) y}
                                   (poly_var k one))) M) gg)
                           (g(y w)))))
        ==> ring_sub (fraction_ring(poly_ring k (:1)))
             (algebra_trace (fraction_ring(poly_ring k (:1)),l) g gg)
             (ring_mul (fraction_ring(poly_ring k (:1)))
               (ring_inv (fraction_ring(poly_ring k (:1)))
                 (ring_pow (fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y}
                     (poly_var k one)) M))
               (ring_sum (fraction_ring(poly_ring k (:1))) S y)) IN
            ratfunc_place k
             (ring_sub (poly_ring k (:1)) (poly_var k one)
                       (poly_const k (ring_0 k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `om:(B->B)->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x0:B`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
    check (fun th -> rand(concl th) =
                     `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> rand(concl th) =
                     `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (ratfunc_place k
       (ring_sub (poly_ring k (:1)) (poly_var k one)
         (poly_const k (ring_0 (k:A ring))))) /\
    curve_ord (fraction_ring(poly_ring k (:1)))
     (ratfunc_place k
       (ring_sub (poly_ring k (:1)) (poly_var k one)
         (poly_const k (ring_0 k))))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) = &1 /\
    curve_place_degree (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (ratfunc_place k
       (ring_sub (poly_ring k (:1)) (poly_var k one)
         (poly_const k (ring_0 k)))) = 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`] RATFUNC_TOWER_POINT) THEN
    ASM_SIMP_TAC[RING_0; RATFUNC_TOWER_X0];
    ALL_TAC] THEN
  ABBREV_TAC
   `X = ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one)`
           THEN
  ABBREV_TAC `x = (g:(((1->num)->A)#((1->num)->A)->bool)->B) X` THEN
  ABBREV_TAC `v0 = ratfunc_place k
                    (ring_sub (poly_ring k (:1)) (poly_var k one)
                              (poly_const k (ring_0 (k:A ring))))` THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ ~(x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!w. w IN S
        ==> !y. y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))
                ==> ((g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN w <=>
                     y IN v0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `w:B->bool`]
      CURVE_TOWER_OVER_P0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `curve_ord:B
        ring->(B->bool)->B->int`)) (concl th))) THEN
    ASM_SIMP_TAC[INT_LT_01];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\
        (!y. y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))
             ==> ((g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN w <=>
                  y IN v0))
        ==> &0 < curve_ord l w x /\
            curve_ord l w x =
            &(ramification_index
               (subring_generated (fraction_ring(poly_ring k (:1))) v0,
                subring_generated l w) g
               {u | u IN w /\ (u = ring_0 l \/ ~(ring_inv l u IN w))})`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "x" THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring)
        (:1))`;
        `l:B ring`;
        `ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
        `h:A->B`; `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
        `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`]
        CURVE_TOWER_OVER_ORD_POS) THEN
      ASM_REWRITE_TAC[INT_LT_01];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
        `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `w:B->bool`]
        CURVE_TOWER_ORD_X_OVER_P0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `F0 = {w | curve_place (k,l) (h:A->B) w /\
              (!y. y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))
                   ==> ((g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN w <=>
                        y IN v0))}` THEN
  SUBGOAL_THEN `FINITE (F0:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w /\
                     ~(ring_inv l x IN w)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_POLES_FINITE_PRINCIPAL THEN
      ASM_SIMP_TAC[RING_INV; CURVE_OVER_IMP];
      ALL_TAC] THEN
    EXPAND_TAC "F0" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_inv l (x:B)`] CURVE_PLACE_ORD_NONNEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `x:B`] CURVE_ORD_INV) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ramification_index:
        ((((1->num)->A)#((1->num)->A)->bool)ring#(B)ring)->
        ((((1->num)->A)#((1->num)->A)->bool)->B)->(B->bool)->num`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `F0:(B->bool)->bool`;
    `\w:B->bool. if w IN S then gg else ring_0 l:B`;
    `\w:B->bool. &0:int`] CURVE_PLACES_APPROX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "F0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[INT_NEG_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg1:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN F0
        ==> (if w IN S then ring_sub l gg1 gg IN w else (gg1:B) IN w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B->bool) IN F0` THEN EXPAND_TAC "F0" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!w f. curve_place (k,l) (h:A->B) w /\ f IN ring_carrier l
          ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w)
               (SND(kahler_module (k,l) h) f (kahler_d (k,l) h x)) =
              ring_mul l f
               (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                 (kahler_d (k,l) h x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_KAHLER_COEFF_LSMUL THEN EXISTS_TAC `w:B->bool` THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\ x IN w
        ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w)
             (kahler_d (k,l) h x) IN w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
    MATCH_MP_TAC CURVE_KAHLER_COEFF_D_INTEGRAL THEN
    EXISTS_TAC `x0:B` THEN
    ASM_SIMP_TAC[CURVE_PLACE_ORD_NONNEG] THEN
    ASM_MESON_TAC[CURVE_PLACE_ORD_NONNEG];
    ALL_TAC] THEN
SUBGOAL_THEN
   `algebra_trace (fraction_ring(poly_ring k (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) (ring_sub l gg gg1) IN v0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `X:((1->num)->A)#((1->num)->A)->bool`; `ring_sub l gg (gg1:B)`]
      CURVE_TOWER_TRACE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `(w:B->bool) IN F0` ASSUME_TAC THENL
     [EXPAND_TAC "F0" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN w` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ramification_index:
          ((((1->num)->A)#((1->num)->A)->bool)ring#(B)ring)->
          ((((1->num)->A)#((1->num)->A)->bool)->B)->(B->bool)->num`))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `F0:(B->bool)->bool`))
        (concl th) && can (find_term ((=) `S:(B->bool)->bool`)) (concl th) &&
      not (can (find_term ((=) `ring_0 (l:B ring)`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `ring_sub l gg (gg1:B) = ring_neg l (ring_sub l gg1 gg)`
      SUBST1_TAC THENL
       [MP_TAC(RING_RULE
         `ring_sub l (gg:B) gg1 = ring_neg l (ring_sub l gg1 gg)`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[IN_SUBRING_NEG];
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `S:(B->bool)->bool`)) (concl th) &&
        can (find_term ((=) `curve_uniformizer:B ring->(B->bool)->B`))
          (concl th))) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_SUB_RDISTRIB; CURVE_KAHLER_COEFF_IN_CARRIER] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
SUBGOAL_THEN
   `ring_pow (fraction_ring(poly_ring k (:1))) X M IN
    ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
    ~(ring_pow (fraction_ring(poly_ring k (:1))) X M =
      ring_0(fraction_ring(poly_ring (k:A ring) (:1)))) /\
    curve_ord (fraction_ring(poly_ring k (:1))) v0
     (ring_pow (fraction_ring(poly_ring k (:1))) X M) = &M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
      `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `X:((1->num)->A)#((1->num)->A)->bool`; `M:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
      (ring_pow (fraction_ring(poly_ring (k:A ring) (:1))) X M) =
    ring_pow l x M`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`]
    CURVE_BASE_MAP_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
SUBGOAL_THEN
   `algebra_trace (fraction_ring(poly_ring k (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)
     (ring_mul l (g(ring_pow (fraction_ring(poly_ring (k:A ring) (:1))) X M))
        gg1) IN v0 /\
    (ring_sub (fraction_ring(poly_ring k (:1)))
      (algebra_trace (fraction_ring(poly_ring k (:1)),l) g
        (ring_mul l (g(ring_pow (fraction_ring(poly_ring k (:1))) X M)) gg1))
      (ring_sum (fraction_ring(poly_ring k (:1))) (S:(B->bool)->bool)
        (y:(B->bool)->((1->num)->A)#((1->num)->A)->bool)) =
     ring_0 (fraction_ring(poly_ring k (:1))) \/
     &M <= curve_ord (fraction_ring(poly_ring k (:1))) v0
            (ring_sub (fraction_ring(poly_ring k (:1)))
              (algebra_trace (fraction_ring(poly_ring k (:1)),l) g
                (ring_mul l (g(ring_pow (fraction_ring(poly_ring k (:1))) X M))
                   gg1))
              (ring_sum (fraction_ring(poly_ring k (:1))) S y)))`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `S:(B->bool)->bool`;
      `y:(B->bool)->((1->num)->A)#((1->num)->A)->bool`]
      CURVE_TOWER_TRACE_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `curve_ord:B ring->(B->bool)->B->int`))
          (concl th) &&
        can (find_term ((=) `S:(B->bool)->bool`)) (concl th) &&
        not (can (find_term
          ((=) `y:(B->bool)->((1->num)->A)#((1->num)->A)->bool`))
          (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
      ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
        ASM_SMT_TAC[CURVE_OVER_IMP];
        FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ramification_index:
            ((((1->num)->A)#((1->num)->A)->bool)ring#(B)ring)->
            ((((1->num)->A)#((1->num)->A)->bool)->B)->(B->bool)->num`))
            (concl th))) THEN
        ASM_SIMP_TAC[INT_OF_NUM_EQ] THEN MESON_TAC[];
        SUBGOAL_THEN `curve_place (k,l) (h:A->B) w /\ curve_ord l w x = &1`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `ring_sub l gg1 gg IN (w:B->bool)` ASSUME_TAC THENL
           [FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
              is_forall(concl th) && can (find_term ((=) `F0:(B->bool)->bool`))
                (concl th) && can (find_term ((=) `S:(B->bool)->bool`)) (concl
                  th) &&
              not (can (find_term ((=) `ring_0 (l:B ring)`)) (concl th)))) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
            EXPAND_TAC "F0" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
            ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
            is_forall(concl th) &&
            can (find_term
              ((=) `y:(B->bool)->((1->num)->A)#((1->num)->A)->bool`)) (concl
                th) &&
            can (find_term ((=) `curve_ord:B ring->(B->bool)->B->int`))
              (concl th))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
            ASSUME_TAC) THEN
          SUBGOAL_THEN
           `(y:(B->bool)->((1->num)->A)#((1->num)->A)->bool) w IN
            ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))`
          ASSUME_TAC THENL
           [FIRST_ASSUM(MP_TAC o SPEC
             `(y:(B->bool)->((1->num)->A)#((1->num)->A)->bool) w` o
             REWRITE_RULE[SUBSET] o check (fun th ->
               try fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET" &&
                   lhand(concl th) =
                     `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`
               with Failure _ -> false)) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `(g:(((1->num)->A)#((1->num)->A)->bool)->B) (y(w:B->bool)) IN
            ring_carrier l`
          ASSUME_TAC THENL
           [MP_TAC(ISPECL [`fraction_ring(poly_ring (k:A ring) (:1))`; `l:B
             ring`;
              `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
              `(y:(B->bool)->((1->num)->A)#((1->num)->A)->bool) w`]
              RING_HOMOMORPHISM_IN_CARRIER) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_sub l (ring_mul l (ring_pow l x M) gg1)
              ((g:(((1->num)->A)#((1->num)->A)->bool)->B) (y(w:B->bool))) =
            ring_add l (ring_mul l (ring_pow l x M) (ring_sub l gg1 gg))
              (ring_sub l (ring_mul l (ring_pow l x M) gg) (g(y w)))`
          SUBST1_TAC THENL
           [MP_TAC(INST [`ring_pow l x M:B`,`a:B`;
                         `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
                           (y(w:B->bool))`,
                         `b:B`]
             (RING_RULE `ring_sub l (ring_mul l (a:B) gg1) b =
                         ring_add l (ring_mul l a (ring_sub l gg1 gg))
                           (ring_sub l (ring_mul l a gg) b)`)) THEN
            ASM_SIMP_TAC[RING_POW];
            ALL_TAC] THEN
          MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
            CURVE_APPROX_NEAR_ADD) THEN
          ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
              `&M:int`; `&0:int`; `ring_pow l x M:B`;
              `ring_sub l gg1 gg:B`] CURVE_APPROX_NEAR_MUL) THEN
          REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_SIMP_TAC[RING_SUB; RING_POW] THEN CONJ_TAC THEN DISJ2_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                           `x:B`; `M:num`] CURVE_ORD_POW) THEN
            ASM_SIMP_TAC[INT_MUL_RID; INT_LE_REFL];
            MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
              CURVE_PLACE_ORD_NONNEG) THEN
            ASM_REWRITE_TAC[]]];
      CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
        X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
        ASM_CASES_TAC `gg1:B = ring_0 l` THENL
         [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]; DISJ2_TAC]
           THEN
        SUBGOAL_THEN `(gg1:B) IN w` ASSUME_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
            is_forall(concl th) && can (find_term ((=) `F0:(B->bool)->bool`))
              (concl th) && can (find_term ((=) `S:(B->bool)->bool`)) (concl
                th) &&
            not (can (find_term ((=) `ring_0 (l:B ring)`)) (concl th)))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
          EXPAND_TAC "F0" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
          `l:B ring`;
          `ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
          `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
          `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
          `w:B->bool`;
          `ring_pow (fraction_ring(poly_ring (k:A ring) (:1))) X M`;
          `gg1:B`] CURVE_ORD_RESTRICT_MUL) THEN
        ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
        MATCH_MP_TAC(INT_ARITH `!a b c:int. &0 <= c ==> a * b <= a * b + c`)
          THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          CURVE_PLACE_ORD_NONNEG) THEN
        ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `ring_pow (fraction_ring(poly_ring (k:A ring) (:1))) X M`; `gg1:B`]
    ALGEBRA_TRACE_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `algebra_trace (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) gg =
    ring_add (fraction_ring(poly_ring k (:1)))
     (algebra_trace (fraction_ring(poly_ring k (:1)),l) g gg1)
     (algebra_trace (fraction_ring(poly_ring k (:1)),l) g
       (ring_sub l gg gg1))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `gg1:B`; `ring_sub l gg (gg1:B)`] ALGEBRA_TRACE_ADD) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN
    MP_TAC(RING_RULE `ring_add l gg1 (ring_sub l gg gg1) = (gg:B)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FIELD_SHIFT_MUL_INV o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_ADD THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    rand(concl th) = `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `--(&M):int`; `&M:int`;
    `ring_inv (fraction_ring(poly_ring (k:A ring) (:1)))
       (ring_pow (fraction_ring(poly_ring k (:1))) X M)`;
    `ring_sub (fraction_ring(poly_ring (k:A ring) (:1)))
      (ring_mul (fraction_ring(poly_ring k (:1)))
        (ring_pow (fraction_ring(poly_ring k (:1))) X M)
        (algebra_trace (fraction_ring(poly_ring k (:1)),l)
          (g:(((1->num)->A)#((1->num)->A)->bool)->B) gg1))
      (ring_sum (fraction_ring(poly_ring k (:1))) (S:(B->bool)->bool)
        (y:(B->bool)->((1->num)->A)#((1->num)->A)->bool))`]
    CURVE_APPROX_NEAR_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_MUL; RING_POW; RING_SUM;
                 ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
      `v0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `ring_pow (fraction_ring(poly_ring (k:A ring) (:1))) X M`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ADD_LINV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB; RING_POW; RING_SUM;
               ALGEBRA_TRACE_NORM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The residue at a pole for the adapted element                             *)
(* ------------------------------------------------------------------------- *)

let FIELD_INV_MUL_LCANCEL = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f)
        ==> ring_mul f (ring_inv f a) (ring_mul f a b) = b`,
  FIELD_TAC);;

(* The term of a pole: the x^-1 coefficient of the expansion                 *)
let CURVE_RESIDUE_POLE_TERM = prove
 (`!k l (h:A->B) w u0 res0 om x M c.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_place (k,l) h w /\
        u0 IN ring_carrier l /\ curve_ord l w u0 = &1 /\
        curve_canonical_residue_data (k,l) h w u0 res0 /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\ 1 <= M /\
        (curve_kahler_coeff (k,l) h u0 om = ring_0 l \/
         --(&M) <= curve_ord l w (curve_kahler_coeff (k,l) h u0 om)) /\
        x IN ring_carrier l /\ curve_ord l w x = &1 /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (ring_sub l x u0 = ring_0 l \/
         &(M + 2) <= curve_ord l w (ring_sub l x u0)) /\
        (!i. c i IN ring_carrier k) /\
        (ring_sub l
          (ring_mul l (ring_pow l x M) (curve_kahler_coeff (k,l) h x om))
          (ring_sum l {i | i < M}
            (\i. ring_mul l (h(c i)) (ring_pow l x i))) = ring_0 l \/
         &M <= curve_ord l w
                (ring_sub l
                  (ring_mul l (ring_pow l x M)
                    (curve_kahler_coeff (k,l) h x om))
                  (ring_sum l {i | i < M}
                    (\i. ring_mul l (h(c i)) (ring_pow l x i)))))
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
              h)
             (res0 (curve_kahler_coeff (k,l) h u0 om)) =
            c(M - 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) w = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SMT_TAC[CURVE_OVER_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (x:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_CANONICAL_RESIDUE_DATA_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `rx:B->B->bool`) THEN
  SUBGOAL_THEN
   `curve_kahler_coeff (k,l) (h:A->B) x om = ring_0 l \/
    --(&M) <= curve_ord l w (curve_kahler_coeff (k,l) h x om)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
      is_disj(concl th) &&
      can (find_term ((=) `u0:B`)) (concl th) &&
      not (can (find_term ((=) `ring_sub:B ring->B->B->B`)) (concl th)))) THENL
     [DISJ1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u0:B`;
                     `om:(B->B)->bool`] CURVE_KAHLER_COEFF_EQ_0) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                     `om:(B->B)->bool`] CURVE_KAHLER_COEFF_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u0:B`;
                     `x:B`; `om:(B->B)->bool`]
        CURVE_ORD_COEFF_UNIFORMIZER_INDEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
    `x:B`; `u0:B`; `rx:B->B->bool`; `res0:B->B->bool`; `M:num`;
    `om:(B->B)->bool`] CURVE_CANONICAL_RESIDUE_CLOSE_UNIFORMIZERS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_APPROX_NEAR_SUB_SYM) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_ADD];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
    `rx:B->B->bool`; `c:num->A`; `M:num`;
    `ring_mul l (ring_pow l x M) (curve_kahler_coeff (k,l) (h:A->B) x om)`]
    CURVE_RESIDUE_EXPANSION) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; CURVE_KAHLER_COEFF_IN_CARRIER;
               FIELD_INV_MUL_LCANCEL; FIELD_POW_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CURVE_RESIDUE_TRACE_CLASS_CONST THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem on k(x) applied to G                                  *)
(* ------------------------------------------------------------------------- *)

(* Residues of regular elements have trace 0                                 *)
let CURVE_RESIDUE_TRACE_REGULAR = prove
 (`!k l (h:A->B) w t res z.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_local_residue_data (k,l) h w t res /\ z IN w
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
              h)
             (res z) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CURVE_LOCAL_RESIDUE_DATA_IFF])
      THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC ALGEBRA_TRACE_0 THEN
  MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
  MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ASM_REWRITE_TAC[]);;

(* A sum with a single possibly nonzero term                                 *)
let RING_SUM_SING_SUPPORT = prove
 (`!r s (f:K->A) a.
        a IN s /\ f a IN ring_carrier r /\
        (!b. b IN s /\ ~(b = a) ==> f b = ring_0 r)
        ==> ring_sum r s f = f a`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum r {a:K} (f:K->A)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[RING_SUM_SING]]);;

(* R4 at a G regular at every x = a, a nonzero                               *)
let RATFUNC_RESIDUE_AT_ZERO = prove
 (`!k (R:A->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)->bool) G.
        algebraically_closed_field k /\
        (!a. a IN ring_carrier k
             ==> curve_canonical_residue_data
                  (k,fraction_ring(poly_ring k (:1)))
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o
                   poly_const k)
                  (ratfunc_place k
                    (ring_sub (poly_ring k (:1)) (poly_var k one)
                              (poly_const k a)))
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y}
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k a)))
                  (R a)) /\
        G IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        (G = ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k G <= --(&2)) /\
        (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
             ==> G IN ratfunc_place k
                       (ring_sub (poly_ring k (:1)) (poly_var k one)
                                 (poly_const k a)))
        ==> algebra_trace
             (k,quotient_ring
                 (subring_generated (fraction_ring(poly_ring k (:1)))
                   (ratfunc_place k
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k (ring_0 k)))))
                 {y | y IN ratfunc_place k
                            (ring_sub (poly_ring k (:1)) (poly_var k one)
                                      (poly_const k (ring_0 k))) /\
                      (y = ring_0(fraction_ring(poly_ring k (:1))) \/
                       ~(ring_inv(fraction_ring(poly_ring k (:1))) y IN
                         ratfunc_place k
                          (ring_sub (poly_ring k (:1)) (poly_var k one)
                                    (poly_const k (ring_0 k)))))})
             (ring_coset
                 (subring_generated (fraction_ring(poly_ring k (:1)))
                   (ratfunc_place k
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k (ring_0 k)))))
                 {y | y IN ratfunc_place k
                            (ring_sub (poly_ring k (:1)) (poly_var k one)
                                      (poly_const k (ring_0 k))) /\
                      (y = ring_0(fraction_ring(poly_ring k (:1))) \/
                       ~(ring_inv(fraction_ring(poly_ring k (:1))) y IN
                         ratfunc_place k
                          (ring_sub (poly_ring k (:1)) (poly_var k one)
                                    (poly_const k (ring_0 k)))))} o
              ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o
              poly_const k)
             (R (ring_0 k) G) =
            ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `R:A->(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)->bool`;
    `G:((1->num)->A)#((1->num)->A)->bool`] RATFUNC_RESIDUES_SUM_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let f = rand(lhand(concl th)) in
    MP_TAC(ISPECL [`k:A ring`; `ring_carrier k:A->bool`; f; `ring_0 k:A`]
      RING_SUM_SING_SUPPORT) THEN
    REWRITE_TAC[th]) THEN
  BETA_TAC THEN
  REWRITE_TAC[RING_0; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_RESIDUE_TRACE_REGULAR THEN
    EXISTS_TAC
     `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y}
        (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k b))` THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] RATFUNC_TOWER_POINT) THEN
    ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) =
        "curve_canonical_residue_data" with Failure _ -> false)) (concl th)))
          THEN
    ASM_SIMP_TAC[curve_canonical_residue_data];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* The trace of the residue of a sum of principal parts                      *)
let CURVE_RESIDUE_EXPANSION_SUM = prove
 (`!k l (h:A->B) w t res (s:K->bool) c M.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        curve_canonical_residue_data (k,l) h w t res /\
        FINITE s /\ 1 <= M /\
        (!j i. j IN s ==> c j i IN ring_carrier k)
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
              h)
             (res(ring_mul l (ring_inv l (ring_pow l t M))
                   (ring_sum l s
                     (\j. ring_sum l {i | i < M}
                           (\i. ring_mul l (h(c j i)) (ring_pow l t i)))))) =
            ring_sum k s (\j. c j (M - 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_canonical_residue_data]) THEN
  SUBGOAL_THEN
   `!j. j IN s
        ==> ring_sum l {i | i < M}
             (\i. ring_mul l ((h:A->B)(c (j:K) i)) (ring_pow l t i)) IN
            ring_carrier l`
  ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (ring_pow l (t:B) M) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
    `res:B->B->bool`; `s:K->bool`;
    `\j. ring_mul l (ring_inv l (ring_pow l t M))
          (ring_sum l {i | i < M}
            (\i. ring_mul l ((h:A->B)(c (j:K) i)) (ring_pow l (t:B) i)))`]
    CURVE_LOCAL_RESIDUE_RING_SUM) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum (quotient_ring (subring_generated l w)
               {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}) s
     (\j. (res:B->B->bool)
           (ring_mul l (ring_inv l (ring_pow l t M))
             (ring_sum l {i | i < M}
               (\i. ring_mul l ((h:A->B)(c (j:K) i)) (ring_pow l t i))))) =
    ring_coset (subring_generated l w)
     {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
     (h(ring_sum k s (\j. c j (M - 1))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `{y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}:B->bool`]
      CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`\j:K. (c:K->num->A) j (M - 1)`; `s:K->bool`] o
      MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC CURVE_RESIDUE_EXPANSION THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_RESIDUE_TRACE_CLASS_CONST THEN ASM_SIMP_TAC[RING_SUM]);;

(* Ring homomorphisms map polynomial sums termwise                           *)
let RING_HOMOMORPHISM_POLY_SUM = prove
 (`!r r' (f:A->B) a t M.
        ring_homomorphism(r,r') f /\ (!i. a i IN ring_carrier r) /\
        t IN ring_carrier r
        ==> f(ring_sum r {i | i < M}
                (\i. ring_mul r (a i) (ring_pow r t i))) =
            ring_sum r' {i | i < M}
             (\i. ring_mul r' (f(a i)) (ring_pow r' (f t) i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\i. ring_mul r ((a:num->A) i) (ring_pow r (t:A) i)`; `{i:num | i < M}`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]));;

(* The image in l of a polynomial in x over k                                *)
let RATFUNC_TOWER_POLY_SUM = prove
 (`!k l (h:A->B) g c M.
        field k /\
        ring_homomorphism (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        (!i. c i IN ring_carrier k)
        ==> g(ring_sum (fraction_ring(poly_ring k (:1))) {i | i < M}
               (\i. ring_mul (fraction_ring(poly_ring k (:1)))
                     ((ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) (c i))
                     (ring_pow (fraction_ring(poly_ring k (:1)))
                       (ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y}
                         (poly_var k one)) i))) =
            ring_sum l {i | i < M}
             (\i. ring_mul l (h(c i))
                   (ring_pow l
                     (g(ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y}
                         (poly_var k one))) i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MP_TAC(ISPEC `k:A ring` RATFUNC_X) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`] RING_HOMOMORPHISM_POLY_SUM)
        THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd))
    THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(c:num->A) i` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `h:A->B`)) (concl th))) THEN
  ASM_REWRITE_TAC[o_THM]);;

(* Polynomial sums in an element of w lie in w                               *)
let CURVE_PLACE_POLY_SUM_IN = prove
 (`!k l (h:A->B) w t c M.
        curve_place (k,l) h w /\ t IN w /\ (!i. c i IN ring_carrier k)
        ==> ring_sum l {i | i < M}
             (\i. ring_mul l (h(c i)) (ring_pow l t i)) IN w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW]);;

(* Residues agree on elements congruent modulo w                             *)
let CURVE_RESIDUE_CONGRUENT = prove
 (`!k l (h:A->B) w t res x y.
        curve_place (k,l) h w /\ curve_local_residue_data (k,l) h w t res /\
        x IN ring_carrier l /\ y IN ring_carrier l /\ ring_sub l x y IN w
        ==> res x = res y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CURVE_LOCAL_RESIDUE_DATA_IFF] THEN STRIP_TAC
      THEN
  SUBGOAL_THEN `x:B = ring_add l y (ring_sub l x y)` SUBST1_TAC THENL
   [MP_TAC(RING_RULE `ring_add l y (ring_sub l x y) = (x:B)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD_RZERO]);;

(* The sum over the poles of the x^-1 coefficients is 0                      *)
let CURVE_RESIDUE_RATFUNC_SIDE = prove
 (`!k l (h:A->B) om S M x c.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\ FINITE S /\
        (!w. w IN S ==> curve_place (k,l) h w /\ curve_ord l w x = &1) /\
        (!w. curve_place (k,l) h w /\ ~(w IN S)
             ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w) om IN w) /\
        1 <= M /\
        x IN ring_carrier l /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (!w i. w IN S ==> c w i IN ring_carrier k) /\
        (!w. w IN S
             ==> ring_sub l
                  (ring_mul l (ring_pow l x M)
                    (curve_kahler_coeff (k,l) h x om))
                  (ring_sum l {i | i < M}
                    (\i. ring_mul l (h(c w i)) (ring_pow l x i))) =
                 ring_0 l \/
                 &M <= curve_ord l w
                        (ring_sub l
                          (ring_mul l (ring_pow l x M)
                            (curve_kahler_coeff (k,l) h x om))
                          (ring_sum l {i | i < M}
                            (\i. ring_mul l (h(c w i)) (ring_pow l x i)))))
        ==> ring_sum k S (\w. c w (M - 1)) = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `gg = curve_kahler_coeff (k,l) (h:A->B) x om` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
    check (fun th -> rand(concl th) =
                     `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> rand(concl th) =
                     `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) =
                     `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (ratfunc_place k
       (ring_sub (poly_ring k (:1)) (poly_var k one)
         (poly_const k (ring_0 (k:A ring))))) /\
    curve_ord (fraction_ring(poly_ring k (:1)))
     (ratfunc_place k
       (ring_sub (poly_ring k (:1)) (poly_var k one)
         (poly_const k (ring_0 k))))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) = &1 /\
    curve_place_degree (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (ratfunc_place k
       (ring_sub (poly_ring k (:1)) (poly_var k one)
         (poly_const k (ring_0 k)))) = 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`] RATFUNC_TOWER_POINT) THEN
    ASM_SIMP_TAC[RING_0; RATFUNC_TOWER_X0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `om:(B->B)->bool`; `gg:B`;
    `S:(B->bool)->bool`; `M:num`;
    `\w:B->bool. ring_sum (fraction_ring(poly_ring (k:A ring) (:1))) {i | i <
      M}
       (\i. ring_mul (fraction_ring(poly_ring k (:1)))
             ((ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
              ((c:(B->bool)->num->A) w i))
             (ring_pow (fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))
               i))`]
    CURVE_TOWER_TRACE_AT_POINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `(c:(B->bool)->num->A) w`; `M:num`] RATFUNC_TOWER_POLY_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_POLY_SUM_IN THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring)
      (:1))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_POS];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> algebra_trace (fraction_ring(poly_ring k (:1)),l)
             (g:(((1->num)->A)#((1->num)->A)->bool)->B) gg IN
            ratfunc_place k
             (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `om:(B->B)->bool`; `gg:B`;
      `S:(B->bool)->bool`; `a:A`] CURVE_TOWER_TRACE_AWAY_POINT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `om:(B->B)->bool`; `gg:B`;
    `S:(B->bool)->bool`] CURVE_TOWER_TRACE_AWAY_INFTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> ?res. curve_canonical_residue_data
                   (k,fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y} o
                    poly_const k)
                   (ratfunc_place k
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k a)))
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (ring_sub (poly_ring k (:1)) (poly_var k one)
                                (poly_const k (a:A))))
                   res`
  MP_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_TOWER_POINT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
      `ratfunc_place k
        (ring_sub (poly_ring k (:1)) (poly_var k one)
          (poly_const k (a:A)))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y}
        (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`]
      CURVE_CANONICAL_RESIDUE_DATA_EXISTS) THEN
    ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `R0:A->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `R0:A->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)->bool`;
    `algebra_trace (fraction_ring(poly_ring k (:1)),l)
      (g:(((1->num)->A)#((1->num)->A)->bool)->B) gg`]
    RATFUNC_RESIDUE_AT_ZERO) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = b ==> a = z ==> b = z`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 k:A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) =
      "curve_canonical_residue_data" with Failure _ -> false)) (concl th)))
        THEN
  ASM_SIMP_TAC[RING_0; RATFUNC_TOWER_X0] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CURVE_LOCAL_RESIDUE_DATA_IFF] o
      CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_canonical_residue_data]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `ratfunc_place k
      (ring_sub (poly_ring k (:1)) (poly_var k one)
        (poly_const k (ring_0 (k:A ring))))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one)`;
    `(R0:A->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)->bool) (ring_0 k)`;
    `S:(B->bool)->bool`; `c:(B->bool)->num->A`; `M:num`]
    CURVE_RESIDUE_EXPANSION_SUM) THEN
  ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `ratfunc_place k
      (ring_sub (poly_ring k (:1)) (poly_var k one)
        (poly_const k (ring_0 (k:A ring))))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one)`]
    CURVE_RESIDUE_CONGRUENT) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_canonical_residue_data]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem for any family of uniformizers                        *)
(* ------------------------------------------------------------------------- *)

(* An element close to a uniformizer is a uniformizer                        *)
let CURVE_ORD_CLOSE = prove
 (`!k l (h:A->B) w t x.
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        x IN ring_carrier l /\
        (ring_sub l x t = ring_0 l \/ &2 <= curve_ord l w (ring_sub l x t))
        ==> curve_ord l w x = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x:B = ring_add l t (ring_sub l x t)` SUBST1_TAC THENL
   [MP_TAC(RING_RULE `ring_add l t (ring_sub l x t) = (x:B)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_sub l x t:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
    `ring_sub l x t:B`] CURVE_ORD_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `&2 <= curve_ord l w (ring_sub l x t:B)` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The poles of a differential form a finite set                             *)
let CURVE_KAHLER_POLE_SET_FINITE = prove
 (`!k l (h:A->B) u om.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> u w IN ring_carrier l /\ curve_ord l w (u w) = &1) /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> FINITE {w | curve_place (k,l) h w /\
                        ~(curve_kahler_coeff (k,l) h (u w) om IN w)}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `om = group_id(FST(kahler_module (k,l) (h:A->B)))` THENL
   [MATCH_MP_TAC(MESON[FINITE_EMPTY]
     `(s:(B->bool)->bool) = {} ==> FINITE s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `(u:(B->bool)->B) w`; `om:(B->B)->bool`] CURVE_KAHLER_COEFF_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_HAS_CANONICAL_DIVISOR) THEN
  ASM_REWRITE_TAC[curve_has_canonical_divisor] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(B->B)->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `frag_support(d:(B->bool)frag)`
    THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `u:(B->bool)->B`)) (concl th)))
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `(u:(B->bool)->B) w`; `curve_uniformizer l (w:B->bool)`;
    `om:(B->B)->bool`] CURVE_KAHLER_COEFF_MEM_INDEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `curve_kahler_coeff (k,l) (h:A->B) (curve_uniformizer l w) om`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
  ASM_CASES_TAC
   `curve_kahler_coeff (k,l) (h:A->B) (curve_uniformizer l w) om = ring_0 l`
  THENL
   [UNDISCH_TAC
     `~(curve_kahler_coeff (k,l) (h:A->B) (curve_uniformizer l w) om IN w)`
       THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* The residue theorem over an algebraically closed k, every characteristic, *)
(* for any family u of elements of order 1 and canonical residue data R for  *)
(* u: the traces of the residues of om sum to 0                              *)
let CURVE_RESIDUE_THEOREM_FAMILY = prove
 (`!k l (h:A->B) u R om.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> u w IN ring_carrier l /\ curve_ord l w (u w) = &1 /\
                 curve_canonical_residue_data (k,l) h w (u w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> ring_sum k {w | curve_place (k,l) h w}
             (\w. algebra_trace
                   (k,quotient_ring (subring_generated l w)
                       {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
                   (ring_coset (subring_generated l w)
                       {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
                    h)
                   (R w (curve_kahler_coeff (k,l) h (u w) om))) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x0:B`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `S = {w | curve_place (k,l) (h:A->B) w /\
             ~(curve_kahler_coeff (k,l) h ((u:(B->bool)->B) w) om IN w)}` THEN
  SUBGOAL_THEN `FINITE (S:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC CURVE_KAHLER_POLE_SET_FINITE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN S <=>
        curve_place (k,l) (h:A->B) w /\
        ~(curve_kahler_coeff (k,l) h ((u:(B->bool)->B) w) om IN w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  W(fun (asl,w) -> let f = rand(lhand w) in
    MP_TAC(ISPECL [`k:A ring`; f; `S:(B->bool)->bool`;
      `{w | curve_place (k,l) (h:A->B) w}`] RING_SUM_SUPERSET)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `R:(B->bool)->B->B->bool`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_RESIDUE_TRACE_REGULAR THEN
    EXISTS_TAC `(u:(B->bool)->B) w` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_canonical_residue_data]);
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `S:(B->bool)->bool = {}` THENL
   [ASM_REWRITE_TAC[RING_SUM_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(B->bool)->bool`;
    `\w:B->bool. --(curve_ord l w
       (curve_kahler_coeff (k,l) (h:A->B) ((u:(B->bool)->B) w) om))`]
    CURVE_APPROX_INT_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (ASSUME_TAC o BETA_RULE)) THEN
  ABBREV_TAC `M = N + 1` THEN
  SUBGOAL_THEN `1 <= M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN S
        ==> --(&M) <= curve_ord l w
                       (curve_kahler_coeff (k,l) (h:A->B)
                         ((u:(B->bool)->B) w) om)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(w:B->bool) IN S`) o
      SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `N:num`)) (concl th))) THEN
    EXPAND_TAC "M" THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x0:B`;
    `S:(B->bool)->bool`; `u:(B->bool)->B`; `\w:B->bool. ring_0 k:A`;
    `M + 2`] CURVE_ADAPTED_ELEMENT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> rand(concl th) = `h:A->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!w. w IN S ==> curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN S
        ==> ring_sub l x ((u:(B->bool)->B) w) = ring_0 l \/
            &(M + 2) <= curve_ord l w (ring_sub l x (u w))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(w:B->bool) IN S`) o
      SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `x:B`)) (concl th) &&
      can (find_term ((=) `M:num`)) (concl th))) THEN
    SUBGOAL_THEN `(u:(B->bool)->B) w IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN S ==> curve_ord l w (x:B) = &1` ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_ORD_CLOSE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `(u:(B->bool)->B) w`] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `R:(B->bool)->B->B->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(w:B->bool) IN S`) o
      SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `x:B`)) (concl th) &&
      can (find_term ((=) `M:num`)) (concl th))) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q) ==> (p \/ r)`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN S
        ==> ?cw. (!i. cw i IN ring_carrier k) /\
                 (ring_sub l
                   (ring_mul l (ring_pow l x M)
                     (curve_kahler_coeff (k,l) (h:A->B) x om))
                   (ring_sum l {i | i < M}
                     (\i. ring_mul l (h(cw i)) (ring_pow l x i))) =
                  ring_0 l \/
                  &M <= curve_ord l w
                         (ring_sub l
                           (ring_mul l (ring_pow l x M)
                             (curve_kahler_coeff (k,l) h x om))
                           (ring_sum l {i | i < M}
                             (\i. ring_mul l (h(cw i)) (ring_pow l x i)))))`
  MP_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) w /\ curve_ord l w (x:B) = &1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    MATCH_MP_TAC CURVE_UNIFORMIZER_EXPANSION_EXISTS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
      ASM_SMT_TAC[CURVE_OVER_IMP];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `R:(B->bool)->B->B->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `&M:int`; `--(&M):int`; `ring_pow l (x:B) M`;
      `curve_kahler_coeff (k,l) (h:A->B) x om`] CURVE_APPROX_NEAR_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; CURVE_KAHLER_COEFF_IN_CARRIER] THEN
      CONJ_TAC THEN DISJ2_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `x:B`; `M:num`] CURVE_ORD_POW) THEN
        ASM_SIMP_TAC[INT_MUL_RID; INT_LE_REFL];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
          `(u:(B->bool)->B) w`; `x:B`; `om:(B->B)->bool`]
          CURVE_ORD_COEFF_UNIFORMIZER_INDEP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[INT_ADD_RINV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:(B->bool)->num->A`) THEN
  TRANS_TAC EQ_TRANS `ring_sum k S (\w. (c:(B->bool)->num->A) w (M - 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `R:(B->bool)->B->B->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `(u:(B->bool)->B) w`; `(R:(B->bool)->B->B->bool) w`; `om:(B->B)->bool`;
      `x:B`; `M:num`; `(c:(B->bool)->num->A) w`] CURVE_RESIDUE_POLE_TERM) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om:(B->B)->bool`;
    `S:(B->bool)->bool`; `M:num`; `x:B`; `c:(B->bool)->num->A`]
    CURVE_RESIDUE_RATFUNC_SIDE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  FIRST_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `R:(B->bool)->B->B->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_kahler_coeff (k,l) (h:A->B) ((u:(B->bool)->B) w) om IN w`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `(u:(B->bool)->B) w`; `curve_uniformizer l (w:B->bool)`;
    `om:(B->B)->bool`] CURVE_KAHLER_COEFF_MEM_INDEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Traces from residue fields at places of degree 1                          *)
(* ------------------------------------------------------------------------- *)

(* At a place of degree 1 the trace from the residue field to k sends        *)
(* the class of h c to c                                                     *)
let CURVE_RESIDUE_TRACE_CONST = prove
 (`!k l (h:A->B) w m c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m /\
        curve_place_degree (k,l) h w = 1 /\ c IN ring_carrier k
        ==> algebra_trace (k,quotient_ring (subring_generated l w) m)
             (ring_coset (subring_generated l w) m o h)
             (ring_coset (subring_generated l w) m (h c)) = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_coset (subring_generated l w) m o (h:A->B)`;
                 `k:A ring`;
                 `quotient_ring (subring_generated l w) (m:B->bool)`; `c:A`]
    ALGEBRA_TRACE_NORM_BASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[o_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_OF_NUM_1; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Residue data                                                              *)
(* ------------------------------------------------------------------------- *)

(* The residue field of a place (the maximal ideal written out) is an        *)
(* extension of k                                                            *)
let CURVE_RESIDUE_FIELD_EXTENSION = prove
 (`!k l (h:A->B) w.
        field_extension (k,l) h /\ curve_place (k,l) h w
        ==> field_extension
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o
    MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL));;

(* Residue data vanish on O_w                                                *)
let CURVE_RESIDUE_DATA_REGULAR = prove
 (`!k l (h:A->B) w t res x.
        curve_canonical_residue_data (k,l) h w t res /\ x IN w
        ==> res x =
            ring_0(quotient_ring (subring_generated l w)
                    {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})`,
  REWRITE_TAC[curve_canonical_residue_data; curve_local_residue_data] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

(* Residue data at x with t x in O_w give the class of t x                   *)
let CURVE_RESIDUE_DATA_SIMPLE = prove
 (`!k l (h:A->B) w t res x.
        curve_canonical_residue_data (k,l) h w t res /\
        x IN ring_carrier l /\ ring_mul l t x IN w
        ==> res x =
            ring_coset (subring_generated l w)
             {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
             (ring_mul l t x)`,
  REWRITE_TAC[curve_canonical_residue_data; curve_local_residue_data] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

(* The trace of the residue of an element of O_w is 0                        *)
let CURVE_RESIDUE_TERM_ZERO = prove
 (`!k l (h:A->B) w t res x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_canonical_residue_data (k,l) h w t res /\ x IN w
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
             (res x) =
            ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `res:B->B->bool`; `x:B`] CURVE_RESIDUE_DATA_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ALGEBRA_TRACE_0 THEN
  MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
  MATCH_MP_TAC CURVE_RESIDUE_FIELD_EXTENSION THEN ASM_REWRITE_TAC[]);;

(* At a place of degree 1, if t x is in O_w with value c, then the trace     *)
(* of the residue of x is c                                                  *)
let CURVE_RESIDUE_TERM_SIMPLE = prove
 (`!k l (h:A->B) w t res x c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        curve_canonical_residue_data (k,l) h w t res /\
        x IN ring_carrier l /\ ring_mul l t x IN w /\ c IN ring_carrier k /\
        (ring_mul l t x = h c \/
         &0 < curve_ord l w (ring_sub l (ring_mul l t x) (h c)))
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
             (res x) =
            c`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `res:B->B->bool`; `x:B`] CURVE_RESIDUE_DATA_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ABBREV_TAC
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l w) m (ring_mul l t (x:B)) =
    ring_coset (subring_generated l w) m ((h:A->B) c)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`;
                   `ring_mul l t (x:B)`; `(h:A->B) c`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED; MAXIMAL_IMP_RING_IDEAL] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_mul l t (x:B)`; `c:A`] CURVE_HAS_VALUE_ORD) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC CURVE_RESIDUE_TRACE_CONST THEN ASM_REWRITE_TAC[]]);;

(* A family of canonical residue data for the uniformizers                   *)
let CURVE_RESIDUE_FAMILY_EXISTS = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> ?R. !w. curve_place (k,l) h w
                    ==> curve_canonical_residue_data (k,l) h w
                         (curve_uniformizer l w) (R w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. ?res. curve_place (k,l) (h:A->B) w
              ==> curve_canonical_residue_data (k,l) h w
                   (curve_uniformizer l w) res`
  MP_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC CURVE_CANONICAL_RESIDUE_DATA_EXISTS THEN
    ASM_MESON_TAC[CURVE_UNIFORMIZER];
    REWRITE_TAC[SKOLEM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of differentials                                             *)
(* ------------------------------------------------------------------------- *)

(* Coefficients on dt are l-linear (t of order 1, k perfect)                 *)
let CURVE_KAHLER_COEFF_SMUL_GEN = prove
 (`!k l (h:A->B) x w t a om.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        a IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> curve_kahler_coeff (k,l) h t (SND(kahler_module (k,l) h) a om) =
            ring_mul l a (curve_kahler_coeff (k,l) h t om)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = curve_kahler_coeff (k,l) (h:A->B) t om` THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(kahler_module (k,l) (h:A->B)) a om =
    SND(kahler_module (k,l) h) (ring_mul l a c) (kahler_d (k,l) h t)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:B`; `c:B`;
                   `kahler_d (k,l) (h:A->B) t`] KAHLER_MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN EXPAND_TAC "c" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_KAHLER_COEFF_EQ_UNIFORMIZER THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN ASM_SIMP_TAC[RING_MUL]]);;

(* The coefficient of the zero differential is 0                             *)
let CURVE_KAHLER_COEFF_ID = prove
 (`!k l (h:A->B) x w t.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> curve_kahler_coeff (k,l) h t
             (group_id(FST(kahler_module (k,l) h))) =
            ring_0 l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `ring_0 l:B`] CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
  ASM_SIMP_TAC[RING_0; KAHLER_MODULE_SMUL_0; KAHLER_D_IN_CARRIER]);;

(* The coefficient of om on d of the uniformizer is outside O_w at only      *)
(* finitely many places                                                      *)
let CURVE_KAHLER_COEFF_POLES_FINITE = prove
 (`!k l (h:A->B) om.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> FINITE {w | curve_place (k,l) h w /\
                        ~(curve_kahler_coeff (k,l) h (curve_uniformizer l w) om
                          IN w)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
      THEN
  ASM_CASES_TAC `om = group_id(FST(kahler_module (k,l) (h:A->B)))` THENL
   [MATCH_MP_TAC(MESON[FINITE_EMPTY]
     `(s:(B->bool)->bool) = {} ==> FINITE s`) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_UNIFORMIZER) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `curve_uniformizer l (w:B->bool)`] CURVE_KAHLER_COEFF_ID)
                       THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_HAS_CANONICAL_DIVISOR) THEN
  ASM_REWRITE_TAC[curve_has_canonical_divisor] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(B->B)->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
    is_forall(concl th) &&
    is_imp(snd(strip_forall(concl th))) &&
    is_eq(rand(snd(strip_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(curve_kahler_coeff (k,l) (h:A->B) (curve_uniformizer l w) om IN w)` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER; INT_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Sums                                                                      *)
(* ------------------------------------------------------------------------- *)

(* A sum over a superset of the support, the summand changed on the          *)
(* support                                                                   *)
let RING_SUM_SUPERSET_EQ = prove
 (`!r s t (f:K->A) g.
        s SUBSET t /\ (!x. x IN t /\ ~(x IN s) ==> f x = ring_0 r) /\
        (!x. x IN s ==> f x = g x)
        ==> ring_sum r t f = ring_sum r s g`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS `ring_sum r s (f:K->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorems                                                      *)
(* ------------------------------------------------------------------------- *)

(* The residue sum of om at the diagonal f is the family sum of f om for     *)
(* the uniformizers                                                          *)
let CURVE_RESIDUE_SUM_SMUL = prove
 (`!k l (h:A->B) x R om f.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\ f IN ring_carrier l
        ==> curve_residue_sum (k,l) h R om (\w. f) =
            ring_sum k {w | curve_place (k,l) h w}
             (\w. algebra_trace
                   (k,quotient_ring (subring_generated l w)
                       {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
                   (ring_coset (subring_generated l w)
                       {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
                    h)
                   (R w (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                          (SND(kahler_module (k,l) h) f om))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[curve_residue_sum] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_KAHLER_COEFF_SMUL_GEN THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN ASM_REWRITE_TAC[]);;

(* The residue theorem for the uniformizers at any diagonal f, l finite      *)
(* over some k(x)                                                            *)
let CURVE_RESIDUE_THEOREM_GEN = prove
 (`!k l (h:A->B) x R om f.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\ f IN ring_carrier l
        ==> curve_residue_sum (k,l) h R om (\w. f) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `f:B`]
    CURVE_RESIDUE_SUM_SMUL) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
               ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `curve_uniformizer (l:B ring)`]
    CURVE_RESIDUE_THEOREM_FAMILY) THEN
  ASM_SIMP_TAC[KAHLER_MODULE_SMUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    MESON_TAC[CURVE_UNIFORMIZER]]);;

(* ------------------------------------------------------------------------- *)
(* Polar residues and fibre values                                           *)
(* ------------------------------------------------------------------------- *)

(* The polar residues theorem without the canonical divisor, the simple      *)
(* pole hypothesis and FINITE s                                              *)
let CURVE_POLAR_RESIDUES_SUM_ZERO_GEN = prove
 (`!k l (h:A->B) s om a.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        (!w. w IN s ==> curve_place (k,l) h w) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        (!w. curve_place (k,l) h w /\ ~(w IN s)
             ==> ?f. f IN w /\
                     om = SND(kahler_module (k,l) h) f
                           (kahler_d (k,l) h (curve_uniformizer l w))) /\
        (!w. w IN s
             ==> a w IN ring_carrier k /\
                 ?f. f IN ring_carrier l /\
                     om = SND(kahler_module (k,l) h) f
                           (kahler_d (k,l) h (curve_uniformizer l w)) /\
                     ring_mul l (curve_uniformizer l w) f IN w /\
                     (ring_mul l (curve_uniformizer l w) f = h(a w) \/
                      &0 < curve_ord l w
                            (ring_sub l (ring_mul l (curve_uniformizer l w) f)
                              (h(a w)))))
        ==> ring_sum k s a = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
      THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RESIDUE_FAMILY_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:(B->bool)->B->B->bool`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `curve_uniformizer (l:B ring)`; `R:(B->bool)->B->B->bool`;
                 `om:(B->B)->bool`] CURVE_RESIDUE_THEOREM_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[CURVE_UNIFORMIZER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_SUM_SUPERSET_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `curve_uniformizer l (w:B->bool)`; `f:B`]
      CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CURVE_RESIDUE_TERM_ZERO THEN
    EXISTS_TAC `curve_uniformizer l (w:B->bool)` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_conj(rand(snd(strip_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `curve_uniformizer l (w:B->bool)`; `f:B`]
      CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CURVE_RESIDUE_TERM_SIMPLE THEN
    EXISTS_TAC `curve_uniformizer l (w:B->bool)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]);;

(* The residue of g df/(f - h c) at a simple zero w of f - h c, for any      *)
(* t of order 1: with g df = e dt, t e/(f - h c) is in O_w with value        *)
(* g(w)                                                                      *)
let CURVE_LOG_RESIDUE_VALUE = prove
 (`!k l (h:A->B) x w t f g c e.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1 /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        f IN ring_carrier l /\ g IN ring_carrier l /\ c IN ring_carrier k /\
        curve_ord l w (ring_sub l f (h c)) = &1 /\
        e IN w /\
        SND(kahler_module (k,l) h) g (kahler_d (k,l) h f) =
        SND(kahler_module (k,l) h) e (kahler_d (k,l) h t)
        ==> ring_mul l t (ring_mul l (ring_inv l (ring_sub l f (h c))) e)
            IN w /\
            (ring_mul l t (ring_mul l (ring_inv l (ring_sub l f (h c))) e) =
             h(curve_eval (k,l) h w g) \/
             &0 < curve_ord l w
                   (ring_sub l
                     (ring_mul l t
                       (ring_mul l (ring_inv l (ring_sub l f (h c))) e))
                     (h(curve_eval (k,l) h w g))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ (e:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) (ring_sub l f (h c)) = kahler_d (k,l) h f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP DERIVATION_SUB th;
                                       MATCH_MP DERIVATION_ALGEBRA_MAP th])
                                           THEN
    REWRITE_TAC[group_div; GROUP_INV_ID] THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l g
     (curve_kahler_coeff (k,l) (h:A->B) t (kahler_d (k,l) h f)) = e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `e:B`] CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `SND(kahler_module (k,l) (h:A->B)) e (kahler_d (k,l) h t)`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_KAHLER_COEFF_SMUL_GEN THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER; FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:A->B) c) IN ring_carrier l /\
    ~(ring_sub l f (h c) = ring_0 l) /\ ~(t = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `curve_ord l w (ring_sub l f ((h:A->B) c)) = &1`;
      UNDISCH_TAC `curve_ord l w (t:B) = &1`] THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `fc = ring_sub l f ((h:A->B) c)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `fc:B`] CURVE_LOG_DERIVATIVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT_1] THEN
  ABBREV_TAC
   `lg = ring_div l
         (ring_mul l t
           (curve_kahler_coeff (k,l) (h:A->B) t (kahler_d (k,l) h f))) fc` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(lg:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(lg = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_eval (k,l) (h:A->B) w lg = ring_1 k` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_0 k:A`] CURVE_EVAL_CONST) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (lg:B) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `lg:B`]
      CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `lg:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (lg:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `lg:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l t (ring_mul l (ring_inv l fc) e) IN (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `e = ring_0 (l:B ring)` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    SUBGOAL_THEN `~(ring_inv l fc = ring_0 (l:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_mul l (ring_inv l fc) e = ring_0 (l:B ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `ring_mul l (ring_inv l fc) (e:B)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_inv l (fc:B)`; `e:B`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `fc:B`]
      CURVE_ORD_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `e:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l t (ring_mul l (ring_inv l fc) e) = ring_mul l g (lg:B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "lg" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `e:B`)) THEN
    REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) t fi g c.
        ring_mul r t (ring_mul r fi (ring_mul r g c)) =
        ring_mul r g (ring_mul r (ring_mul r t c) fi)`) THEN
    ASM_SIMP_TAC[RING_INV; CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:B) IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `g = ring_mul l (ring_mul l t (ring_mul l (ring_inv l fc) e))
                     (ring_inv l (lg:B))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `lg:B`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:B ring) g v vi.
          ring_mul r v vi = ring_1 r
          ==> g = ring_mul r (ring_mul r g v) vi`) THEN
      ASM_SIMP_TAC[RING_INV];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) w (ring_mul l t (ring_mul l (ring_inv l fc) e)) =
    curve_eval (k,l) h w g`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                   `lg:B`] CURVE_EVAL_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RID THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_mul l t (ring_mul l (ring_inv l fc) (e:B))`;
                 `curve_eval (k,l) (h:A->B) w g`] CURVE_HAS_VALUE_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let CURVE_FIBRE_VALUES_SUM_ZERO = prove
 (`!k l (h:A->B) x f g c zs.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        x IN ring_carrier l /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_over (k,l) h /\
        f IN ring_carrier l /\ g IN ring_carrier l /\
        (!w. curve_place (k,l) h w
             ==> ?e. e IN w /\
                     SND(kahler_module (k,l) h) g (kahler_d (k,l) h f) =
                     SND(kahler_module (k,l) h) e
                      (kahler_d (k,l) h (curve_uniformizer l w))) /\
        c IN ring_carrier k /\
        (!w. curve_place (k,l) h w /\ &0 < curve_ord l w (ring_sub l f (h c))
             ==> curve_ord l w (ring_sub l f (h c)) = &1) /\
        FINITE zs /\
        (!w. w IN zs <=>
             curve_place (k,l) h w /\ &0 < curve_ord l w (ring_sub l f (h c)))
        ==> ring_sum k zs (\w. curve_eval (k,l) h w g) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_sub l f ((h:A->B) c) = ring_0 l` THENL
   [SUBGOAL_THEN `zs:(B->bool)->bool = {}` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; CURVE_ORD_0; INT_LT_REFL];
      REWRITE_TAC[RING_SUM_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> ?e. e IN w /\
                SND(kahler_module (k,l) h) g (kahler_d (k,l) h f) =
                SND(kahler_module (k,l) h) e
                 (kahler_d (k,l) h (curve_uniformizer l w)) /\
                SND(kahler_module (k,l) h) (ring_inv l (ring_sub l f (h c)))
                 (SND(kahler_module (k,l) h) g (kahler_d (k,l) h f)) =
                SND(kahler_module (k,l) h)
                 (ring_mul l (ring_inv l (ring_sub l f (h c))) e)
                 (kahler_d (k,l) h (curve_uniformizer l w))`
  (LABEL_TAC "pp") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `e:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC KAHLER_MODULE_MUL_SMUL THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; KAHLER_D_IN_CARRIER] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `zs:(B->bool)->bool`;
    `SND(kahler_module (k,l) (h:A->B)) (ring_inv l (ring_sub l f (h c)))
      (SND(kahler_module (k,l) h) g (kahler_d (k,l) h f))`;
    `\w. curve_eval (k,l) (h:A->B) w g`]
   CURVE_POLAR_RESIDUES_SUM_ZERO_GEN)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL; KAHLER_D_IN_CARRIER; RING_INV; RING_SUB];
    X_GEN_TAC `w:B->bool` THEN
    REWRITE_TAC[TAUT `p /\ ~(p /\ q) <=> p /\ ~q`] THEN STRIP_TAC THEN
    REMOVE_THEN "pp" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul l (ring_inv l (ring_sub l f ((h:A->B) c))) e` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l f ((h:A->B) c)`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_INT_ARITH_TAC;
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_ord l w (ring_sub l f ((h:A->B) c)) = &1`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    REMOVE_THEN "pp" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_UNIFORMIZER) THEN
    EXISTS_TAC `ring_mul l (ring_inv l (ring_sub l f ((h:A->B) c))) e` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_INV; RING_SUB] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CURVE_LOG_RESIDUE_VALUE THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[]]);;
