(* ========================================================================= *)
(* Constant reduction at full level: Laurent series of xh_function_field_bar *)
(* with coefficients in a number field, and a rescaling with a unit          *)
(* coefficient over a valuation subring lying over a prime p.                *)
(* The library needs come first, then the work files.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 9 theorems of this file are kept.    *)

needs "Multivariate/transcendentals.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/prime_split.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/ecjinv.ml";;
needs "FLT/mf_levelhgauss.ml";;
needs "FLT/mf_fldefs.ml";;

let mf_constredgauss_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: coefficient fields of Laurent series, the DVR of a number *)
(* subfield                                                                  *)
(* ------------------------------------------------------------------------- *)

(* A ring homomorphism from Q into a field of characteristic 0 maps the      *)
(* rationals into the prime subfield (as RATIONAL_FIELD_HOMOMORPHISM_IMAGE   *)
(* of Elliptic/ecgalq.ml, which is outside the needs closure).               *)
let RATIONAL_FIELD_HOMOMORPHISM_INTO_PRIME_SUBFIELD = prove
 (`!(k:A ring) h x.
        field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
        rational x
        ==> h x IN ring_carrier(subfield_generated k {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
  UNDISCH_TAC `rational x` THEN REWRITE_TAC[RATIONAL_INT_FRAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit rational_field (ring_of_int rational_field b)`
  ASSUME_TAC THENL
   [SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    ASM_MESON_TAC[REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int a / real_of_int b =
    ring_mul rational_field (ring_of_int rational_field a)
      (ring_inv rational_field (ring_of_int rational_field b))`
  SUBST1_TAC THENL
   [SIMP_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT;
             RATIONAL_FIELD_CLAUSES; real_div];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
      lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC RING_INV THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

(* A family of elements of a discrete valuation ring, not all zero, has a    *)
(* nonzero member dividing all members.                                      *)
let DVR_EXISTS_MEMBER_DIVIDING_FAMILY = prove
 (`!(r:A ring) (f:K->A) s.
        DVR r /\ (!i. i IN s ==> f i IN ring_carrier r) /\
        (?i. i IN s /\ ~(f i = ring_0 r))
        ==> ?j. j IN s /\ ~(f j = ring_0 r) /\
                !i. i IN s ==> ring_divides r (f j) (f i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring(r:A ring)` MP_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  REWRITE_TAC[NOETHERIAN_RING_EQ_MAXIMAL] THEN
  DISCH_THEN(MP_TAC o SPEC `{ideal_generated r {(f:K->A) i} | i IN s}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_GSPEC; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i IN s ==> ring_divides r ((f:K->A) j) (f i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(f:K->A) x`; `(f:K->A) j`]
      SUBSET_IDEALS_GENERATED_SING) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {(f:K->A) x}`;
                   `ideal_generated r {(f:K->A) j}`]
      DVR_IDEALS_TOTALLY_ORDERED) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[PSUBSET] THEN
    ASM_MESON_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  EXISTS_TAC `j:K` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
  ASM_REWRITE_TAC[RING_DIVIDES_ZERO]);;

(* The coefficients of a constant multiple c z of a Laurent series z are the *)
(* c multiples of the coefficients of z (a promoted copy of a local lemma of *)
(* modcurve_jq.ml).                                                          *)
let LAURENT_COEFF_CONST_MUL = prove
 (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
     field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
     ==> laurent_coeff k i (ring_mul (laurent_field k) (laurent_const k c) z) =
         ring_mul k c (laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  SUBGOAL_THEN
   `?n. !j. j < --(&n) ==> laurent_coeff k j z = ring_0 (k:A ring)`
  (X_CHOOSE_THEN `n:num` (LABEL_TAC "zb")) THENL
   [EXISTS_TAC `num_of_int(abs b)` THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  SUBGOAL_THEN `!j. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
    ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                 `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
        LAURENT_COEFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
    SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
      (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
        (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
    ANTS_TAC THENL
     [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
       THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The rescaling with a unit coefficient                                     *)
(* ------------------------------------------------------------------------- *)

the_interface := mf_constredgauss_saved_interface;;
