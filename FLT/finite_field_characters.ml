(* ========================================================================= *)
(* Additive characters of finite fields. A finite field k of characteristic  *)
(* p has an additive character ch with values in the p-th roots of unity of  *)
(* a ring c, ch = z^Tr for z in c of order p, and it is nontrivial           *)
(* (FINITE_FIELD_NONTRIVIAL_ADDITIVE_CHARACTER); any additive character has  *)
(* ch(N a) = ch(a)^N (ADDITIVE_CHARACTER_SCALAR).                            *)
(*                                                                           *)
(* The file loads only Library/finite_fields.ml.                             *)
(* ========================================================================= *)

needs "Library/finite_fields.ml";;

let FINITE_FIELD_NONTRIVIAL_ADDITIVE_CHARACTER = prove
 (`!(k:K ring) (c:C ring) z.
        field k /\ FINITE(ring_carrier k) /\
        z IN ring_carrier c /\ ring_order c z = ring_char k
        ==> ?ch. (!a. a IN ring_carrier k
                       ==> ch a IN ring_carrier c /\
                           ring_pow c (ch a) (ring_char k) = ring_1 c) /\
                  (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                         ==> ch(ring_add k a b) =
                             ring_mul c (ch a) (ch b)) /\
                  ch(ring_0 k) = ring_1 c /\
                  (?a. a IN ring_carrier k /\ ~(ch a = ring_1 c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(k:K ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  ABBREV_TAC
   `tr = algebra_trace (integer_mod_ring p,k:K ring) (ring_of_int k)` THEN
  SUBGOAL_THEN `ring_homomorphism (integer_mod_ring p,k:K ring) (ring_of_int k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k ==> ?n. n < p /\ (tr:K->int) a = &n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_int(k:K ring)`; `integer_mod_ring p`;
                   `k:K ring`; `a:K`] ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXISTS_TAC `num_of_int((tr:K->int) a)` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT];
    ALL_TAC] THEN
  EXISTS_TAC `\a. ring_pow c (z:C) (num_of_int((tr:K->int) a))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    ASM_SIMP_TAC[RING_POW_EQ_1] THEN SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    MP_TAC(ISPECL [`ring_of_int(k:K ring)`; `integer_mod_ring p`;
                   `k:K ring`; `a:K`; `b:K`] ALGEBRA_TRACE_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:K`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:K`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_ADD; INT_OF_NUM_REM;
                    NUM_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL [`c:C ring`; `z:C`; `n1 + n2:num`] RING_POW_MOD_ORDER) THEN
    ASM_REWRITE_TAC[];
    EXPAND_TAC "tr" THEN ASM_SIMP_TAC[ALGEBRA_TRACE_0] THEN
    REWRITE_TAC[INTEGER_MOD_RING; NUM_OF_INT_OF_NUM; ring_pow];
    MP_TAC(ISPECL [`ring_of_int(k:K ring)`; `integer_mod_ring p`; `k:K ring`]
      ALGEBRA_TRACE_SURJECTIVE_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension; FIELD_INTEGER_MOD_RING;
                      RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `&1:int`) THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN
    REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN
    SUBGOAL_THEN `1 < p` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `&1:int`)) THEN
    ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; RING_POW_1; GSYM RING_ORDER_EQ_1]]);;

let ADDITIVE_CHARACTER_SCALAR = prove
 (`!(k:K ring) (c:C ring) ch n a.
        (!a. a IN ring_carrier k ==> ch a IN ring_carrier c) /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k
               ==> ch(ring_add k a b) = ring_mul c (ch a) (ch b)) /\
        ch(ring_0 k) = ring_1 c /\ a IN ring_carrier k
        ==> ch(ring_mul k (ring_of_num k n) a) = ring_pow c (ch a) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_LZERO; ring_pow]; ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT2 ring_of_num; RING_ADD_RDISTRIB; RING_OF_NUM; RING_1;
               RING_MUL_LID; RING_MUL; ring_pow] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]);;
