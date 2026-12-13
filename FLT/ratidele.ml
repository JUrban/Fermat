(* ========================================================================= *)
(* The rational ideles: the sign normalizer and the unit residues of a       *)
(* finite idele.                                                             *)
(*                                                                           *)
(* An idele x of rational_field is a pair of an infinite and a finite adele, *)
(* as in FLT/heckechar.ml's unit_group(adele_ring k) at A = real; O is       *)
(* ring_of_integers rational_field, K_P = fraction_ring(adic_completion_ring *)
(* O P) and O_P = adic_completion_ring O P.                                  *)
(*                                                                           *)
(* Contents.                                                                 *)
(* Definitions:                                                              *)
(*   rat_idele_arch_coord     the real coordinate of FST x;                  *)
(*   rat_idele_arch_sign      its sign, &1 or -- &1;                         *)
(*   rat_idele_normalizer     rho: the sign times the product of the         *)
(*                            p zpow ord_P x over the primes P = (p);        *)
(*   rat_idele_unit_at        x_P / rho(x) in K_P;                           *)
(*   rat_idele_unit_int_at    the same as an element of O_P;                 *)
(*   rat_idele_unit_padic_at  at the prime ideal (p);                        *)
(*   rat_idele_unit_residues  its residues mod p^(index p N)                 *)
(*                            for the primes p dividing N;                   *)
(*   rat_idele_unit_residue   the residue mod N with those                   *)
(*                            residues.                                      *)
(* Theorem RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL:                                *)
(* for ~(M = 0) and a                                                        *)
(* finite idele unit u with all valuations 0, u minus the image of the       *)
(* residue mod M of the idele (1,u) is in the ideal ball of the ideal (M).   *)
(* Ten of its lemmas are top-level theorems before it; its                   *)
(* local lemmas (lemma_ names) are in proof order; four are copies of        *)
(* theorems outside this file's needs: lemma_crt_family, local to            *)
(* RAT_IDELE_CRT                                                             *)
(* (CHINESE_REMAINDER_FAMILY, Library/multiplicative.ml),                    *)
(* lemma_ring_eval (FINITE_ADELE_RING_EVAL, FLT/adelic_height.ml),           *)
(* lemma_sub_eval and lemma_map_comp (FINITE_ADELE_RING_SUB_EVAL and         *)
(* FINITE_ADELE_MAP_INTEGRAL_COMPONENT, FLT/automorphic.ml).                 *)
(* ========================================================================= *)

needs "FLT/adelicgl2.ml";;
needs "FLT/ideles.ml";;
needs "Library/rational_field.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. The definitions.                                               *)
(* ------------------------------------------------------------------------- *)

(* R1 rat_idele_arch_coord.                                                  *)
let rat_idele_arch_coord = new_definition
 `rat_idele_arch_coord
   (x:((real->complex)->complex)#
      ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
        Re(FST x (RESTRICTION (ring_carrier rational_field) Cx))`;;

(* R2 rat_idele_arch_sign.                                                   *)
let rat_idele_arch_sign = new_definition
 `rat_idele_arch_sign x =
        if &0 < rat_idele_arch_coord x then &1 else --(&1:real)`;;

(* R3 rat_idele_normalizer.                                                  *)
let rat_idele_normalizer = new_definition
 `rat_idele_normalizer x =
        rat_idele_arch_sign x *
        product {P | prime_ideal (ring_of_integers rational_field) P /\
                     ~(P = {ring_0(ring_of_integers rational_field)}) /\
                     ~(finite_adele_valuation (ring_of_integers rational_field)
                         P (SND x) = &0)}
                (\P. &(ring_char(quotient_ring
                                  (ring_of_integers rational_field) P)) zpow
                     finite_adele_valuation (ring_of_integers rational_field)
                       P (SND x))`;;

(* R4 rat_idele_unit_at.                                                     *)
let rat_idele_unit_at = new_definition
 `rat_idele_unit_at P x =
        ring_div (fraction_ring(adic_completion_ring
                                  (ring_of_integers rational_field) P))
                 (SND x P)
                 (finite_adele_map (ring_of_integers rational_field,
                                    rational_field) I
                                   (rat_idele_normalizer x) P)`;;

(* R5 rat_idele_unit_int_at.                                                 *)
let rat_idele_unit_int_at = new_definition
 `rat_idele_unit_int_at P x =
        @y. y IN ring_carrier(adic_completion_ring
                                (ring_of_integers rational_field) P) /\
            ring_fractionate (adic_completion_ring
                                (ring_of_integers rational_field) P)
             {a | ring_regular (adic_completion_ring
                                 (ring_of_integers rational_field) P) a} y =
            rat_idele_unit_at P x`;;

(* R6 rat_idele_unit_padic_at.                                               *)
let rat_idele_unit_padic_at = new_definition
 `rat_idele_unit_padic_at p x =
        rat_idele_unit_int_at
         (ideal_generated (ring_of_integers rational_field) {&p}) x`;;

(* R7 rat_idele_unit_residues.                                               *)
let rat_idele_unit_residues = new_definition
 `rat_idele_unit_residues N x =
        RESTRICTION {p | prime p /\ p divides N}
         (\p. @m. &0 <= m /\ m < &(p EXP index p N) /\
                  real_of_int m IN rat_idele_unit_padic_at p x (index p N))`;;

(* R8 rat_idele_unit_residue.                                                *)
let rat_idele_unit_residue = new_definition
 `rat_idele_unit_residue N x =
        @m. &0 <= m /\ m < &N /\
            !p. prime p /\ p divides N
                ==> m rem &(p EXP index p N) = rat_idele_unit_residues N x p`;;

(* ------------------------------------------------------------------------- *)
(* Section 2. The unit residue of a finite idele unit.                       *)
(* ------------------------------------------------------------------------- *)

(* Lemmas of the unit residue of a finite idele unit with all valuations 0.  *)

let RATIONAL_INTEGERS_DEDEKIND_FRACTIONS = prove
 (`dedekind_domain(ring_of_integers rational_field) /\
   field_of_fractions(ring_of_integers rational_field,rational_field) I`,
  SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; DEDEKIND_RING_OF_INTEGERS;
           NUMBER_FIELD_RATIONAL_FIELD_COMPAT]);;

let RATIONAL_FIELD_CX_COMPLEX_EMBEDDING = prove
 (`RESTRICTION (ring_carrier rational_field) Cx IN
   complex_embeddings rational_field`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
    THEN
  REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES; COMPLEX_RING_CLAUSES;
              SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION; IN_UNIV] THEN
  SIMP_TAC[RATIONAL_CLOSED; CX_NEG; CX_ADD; CX_MUL]);;

let RAT_IDELE_NORMALIZER_FINITE_UNIT = prove
 (`!u. (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                &0)
       ==> rat_idele_normalizer
             (ring_1(infinite_adele_ring rational_field),u) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rat_idele_normalizer; rat_idele_arch_sign; rat_idele_arch_coord;
              FST; SND; INFINITE_ADELE_RING; RESTRICTION;
                RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; RE_CX;
              REAL_LT_01; REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)}) /\
         ~(finite_adele_valuation (ring_of_integers rational_field) P u =
           &0)} = {}`
   (fun th -> REWRITE_TAC[th; PRODUCT_CLAUSES]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let RAT_IDELE_UNIT_AT_FINITE_UNIT = prove
 (`!u P. u IN ring_carrier(finite_adele_ring(ring_of_integers
   rational_field)) /\
         prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)}) /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)})
              ==> finite_adele_valuation (ring_of_integers rational_field) P
                u =
                  &0)
         ==> rat_idele_unit_at P
               (ring_1(infinite_adele_ring rational_field),u) = u P`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rat_idele_unit_at;
    RAT_IDELE_NORMALIZER_FINITE_UNIT; SND] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
    RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
             GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; FINITE_ADELE_RING] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  MATCH_MP_TAC RING_DIV_1 THEN
  UNDISCH_TAC
   `u IN ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
     THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  ASM_SIMP_TAC[]);;

let RAT_IDELE_UNIT_INT_AT_FINITE_UNIT = prove
 (`!u P. u IN ring_carrier(finite_adele_ring(ring_of_integers
   rational_field)) /\
         prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)}) /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)})
              ==> finite_adele_valuation (ring_of_integers rational_field) P
                u =
                  &0)
         ==> rat_idele_unit_int_at P
               (ring_1(infinite_adele_ring rational_field),u) IN
             ring_carrier(adic_completion_ring (ring_of_integers
               rational_field)
                            P) /\
             ring_fractionate
              (adic_completion_ring (ring_of_integers rational_field) P)
              {a | ring_regular
                    (adic_completion_ring (ring_of_integers rational_field) P)
                    a}
              (rat_idele_unit_int_at P
                (ring_1(infinite_adele_ring rational_field),u)) = u P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rat_idele_unit_int_at] THEN
  ASM_SIMP_TAC[RAT_IDELE_UNIT_AT_FINITE_UNIT] THEN
  SUBGOAL_THEN
   `?y. y IN ring_carrier(adic_completion_ring
                            (ring_of_integers rational_field) P) /\
        ring_fractionate
         (adic_completion_ring (ring_of_integers rational_field) P)
         {a | ring_regular
               (adic_completion_ring (ring_of_integers rational_field) P)
               a} y = u P`
  (MP_TAC o SELECT_RULE) THENL
   [ALL_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                 `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
    FINITE_ADELE_VALUATION_INTEGRAL) THEN
  ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; INT_LE_REFL; IN_IMAGE]
    THEN MESON_TAC[]);;

let RAT_IDELE_CRT =
  let lemma_crt_family = prove
   (`!ps (m:X->num) b.
          FINITE ps /\ (!P. P IN ps ==> ~(m P = 0)) /\
          (!P P'. P IN ps /\ P' IN ps /\ ~(P = P') ==> coprime(m P,m P'))
          ==> ?x. !P. P IN ps ==> (x == b P) (mod m P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`b:X->num`,`b:X->num`) THEN SPEC_TAC(`m:X->num`,`m:X->num`) THEN
    POP_ASSUM MP_TAC THEN SPEC_TAC(`ps:X->bool`,`ps:X->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`P0:X`; `ps0:X->bool`] THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC [`m:X->num`; `b:X->num`] THEN
    REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN REPEAT DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL [`m:X->num`; `b:X->num`]) THEN
    REWRITE_TAC[IMP_IMP] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `x0:num`) THEN
    SUBGOAL_THEN `coprime((m:X->num) P0,nproduct ps0 m) /\
                  ~(nproduct ps0 (m:X->num) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN CONJ_TAC THENL
       [MATCH_MP_TAC COPRIME_NPRODUCT THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(m:X->num) P0`; `nproduct ps0 (m:X->num)`;
                  `(b:X->num) P0`; `x0:num`] CHINESE_REMAINDER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `c1:num`
      (X_CHOOSE_THEN `c2:num` (STRIP_ASSUME_TAC o MATCH_MP (NUMBER_RULE
        `(x:num) = u + c1 * m /\ x = v + c2 * M
         ==> (x == u) (mod m) /\ (x == v) (mod M)`))))) THEN
    EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `x0:num` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `nproduct ps0 (m:X->num)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:X->num`; `ps0:X->bool`; `P:X`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC NUMBER_RULE) in
  prove
   (`!N (f:num->int).
       ~(N = 0) /\
       (!p. prime p /\ p divides N ==> &0 <= f p /\ f p < &(p EXP index p N))
       ==> ?m. &0 <= m /\ m < &N /\
               !p. prime p /\ p divides N ==> m rem &(p EXP index p N) = f p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`{p | prime p /\ p divides N}`; `\p. p EXP index p N`;
                   `\p. num_of_int((f:num->int) p)`] lemma_crt_family) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides N}` THEN
        ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
        SIMP_TAC[EXP_EQ_0] THEN MESON_TAC[PRIME_IMP_NZ];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC COPRIME_EXP THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
        MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `x:num`) THEN
    EXISTS_TAC `&(x MOD N):int` THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; MOD_LT_EQ; INT_OF_NUM_REM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(f:num->int) p`,`z:int`) THEN REWRITE_TAC[IMP_CONJ] THEN
    REWRITE_TAC[GSYM INT_FORALL_POS] THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN
    X_GEN_TAC `b:num` THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `p EXP index p N divides N` ASSUME_TAC THENL
     [REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX; LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `b MOD (p EXP index p N)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[MOD_LT]] THEN
    REWRITE_TAC[GSYM CONG] THEN
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL]);;

let RAT_IDELE_PRIME_IDEALS = prove
 (`!P. prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0(ring_of_integers rational_field)}) <=>
       ?p. prime p /\
           P = ideal_generated (ring_of_integers rational_field) {&p}`,
  GEN_TAC THEN
  SUBGOAL_THEN `!n. ring_of_num real_ring n = &n` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; REAL_RING_CLAUSES; REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers rational_field) = &0` SUBST1_TAC THENL
   [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`real_ring`; `P:real->bool`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ; FIELD_REAL_RING;
                  RING_CHAR_EQ_0; REAL_RING_CLAUSES; REAL_OF_NUM_EQ]);;

let RAT_IDELE_ADIC_OPS = prove
 (`ring_0(ring_of_integers rational_field) = &0 /\
   ring_1(ring_of_integers rational_field) = &1 /\
   (!x y. ring_add (ring_of_integers rational_field) x y = x + y) /\
   (!x y. ring_sub (ring_of_integers rational_field) x y = x - y) /\
   (!x y. ring_mul (ring_of_integers rational_field) x y = x * y) /\
   (!x n. ring_pow (ring_of_integers rational_field) x n = x pow n)`,
  (* Library/rational_field.ml *)
  ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES);;

let RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS = prove
 (`!u p e.
     u IN ring_carrier(finite_adele_ring(ring_of_integers rational_field)) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     prime p
     ==> ?m. &0 <= m /\ m < &(p EXP e) /\
             real_of_int m IN
             rat_idele_unit_padic_at p
               (ring_1(infinite_adele_ring rational_field),u) e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_idele_unit_padic_at] THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p}` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
                `P:real->bool`] RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`rat_idele_unit_int_at P
              (ring_1(infinite_adele_ring rational_field),u)`,
           `y:num->real->bool`) THEN
  X_GEN_TAC `y:num->real->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                 `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `e:num` o
             CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?k. a = real_of_int k` (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC)
  THENL
   [ASM_MESON_TAC[REAL_OF_INT_OF_REAL;
     RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  EXISTS_TAC `k rem &(p EXP e)` THEN
  SUBGOAL_THEN `~(&(p EXP e):int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `&(p EXP e):int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_ABS_NUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun th -> REWRITE_TAC[th])) THEN
  ASM_SIMP_TAC[IN_RING_COSET; RING_COSET_EQ; RING_IDEAL_IDEAL_POW;
               RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT]
                 THEN
  EXPAND_TAC "P" THEN
  SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
           INTEGER_CLOSED] THEN
  REWRITE_TAC[RAT_IDELE_ADIC_OPS] THEN
  SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
           INTEGER_CLOSED] THEN
  REWRITE_TAC[ring_divides; RAT_IDELE_ADIC_OPS;
    RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
              INTEGER_REAL_OF_INT] THEN
  SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
  EXISTS_TAC `real_of_int(--(k div &(p EXP e)))` THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  MP_TAC(SPECL [`k:int`; `&(p EXP e):int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
                         [CONJUNCT1 th]) THEN
  REWRITE_TAC[REAL_OF_INT_CLAUSES; REAL_OF_NUM_POW] THEN CONV_TAC INT_RING);;

let RAT_IDELE_UNIT_PADIC_KERNEL = prove
 (`!p e (y:num->real->bool) m.
     prime p /\
     y IN ring_carrier(adic_completion_ring (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p})) /\
     real_of_int m IN y e
     ==> ?w. w IN ring_carrier(adic_completion_ring (ring_of_integers
       rational_field) (ideal_generated (ring_of_integers rational_field)
         {&p})) /\
             ring_sub (adic_completion_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}))
               y (adic_completion_ring_map (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field) {&p})
                   (real_of_int m)) =
             ring_mul (adic_completion_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}))
               (adic_completion_ring_map (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field) {&p}) (&p
                   pow e)) w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(adic_completion_ring_map (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p})
            (real_of_int m)) IN ring_carrier(adic_completion_ring
              (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p}))`
              ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `(ideal_generated
     (ring_of_integers rational_field) {&p})`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `&p:real`;
    `ring_sub (adic_completion_ring (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p})) y
              (adic_completion_ring_map (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p})
            (real_of_int m))`; `e:num`]
    ADIC_COMPLETION_RING_PRINCIPAL_KERNEL) THEN
  REWRITE_TAC[RAT_IDELE_ADIC_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
    INTEGER_CLOSED;
               REAL_OF_NUM_EQ; PRIME_IMP_NZ] THEN
  CONJ_TAC THENL [MESON_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
    DEDEKIND_IMP_INTEGRAL_DOMAIN]; ALL_TAC]
    THEN
  MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `(ideal_generated
    (ring_of_integers rational_field) {&p})`; `e:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_THEN(MP_TAC o SPECL [`y:num->real->bool`; `(adic_completion_ring_map
    (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p})
            (real_of_int m))`] o
             MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[adic_completion_ring_map] THEN BETA_TAC THEN
  MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `(ideal_generated
    (ring_of_integers rational_field) {&p})`; `y:num->real->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `e:num` o
             CONJUNCT1) THEN
  SUBGOAL_THEN `integer a` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:num->real->bool) e =
                ring_coset (ring_of_integers rational_field) (ideal_pow
                  (ring_of_integers rational_field) (ideal_generated
                    (ring_of_integers rational_field) {&p}) e) (real_of_int
                      m)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `real_of_int m IN (y:num->real->bool) e` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW;
                 RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT]
                   THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset (ring_of_integers rational_field) (ideal_pow
    (ring_of_integers rational_field) (ideal_generated (ring_of_integers
      rational_field) {&p}) e) (real_of_int m) IN
                ring_carrier(quotient_ring (ring_of_integers rational_field)
                  (ideal_pow (ring_of_integers rational_field)
                    (ideal_generated (ring_of_integers rational_field) {&p})
                      e))`
  ASSUME_TAC THENL
   [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
    MESON_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW]);;

let RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL =
  let lemma_unit = prove
   (`!p c. prime p /\ ~(p divides c)
           ==> ring_unit
                (adic_completion_ring (ring_of_integers rational_field)
                  (ideal_generated (ring_of_integers rational_field) {&p}))
                (adic_completion_ring_map (ring_of_integers rational_field)
                  (ideal_generated (ring_of_integers rational_field) {&p})
                  (&c))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_RING_UNIT THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers rational_field`;
                     `ideal_generated (ring_of_integers rational_field) {&p}`]
        RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[adic_completion_ring_map] THEN
    SIMP_TAC[RING_UNIT_QUOTIENT_RING_COSET; RING_IDEAL_IDEAL_POW;
             RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
    SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[RAT_IDELE_ADIC_OPS] THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[ring_divides; RAT_IDELE_ADIC_OPS;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
    SUBGOAL_THEN `coprime(c,p EXP n)` ASSUME_TAC THENL
     [MATCH_MP_TAC COPRIME_EXP THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:num`; `p EXP n`] BEZOUT_ADD) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `x:num`; `y:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `d = 1` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ONE; NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d divides 1`];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (MP_TAC o AP_TERM `real_of_num`)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_POW] THEN
    DISCH_TAC THENL
     [EXISTS_TAC `&x:real` THEN SIMP_TAC[INTEGER_CLOSED] THEN
      EXISTS_TAC `&y:real` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `-- &y:real` THEN SIMP_TAC[INTEGER_CLOSED] THEN
      EXISTS_TAC `-- &x:real` THEN SIMP_TAC[INTEGER_CLOSED] THEN
      ASM_REAL_ARITH_TAC]) in
  let lemma_divm = prove
   (`!p M w.
       prime p /\ ~(M = 0) /\ w IN ring_carrier(adic_completion_ring
         (ring_of_integers rational_field) (ideal_generated (ring_of_integers
           rational_field) {&p}))
       ==> ring_mul (adic_completion_ring (ring_of_integers rational_field)
         (ideal_generated (ring_of_integers rational_field) {&p}))
             (adic_completion_ring_map (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}) (&p pow
                 index p M)) w IN
           ideal_generated (adic_completion_ring (ring_of_integers
             rational_field) (ideal_generated (ring_of_integers rational_field)
               {&p}))
             (IMAGE (adic_completion_ring_map (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}))
                    (ideal_generated (ring_of_integers rational_field) {&M}))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`p:num`; `c:num`] lemma_unit) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:num->real->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `(ideal_generated
      (ring_of_integers rational_field) {&p})`]
        RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ABBREV_TAC `f = adic_completion_ring_map (ring_of_integers rational_field)
      (ideal_generated (ring_of_integers rational_field) {&p})` THEN DISCH_TAC
        THEN
    SUBGOAL_THEN `!x. integer x ==> (f:real->num->real->bool) x IN
                      ring_carrier(adic_completion_ring (ring_of_integers
                        rational_field) (ideal_generated (ring_of_integers
                          rational_field) {&p}))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
        RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:real->num->real->bool)(&M) =
                  ring_mul (adic_completion_ring (ring_of_integers
                    rational_field) (ideal_generated (ring_of_integers
                      rational_field) {&p})) (f(&p pow index p M)) (f(&c))`
                        ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`(&p:real) pow index p M`; `&c:real`] o
                  MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      SIMP_TAC[RAT_IDELE_ADIC_OPS; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
               INTEGER_CLOSED] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (adic_completion_ring (ring_of_integers
      rational_field) (ideal_generated (ring_of_integers rational_field) {&p}))
        ((f:real->num->real->bool)(&c))
                    (ring_mul (adic_completion_ring (ring_of_integers
                      rational_field) (ideal_generated (ring_of_integers
                        rational_field) {&p})) v w) = w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID; INTEGER_CLOSED]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_generated (adic_completion_ring (ring_of_integers
      rational_field) (ideal_generated (ring_of_integers rational_field) {&p}))
        {(f:real->num->real->bool)(&M)}` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; INTEGER_CLOSED] THEN
      REWRITE_TAC[ring_divides] THEN
      ASM_SIMP_TAC[RING_MUL; INTEGER_CLOSED] THEN
      EXISTS_TAC `ring_mul (adic_completion_ring (ring_of_integers
        rational_field) (ideal_generated (ring_of_integers rational_field)
          {&p})) v w` THEN
      ASM_SIMP_TAC[RING_MUL; INTEGER_CLOSED; GSYM RING_MUL_ASSOC];
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN REWRITE_TAC[SING_SUBSET] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[IN_IDEAL_GENERATED_SELF;
        RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                  INTEGER_CLOSED]]) in
  let lemma_ring_eval = prove
   (`!(r:A ring) P x y.
          prime_ideal r P /\ ~(P = {ring_0 r})
          ==> ring_0 (finite_adele_ring r) P =
              ring_0 (fraction_ring(adic_completion_ring r P)) /\
              ring_1 (finite_adele_ring r) P =
              ring_1 (fraction_ring(adic_completion_ring r P)) /\
              ring_add (finite_adele_ring r) x y P =
              ring_add (fraction_ring(adic_completion_ring r P)) (x P) (y P) /\
              ring_mul (finite_adele_ring r) x y P =
              ring_mul (fraction_ring(adic_completion_ring r P)) (x P) (y P)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FINITE_ADELE_RING] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]) in
  let lemma_sub_eval = prove
   (`!(r:A ring) P (s:(A->bool)->(num->A->bool)#(num->A->bool)->bool) t.
       prime_ideal r P /\ ~(P = {ring_0 r})
       ==> ring_sub (finite_adele_ring r) s t P =
           ring_sub (fraction_ring(adic_completion_ring r P)) (s P) (t P)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[lemma_ring_eval] THEN
    REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[]) in
  let lemma_map_comp = prove
   (`!(k:A ring) (P:A->bool) (b:A).
          number_field k /\ prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0 k}) /\ b IN ring_carrier(ring_of_integers k)
          ==> finite_adele_map (ring_of_integers k,k) I b P =
              ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                                 a}
               (adic_completion_ring_map (ring_of_integers k) P b)`,
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                   `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPEC `b:A` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[I_THM]) in
  let lemma_ball_at = prove
   (`!M (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool) m P.
       ~(M = 0) /\
       u IN ring_carrier(finite_adele_ring (ring_of_integers rational_field)) /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
       (!p. prime p /\ p divides M
            ==> real_of_int m IN rat_idele_unit_padic_at p
              (ring_1(infinite_adele_ring rational_field),u) (index p M)) /\
       prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
       ==> ring_sub (finite_adele_ring (ring_of_integers rational_field)) u
            (finite_adele_map ((ring_of_integers
              rational_field),rational_field) I (real_of_int m)) P IN
           IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
             rational_field) P) {a | ring_regular (adic_completion_ring
               (ring_of_integers rational_field) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers
                   rational_field) P)
                   (IMAGE (adic_completion_ring_map (ring_of_integers
                     rational_field) P)
                          (ideal_generated (ring_of_integers rational_field)
                            {&M})))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[lemma_sub_eval] THEN
    ABBREV_TAC `y = rat_idele_unit_int_at P (ring_1(infinite_adele_ring
      rational_field),u)` THEN
    MP_TAC(SPECL [`u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `P:real->bool`] RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `real_of_int m`]
      lemma_map_comp) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT]
                  THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RAT_IDELE_ADIC_OPS];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `adic_completion_ring_map (ring_of_integers rational_field) P
      (real_of_int m) IN
                  ring_carrier (adic_completion_ring (ring_of_integers
                    rational_field) P)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `P:real->bool`]
        RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; ring_homomorphism; SUBSET;
                   FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers rational_field)
      P)`; `{a | ring_regular (adic_completion_ring (ring_of_integers
        rational_field) P) a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:num->real->bool`;
      `adic_completion_ring_map (ring_of_integers rational_field) P
        (real_of_int m)`] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    SUBGOAL_THEN `?p. prime p /\ P = ideal_generated (ring_of_integers
      rational_field) {&p}`
    (X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    SUBGOAL_THEN `real_of_int m IN (y:num->real->bool) (index p M)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(p:num) divides M` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
        ASM_REWRITE_TAC[rat_idele_unit_padic_at];
        ALL_TAC] THEN
      SUBGOAL_THEN `index p M = 0` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[INDEX_EQ_0]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `ideal_generated
        (ring_of_integers rational_field) {&p}`;
                     `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `0` o
                 CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `integer a` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_RING_COSET; RING_COSET_EQ; RING_IDEAL_IDEAL_POW;
                   RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                   INTEGER_REAL_OF_INT] THEN
      REWRITE_TAC[IDEAL_POW_0] THEN MATCH_MP_TAC RING_SUB THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                      INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `index p M`; `y:num->real->bool`; `m:int`]
      RAT_IDELE_UNIT_PADIC_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->real->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC lemma_divm THEN ASM_REWRITE_TAC[]) in
  let lemma_coset_rem = prove
   (`!p e (y:num->real->bool) m.
       prime p /\
       y IN ring_carrier(adic_completion_ring (ring_of_integers rational_field)
                           (ideal_generated (ring_of_integers rational_field)
                             {&p})) /\
       real_of_int(m rem &(p EXP e)) IN y e
       ==> real_of_int m IN y e`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `(ideal_generated
      (ring_of_integers rational_field) {&p})`;
                   `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `e:num` o
               CONJUNCT1) THEN
    SUBGOAL_THEN `integer a` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT]; ALL_TAC] THEN
    UNDISCH_TAC `real_of_int(m rem &(p EXP e)) IN (y:num->real->bool) e` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                 INTEGER_REAL_OF_INT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                 INTEGER_REAL_OF_INT] THEN
    SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
      INTEGER_CLOSED] THEN
    REWRITE_TAC[RAT_IDELE_ADIC_OPS] THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
    REWRITE_TAC[ring_divides; RAT_IDELE_ADIC_OPS;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT] THEN
    SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
    EXISTS_TAC `real_of_int(m div &(p EXP e))` THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
    SUBGOAL_THEN `~(&(p EXP e):int = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ; EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:int`; `&(p EXP e):int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
                           [CONJUNCT1 th]) THEN
    REWRITE_TAC[REAL_OF_INT_CLAUSES; REAL_OF_NUM_POW] THEN CONV_TAC INT_RING) in
  prove
   (`!M (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
      ~(M = 0) /\
      u IN group_carrier(unit_group(finite_adele_ring
                                      (ring_of_integers rational_field))) /\
      (!P. prime_ideal (ring_of_integers rational_field) P /\
           ~(P = {ring_0(ring_of_integers rational_field)})
           ==> finite_adele_valuation (ring_of_integers rational_field) P u =
               &0)
      ==> ring_sub (finite_adele_ring(ring_of_integers rational_field)) u
           (finite_adele_map (ring_of_integers rational_field,rational_field) I
             (&(num_of_int(rat_idele_unit_residue M
                            (ring_1(infinite_adele_ring rational_field),u)))))
          IN finite_adele_ideal_ball (ring_of_integers rational_field)
              (ideal_generated (ring_of_integers rational_field) {&M})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `u IN ring_carrier(finite_adele_ring (ring_of_integers
      rational_field))` ASSUME_TAC THENL
     [UNDISCH_TAC `u IN group_carrier(unit_group(finite_adele_ring
       (ring_of_integers rational_field)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime p /\ p divides M
          ==> &0 <= rat_idele_unit_residues M (ring_1(infinite_adele_ring
            rational_field),u) p /\ rat_idele_unit_residues M
              (ring_1(infinite_adele_ring rational_field),u) p < &(p EXP index
                p M) /\
              real_of_int(rat_idele_unit_residues M (ring_1(infinite_adele_ring
                rational_field),u) p) IN
              rat_idele_unit_padic_at p (ring_1(infinite_adele_ring
                rational_field),u) (index p M)`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
      BETA_TAC THEN
      SUBGOAL_THEN
       `?r. &0 <= r /\ r < &(p EXP index p M) /\
            real_of_int r IN rat_idele_unit_padic_at p
              (ring_1(infinite_adele_ring rational_field),u) (index p M)`
      (MP_TAC o SELECT_RULE) THENL
       [MATCH_MP_TAC RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS THEN ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `rat_idele_unit_residues M
      (ring_1(infinite_adele_ring rational_field),u)`] RAT_IDELE_CRT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    REWRITE_TAC[GSYM rat_idele_unit_residue] THEN
    ABBREV_TAC `m = rat_idele_unit_residue M (ring_1(infinite_adele_ring
      rational_field),u)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&(num_of_int m):real = real_of_int m` SUBST1_TAC THENL
     [MP_TAC(SPEC `m:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th])
        THEN
      REWRITE_TAC[REAL_OF_INT_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `rational_field`;
        `I:real->real`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; ring_homomorphism;
        SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      MESON_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
      X_GEN_TAC `q:real->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_ball_at THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_coset_rem THEN EXISTS_TAC `p:num` THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[rat_idele_unit_padic_at] THEN
        MP_TAC(SPECL
          [`u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
            `ideal_generated (ring_of_integers rational_field) {&p}`]
              RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REWRITE_TAC[RAT_IDELE_PRIME_IDEALS]
           THEN ASM_MESON_TAC[];
          SIMP_TAC[]];
        ASM_MESON_TAC[]]]);;
