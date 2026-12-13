(* ========================================================================= *)
(* Dirichlet characters as idele class characters of rational_field.         *)
(*                                                                           *)
(* For a Dirichlet character c mod N (100/dirichlet.ml), the idele           *)
(* character x |-> c(r)^-1, r the unit residue mod N of the idele x          *)
(* (FLT/ratidele.ml), admits the modulus (N) (FLT/heckechar.ml's             *)
(* hecke_admits_modulus). The local lemmas of the theorem are in proof       *)
(* order; lemma_numdiv and lemma_cong are the prime-power step (N divides    *)
(* n when every p^(index p N), p | N, does).                                 *)
(*                                                                           *)
(* Further theorems: DIRICHLET_IDELE_CHAR_FINITE_ORDER (C2),                 *)
(* HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS,                                *)
(* FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS and                    *)
(* FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR (C3-C5),                          *)
(* DIRICHLET_IDELE_CHAR_LOCAL_CONDUCTOR (C6) and                             *)
(* DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR (C7).                   *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

(* The interface at load time; the last line of the file restores it.        *)
let dirichletidele_iface0 = !the_interface;;

(* The work needs load first; 100/dirichlet.ml (which sets the complex       *)
(* priority) loads last, under prioritize_real, the_interface restored.      *)
needs "FLT/ratidele.ml";;
needs "FLT/heckechar.ml";;
needs "FLT/cft_descent.ml";;
let dirichletidele_saved_interface = !the_interface;;
prioritize_real();;
needs "100/dirichlet.ml";;
the_interface := dirichletidele_saved_interface;;

prioritize_real();;

(* D1 dirichlet_idele_char.                                                  *)
let dirichlet_idele_char = new_definition
 `dirichlet_idele_char (N:num) (c:num->complex)
    (x:((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
        complex_inv(c(num_of_int(rat_idele_unit_residue N x rem (&N:int))))`;;

(* H1 DIRICHLET_IDELE_CHAR_EQ_1: the character is 1 at an idele whose        *)
(* unit residue is 1 mod N.                                                  *)
let DIRICHLET_IDELE_CHAR_EQ_1 = prove
 (`!N (c:num->complex)
   (x:((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
        ~(N = 0) /\ dirichlet_character N c /\
        (rat_idele_unit_residue N x == (&1:int)) (mod (&N:int))
        ==> dirichlet_idele_char N c x = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_idele_char] THEN
  SUBGOAL_THEN `(c:num->complex)(num_of_int(rat_idele_unit_residue N x rem
                   (&N:int))) = Cx(&1)` SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[COMPLEX_INV_1]] THEN
  TRANS_TAC EQ_TRANS `(c:num->complex) 1` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[num_congruent] THEN
  SUBGOAL_THEN `&0 <= rat_idele_unit_residue N x rem (&N:int)` ASSUME_TAC
  THENL [MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
         ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_CONG_LREM]);;

(* C2 DIRICHLET_IDELE_CHAR_FINITE_ORDER: the character is a Hecke character  *)
(* (multiplicative, 1 on the principal ideles, continuous since its kernel   *)
(* is open: it contains a box neighbourhood of 1) of finite order phi(N).    *)
(* The local lemmas are in proof order; five of them (lemma_index_val,       *)
(* lemma_padic_one, lemma_residues_one, lemma_numdiv, lemma_cong) are copies *)
(* of local lemmas of C1.                                                    *)
(* The block also exports, statements unchanged, its local lemmas             *)
(* lemma_residue_mul as RAT_IDELE_UNIT_RESIDUE_MUL, lemma_cong_crt as         *)
(* INT_CONG_PRIME_POWERS, lemma_coord_mul as RAT_IDELE_ARCH_COORD_MUL,        *)
(* lemma_coset_int as RAT_IDEAL_POW_COSET_INT, lemma_fin_ops_at as            *)
(* FINITE_ADELE_RING_MUL_INV_AT, lemma_fract_inj as                           *)
(* RING_FRACTIONATE_REGULAR_INJ, lemma_im0 as INFINITE_ADELE_IM_CX_EMBEDDING, *)
(* lemma_residue_eq as RAT_IDELE_UNIT_RESIDUE_EQ, lemma_residue_one as        *)
(* RAT_IDELE_UNIT_RESIDUE_ONE, lemma_residue_rem as                           *)
(* RAT_IDELE_UNIT_RESIDUE_REM, lemma_rho_pos as                               *)
(* RAT_IDELE_ARCH_SIGN_NORMALIZER_POS, lemma_val_rho as                       *)
(* RAT_IDELE_NORMALIZER_VALUATION.                                            *)
let [DIRICHLET_IDELE_CHAR_FINITE_ORDER; RAT_IDELE_UNIT_RESIDUE_MUL;
     INT_CONG_PRIME_POWERS; RAT_IDELE_ARCH_COORD_MUL; RAT_IDEAL_POW_COSET_INT;
     FINITE_ADELE_RING_MUL_INV_AT; RING_FRACTIONATE_REGULAR_INJ;
     INFINITE_ADELE_IM_CX_EMBEDDING; RAT_IDELE_UNIT_RESIDUE_EQ;
     RAT_IDELE_UNIT_RESIDUE_ONE; RAT_IDELE_UNIT_RESIDUE_REM;
     RAT_IDELE_ARCH_SIGN_NORMALIZER_POS; RAT_IDELE_NORMALIZER_VALUATION] =
  let lemma_im0 = prove
   (`!z:(real->complex)->complex.
          z IN ring_carrier(infinite_adele_ring rational_field)
          ==> Im(z (RESTRICTION (ring_carrier rational_field) Cx)) = &0`,
    GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier rational_field) Cx`
      o CONJUNCT2) THEN
    REWRITE_TAC[RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier rational_field)
       (cnj o RESTRICTION (ring_carrier rational_field) Cx) =
      RESTRICTION (ring_carrier rational_field) Cx`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN MESON_TAC[CNJ_CX];
      DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[GSYM REAL_CNJ; real]]) in
  let lemma_coord_mul = prove
   (`!x y:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       x IN ring_carrier(adele_ring rational_field) /\
       y IN ring_carrier(adele_ring rational_field)
       ==> rat_idele_arch_coord (ring_mul (adele_ring rational_field) x y) =
           rat_idele_arch_coord x * rat_idele_arch_coord y`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(real->complex)->complex`;
      `b:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `c:(real->complex)->complex`;
      `d:(real->bool)->(num->real->bool)#(num->real->bool)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `a:(real->complex)->complex` lemma_im0) THEN
    MP_TAC(SPEC `c:(real->complex)->complex` lemma_im0) THEN
    ASM_REWRITE_TAC[rat_idele_arch_coord; INFINITE_ADELE_RING; RESTRICTION;
                    RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
    REWRITE_TAC[complex_mul; RE] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO]) in
  let lemma_sign_mul = prove
   (`!x y:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ring_unit (adele_ring rational_field) x /\
       ring_unit (adele_ring rational_field) y
       ==> rat_idele_arch_sign (ring_mul (adele_ring rational_field) x y) =
           rat_idele_arch_sign x * rat_idele_arch_sign y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) x
        ==> ~(rat_idele_arch_coord x = &0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
                  RING_UNIT_INFINITE_ADELE_RING] THEN
      MAP_EVERY X_GEN_TAC
       [`a:(real->complex)->complex`;
        `b:(real->bool)->(num->real->bool)#(num->real->bool)->bool`] THEN
      REWRITE_TAC[rat_idele_arch_coord] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP lemma_im0) THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `RESTRICTION (ring_carrier rational_field) Cx`) THEN
      REWRITE_TAC[RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; COMPLEX_EQ; RE_CX;
                  IM_CX] THEN
      CONV_TAC TAUT;
      ALL_TAC] THEN
    REWRITE_TAC[rat_idele_arch_sign] THEN
    MP_TAC(ISPECL
     [`x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
      `y:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
     lemma_coord_mul) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC]
    THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `y:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`) THEN
    ASM_REWRITE_TAC[REAL_MUL_POS_LT] THEN REPEAT DISCH_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC) in
  let lemma_char = prove
   (`!p. prime p
         ==> ring_char(quotient_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field)
                 {&p:real})) = p`,
    (* Library/rational_field.ml *)
    ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR) in
  let lemma_val_char = prove
   (`!P Q. prime_ideal (ring_of_integers rational_field) P /\
           ~(P = {ring_0(ring_of_integers rational_field)}) /\
           prime_ideal (ring_of_integers rational_field) Q /\
           ~(Q = {ring_0(ring_of_integers rational_field)})
           ==> dedekind_valuation (ring_of_integers rational_field,
               rational_field)
                 I P (&(ring_char(quotient_ring
                         (ring_of_integers rational_field) Q))) =
               if Q = P then &1 else &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?q. prime q /\
                      Q = ideal_generated (ring_of_integers rational_field)
                            {&q:real}`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_char(quotient_ring (ring_of_integers rational_field) Q) = q`
    SUBST1_TAC THENL [ASM_MESON_TAC[lemma_char]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`; `&q:real`]
                  DEDEKIND_VALUATION_IMAGE) THEN
    REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
                      RAT_IDELE_ADIC_OPS; REAL_OF_NUM_EQ] THEN
      ASM_SMT_TAC[field_of_fractions; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                    PRIME_IMP_NZ];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (ring_of_integers rational_field) {&q:real} = Q`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                   `Q:real->bool`] IDEAL_VALUATION_PRIME) THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  let lemma_val_zpow = prove
   (`!P t (n:int).
       prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0(ring_of_integers rational_field)}) /\
       rational t /\ ~(t = &0)
       ==> dedekind_valuation (ring_of_integers rational_field,rational_field)
             I P (t zpow n) =
           n * dedekind_valuation
                 (ring_of_integers rational_field,rational_field) I P t`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m. dedekind_valuation (ring_of_integers rational_field,rational_field)
            I P (t pow m) =
          &m * dedekind_valuation
                 (ring_of_integers rational_field,rational_field) I P t`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`; `t:real`; `m:num`]
                    DEDEKIND_VALUATION_POW) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_OPS;
                      RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[real_zpow] THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`;
                   `(t:real) pow num_of_int(--(n:int))`] DEDEKIND_VALUATION_INV)
                       THEN
    ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES;
                 IN_ELIM_THM; RATIONAL_CLOSED; REAL_POW_EQ_0] THEN
    SUBGOAL_THEN `ring_inv rational_field (t pow num_of_int(--n)) =
                  inv(t pow num_of_int(--n))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `~(&0 <= n:int) ==> &0 <= --n`]
    THEN INT_ARITH_TAC) in
  let lemma_val_product = prove
   (`!P (s:(real->bool)->bool) (f:(real->bool)->real).
       prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0(ring_of_integers rational_field)}) /\
       FINITE s /\ (!i. i IN s ==> rational(f i) /\ ~(f i = &0))
       ==> rational(product s f) /\ ~(product s f = &0) /\
           dedekind_valuation (ring_of_integers rational_field,rational_field)
             I P (product s f) =
           isum s (\i. dedekind_valuation
                        (ring_of_integers rational_field,rational_field)
                        I P (f i))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN REWRITE_TAC[IMP_CONJ] THEN
    SPEC_TAC(`s:(real->bool)->bool`,`s:(real->bool)->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[PRODUCT_CLAUSES; ISUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RATIONAL_CLOSED; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`] DEDEKIND_VALUATION_1) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
      SMT_TAC[field_of_fractions; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:real->bool`; `t:(real->bool)->bool`] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`; `(f:(real->bool)->real) a`;
                   `product t (f:(real->bool)->real)`]
                  DEDEKIND_VALUATION_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE;
        RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES;
                 RATIONAL_FIELD_OPS; IN_ELIM_THM]) in
  let lemma_char_factor = prove
   (`!Q (n:int).
       prime_ideal (ring_of_integers rational_field) Q /\
       ~(Q = {ring_0(ring_of_integers rational_field)})
       ==> rational(&(ring_char(quotient_ring
                      (ring_of_integers rational_field) Q)) zpow n) /\
           ~(&(ring_char(quotient_ring
                  (ring_of_integers rational_field) Q)) zpow n = &0)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THEN ASM_SIMP_TAC[lemma_char; REAL_ZPOW_EQ_0; REAL_OF_NUM_EQ; PRIME_IMP_NZ]
    THEN REWRITE_TAC[real_zpow] THEN COND_CASES_TAC THEN
    SIMP_TAC[RATIONAL_CLOSED]) in
  let lemma_val_rho = prove
   (`!x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool) P.
       ring_unit (adele_ring rational_field) x /\
       prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0(ring_of_integers rational_field)})
       ==> rational(rat_idele_normalizer x) /\
           ~(rat_idele_normalizer x = &0) /\
           dedekind_valuation (ring_of_integers rational_field,rational_field)
             I P (rat_idele_normalizer x) =
           finite_adele_valuation (ring_of_integers rational_field) P (SND x)`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(real->complex)->complex`;
      `b:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `P:real->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[rat_idele_normalizer; SND] THEN
    MP_TAC(ISPECL
     [`P:real->bool`;
      `{P | prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)}) /\
            ~(finite_adele_valuation (ring_of_integers rational_field) P
               (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool) =
              &0)}`;
      `\P. &(ring_char(quotient_ring (ring_of_integers rational_field) P)) zpow
           finite_adele_valuation (ring_of_integers rational_field) P
            (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
     lemma_val_product) THEN
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE; IN_ELIM_THM; lemma_char_factor;
                 RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `isum {P | prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)}) /\
                ~(finite_adele_valuation (ring_of_integers rational_field) P
                   (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool) =
                  &0)}
       (\Q. dedekind_valuation (ring_of_integers rational_field,rational_field)
              I P (&(ring_char(quotient_ring
                       (ring_of_integers rational_field) Q)) zpow
                   finite_adele_valuation (ring_of_integers rational_field) Q
                       b)) =
      finite_adele_valuation (ring_of_integers rational_field) P b`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `isum {P | prime_ideal (ring_of_integers rational_field) P /\
                  ~(P = {ring_0(ring_of_integers rational_field)}) /\
                  ~(finite_adele_valuation (ring_of_integers rational_field) P
                     (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
                         =
                    &0)}
         (\Q. if Q = P
              then finite_adele_valuation (ring_of_integers rational_field) P b
              else &0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
        X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
        MP_TAC(SPECL [`P:real->bool`; `Q:real->bool`] lemma_val_char) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `~(ring_char(quotient_ring (ring_of_integers rational_field) Q) = 0)`
        ASSUME_TAC THENL
         [MP_TAC(SPEC `Q:real->bool` RAT_IDELE_PRIME_IDEALS) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          ASM_SIMP_TAC[lemma_char; PRIME_IMP_NZ];
          ALL_TAC] THEN
        ASM_SIMP_TAC[lemma_val_zpow; RATIONAL_NUM; REAL_OF_NUM_EQ] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO];
        REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. rational y /\ ~(y = &0)
          ==> rational(--y) /\ ~(--y = &0) /\
              dedekind_valuation (ring_of_integers rational_field,
                  rational_field)
                I P (--y) =
              dedekind_valuation (ring_of_integers rational_field,
                  rational_field)
                I P y`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_NEG_EQ_0]
         THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`; `y:real`]
                    DEDEKIND_VALUATION_NEG) THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [MESON_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; field_of_fractions;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[rat_idele_arch_sign] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_LNEG]) in
  let lemma_val_integer = prove
   (`!x. rational x /\ ~(x = &0) /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)})
              ==> &0 <= dedekind_valuation
                          (ring_of_integers rational_field,rational_field)
                          I P x)
         ==> integer x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`] RING_OF_S_INTEGERS_EMPTY) THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; IMAGE_I] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real` o MATCH_MP
     (SET_RULE `(s:real->bool) = t ==> !x. x IN s ==> x IN t`)) THEN
    REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ring_of_s_integers] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN
    THEN ASM_REWRITE_TAC[IN_ELIM_THM; RATIONAL_FIELD_CLAUSES; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]) in
  let lemma_rat_eq = prove
   (`!s t. rational s /\ ~(s = &0) /\ rational t /\ ~(t = &0) /\
           (&0 < s <=> &0 < t) /\
           (!P. prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)})
                ==> dedekind_valuation
                      (ring_of_integers rational_field,rational_field) I P s =
                    dedekind_valuation
                      (ring_of_integers rational_field,rational_field) I P t)
           ==> s = t`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y. rational x /\ ~(x = &0) /\ rational y /\ ~(y = &0) /\
            (!P. prime_ideal (ring_of_integers rational_field) P /\
                 ~(P = {ring_0(ring_of_integers rational_field)})
                 ==> dedekind_valuation
                       (ring_of_integers rational_field,rational_field) I P x =
                     dedekind_valuation
                       (ring_of_integers rational_field,rational_field) I P y)
            ==> &1 <= abs(x / y)`
    (fun th -> MP_TAC(SPECL [`s:real`; `t:real`] th) THEN
               MP_TAC(SPECL [`t:real`; `s:real`] th)) THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
      ASM_REWRITE_TAC[REAL_DIV_EQ_0] THEN MATCH_MP_TAC lemma_val_integer THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_DIV_EQ_0; real_div] THEN
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`; `x:real`; `inv y:real`]
                    DEDEKIND_VALUATION_MUL) THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`; `y:real`]
                    DEDEKIND_VALUATION_INV) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES;
                   RATIONAL_FIELD_OPS; IN_ELIM_THM; RATIONAL_CLOSED;
                   REAL_INV_EQ_0] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_RDIV_EQ; GSYM REAL_ABS_NZ] THEN
    ASM_REAL_ARITH_TAC) in
  let lemma_rho_pos = prove
   (`!x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ring_unit (adele_ring rational_field) x
       ==> &0 < rat_idele_arch_sign x * rat_idele_normalizer x`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(real->complex)->complex`;
      `b:(real->bool)->(num->real->bool)#(num->real->bool)->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[rat_idele_normalizer; SND] THEN
    MP_TAC(ISPECL
     [`\P. &(ring_char(quotient_ring (ring_of_integers rational_field) P)) zpow
           finite_adele_valuation (ring_of_integers rational_field) P
            (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
      `{P | prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)}) /\
            ~(finite_adele_valuation (ring_of_integers rational_field) P
               (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool) =
              &0)}`]
     PRODUCT_POS_LT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE;
                   RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
      MP_TAC(SPEC `Q:real->bool` RAT_IDELE_PRIME_IDEALS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[lemma_char] THEN
      REWRITE_TAC[real_zpow] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; LT_NZ;
                   PRIME_IMP_NZ];
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LT_MUL
    THEN ASM_REWRITE_TAC[rat_idele_arch_sign] THEN COND_CASES_TAC THEN
    REAL_ARITH_TAC) in
  let lemma_rho_mul = prove
   (`!x y:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ring_unit (adele_ring rational_field) x /\
       ring_unit (adele_ring rational_field) y
       ==> rat_idele_normalizer (ring_mul (adele_ring rational_field) x y) =
           rat_idele_normalizer x * rat_idele_normalizer y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring rational_field)
                    (ring_mul (adele_ring rational_field) x y)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) z
        ==> rational(rat_idele_normalizer z) /\
            ~(rat_idele_normalizer z = &0) /\
            ring_unit (finite_adele_ring(ring_of_integers rational_field))
              (SND z)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`z:((real->complex)->complex)#
                        ((real->bool)->(num->real->bool)#(num->real->bool)->
                            bool)`;
                     `ideal_generated (ring_of_integers rational_field)
                        {&2:real}`]
                    lemma_val_rho) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN MESON_TAC[PRIME_2];
        SIMP_TAC[]] THEN
      UNDISCH_TAC `ring_unit (adele_ring rational_field)
        (z:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))` THEN
      SPEC_TAC(`z:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`,
               `z:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC lemma_rat_eq THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`x:((real->complex)->complex)#
                       ((real->bool)->(num->real->bool)#(num->real->bool)->
                           bool)`;
                    `y:((real->complex)->complex)#
                       ((real->bool)->(num->real->bool)#(num->real->bool)->
                           bool)`]
                   lemma_sign_mul) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPEC `x:((real->complex)->complex)#
                     ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
                  lemma_rho_pos) THEN
      MP_TAC(SPEC `y:((real->complex)->complex)#
                     ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
                  lemma_rho_pos) THEN
      MP_TAC(SPEC `ring_mul (adele_ring rational_field) x y`
                  lemma_rho_pos) THEN
      ASM_REWRITE_TAC[REAL_MUL_POS_LT] THEN
      SUBGOAL_THEN
       `!z:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
          rat_idele_arch_sign z = &1 \/ rat_idele_arch_sign z = -- &1`
      ASSUME_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[rat_idele_arch_sign] THEN COND_CASES_TAC THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> MAP_EVERY
        (fun t -> DISJ_CASES_THEN SUBST1_TAC (SPEC t th))
        [`x:((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
         `y:((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `finite_adele_valuation (ring_of_integers rational_field) P
        (SND(x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))) +
      finite_adele_valuation (ring_of_integers rational_field) P
        (SND(y:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[lemma_val_rho] THEN
      SUBGOAL_THEN
       `!u v:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
          SND(ring_mul (adele_ring rational_field) u v) =
          ring_mul (finite_adele_ring(ring_of_integers rational_field))
                   (SND u) (SND v)` (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING] THEN
        CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC `x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool)` th) THEN
        MP_TAC(SPEC `y:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool)` th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_UNIT_IN_CARRIER]
      THEN CONJ_TAC THEN MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
      ASM_REWRITE_TAC[ETA_AX; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`; `rat_idele_normalizer x`;
                     `rat_idele_normalizer y`] DEDEKIND_VALUATION_MUL) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES;
                   IN_ELIM_THM; lemma_val_rho]]) in
  let lemma_rho_principal = prove
   (`!q. rational q /\ ~(q = &0)
         ==> rat_idele_normalizer (adele_map rational_field q) = q`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring rational_field) (adele_map rational_field q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `rational_field` THEN
      SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_ADELE_MAP;
               NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
               FIELD_RATIONAL_FIELD] THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`adele_map rational_field q`;
                   `ideal_generated (ring_of_integers rational_field)
                      {&2:real}`] lemma_val_rho) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN MESON_TAC[PRIME_2];
      STRIP_TAC] THEN
    SUBGOAL_THEN `rat_idele_arch_coord (adele_map rational_field q) = q`
    ASSUME_TAC THENL
     [REWRITE_TAC[rat_idele_arch_coord; adele_map; infinite_adele_map;
                  RESTRICTION; RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RE_CX];
      ALL_TAC] THEN
    MATCH_MP_TAC lemma_rat_eq THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `adele_map rational_field q` lemma_rho_pos) THEN
      ASM_REWRITE_TAC[rat_idele_arch_sign] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[lemma_val_rho] THEN REWRITE_TAC[adele_map] THEN
      MATCH_MP_TAC FINITE_ADELE_VALUATION_MAP THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                      RATIONAL_FIELD_CLAUSES; IN_ELIM_THM]]) in
  let lemma_residue_eq = prove
   (`!N x y:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> rat_idele_unit_at P x = rat_idele_unit_at P y)
       ==> rat_idele_unit_residue N x = rat_idele_unit_residue N y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `rat_idele_unit_residues N x = rat_idele_unit_residues N y`
     (fun th -> REWRITE_TAC[rat_idele_unit_residue; th]) THEN
    REWRITE_TAC[rat_idele_unit_residues; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM]
    THEN X_GEN_TAC `p:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `rat_idele_unit_at (ideal_generated (ring_of_integers rational_field)
                           {&p}) x =
      rat_idele_unit_at (ideal_generated (ring_of_integers rational_field)
                           {&p}) y`
     (fun th -> REWRITE_TAC[rat_idele_unit_padic_at; rat_idele_unit_int_at; th])
    THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RAT_IDELE_PRIME_IDEALS]
        THEN
    ASM_MESON_TAC[]) in
  let lemma_fin_ops_at = prove
   (`!(r:A ring) a b P.
       prime_ideal r P /\ ~(P = {ring_0 r})
       ==> ring_mul (finite_adele_ring r) a b P =
           ring_mul (fraction_ring(adic_completion_ring r P)) (a P) (b P) /\
           (ring_unit (finite_adele_ring r) a
            ==> ring_inv (finite_adele_ring r) a P =
                ring_inv (fraction_ring(adic_completion_ring r P)) (a P))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c d. ring_mul (finite_adele_ring(r:A ring)) c d (P:A->bool) =
            ring_mul (fraction_ring(adic_completion_ring r P)) (c P) (d P)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
      ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`finite_adele_ring(r:A ring)`;
                   `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
                  RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
    ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier(finite_adele_ring(r:A ring))
          ==> z (P:A->bool) IN ring_carrier(fraction_ring(adic_completion_ring r
              P))`
     (fun th -> ASM_MESON_TAC[th; RING_INV; RING_UNIT_IN_CARRIER]) THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    ASM_SMT_TAC[]) in
  let lemma_unit_part = prove
   (`!x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ring_unit (adele_ring rational_field) x
       ==> ?u. u IN ring_carrier(finite_adele_ring(ring_of_integers
           rational_field)) /\
               (!P. prime_ideal (ring_of_integers rational_field) P /\
                    ~(P = {ring_0(ring_of_integers rational_field)})
                    ==> finite_adele_valuation (ring_of_integers rational_field)
                          P u = &0) /\
               (!P. prime_ideal (ring_of_integers rational_field) P /\
                    ~(P = {ring_0(ring_of_integers rational_field)})
                    ==> rat_idele_unit_at P x = u P)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) z ==> ring_unit
            (finite_adele_ring(ring_of_integers rational_field)) (SND z)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                   `ideal_generated (ring_of_integers rational_field)
                      {&2:real}`] lemma_val_rho) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN MESON_TAC[PRIME_2];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
           (rat_idele_normalizer(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_unit (adele_ring rational_field)
          (adele_map rational_field (rat_idele_normalizer(x:((real->complex)->
              complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))))`
      MP_TAC THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `rational_field` THEN
        SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP;
                     NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                 FIELD_UNIT; FIELD_RATIONAL_FIELD] THEN
        ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
        DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[adele_map]];
      ALL_TAC] THEN
    ABBREV_TAC
     `d = finite_adele_map (ring_of_integers rational_field,rational_field) I
            (rat_idele_normalizer(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))` THEN
    SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (SND(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))`
              ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers rational_field))
        (SND(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))) (ring_inv
              (finite_adele_ring(ring_of_integers rational_field)) d)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER];
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                     `SND(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`; `ring_inv
              (finite_adele_ring(ring_of_integers rational_field)) d`]
                    FINITE_ADELE_VALUATION_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_UNIT_IN_CARRIER;
                     RING_INV] THEN
        CONJ_TAC THEN MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
        ASM_SIMP_TAC[ETA_AX; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                     RING_UNIT_INV];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                     `d:(real->bool)->(num->real->bool)#(num->real->bool)->
                         bool`]
                    FINITE_ADELE_VALUATION_INV) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "d" THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`;
                     `rat_idele_normalizer(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`]
                    FINITE_ADELE_VALUATION_MAP) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES;
                   IN_ELIM_THM; lemma_val_rho] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[lemma_fin_ops_at; rat_idele_unit_at; ring_div]]) in
  let lemma_fin_unit_at = prove
   (`!(r:A ring) a P.
       ring_unit (finite_adele_ring r) a /\
       prime_ideal r P /\ ~(P = {ring_0 r})
       ==> ring_unit (fraction_ring(adic_completion_ring r P)) (a P)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier(finite_adele_ring(r:A ring))
          ==> z (P:A->bool) IN
              ring_carrier(fraction_ring(adic_completion_ring r P))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `a:(A->bool)->(num->A->bool)#(num->A->bool)->
        bool`;
                   `ring_inv (finite_adele_ring r)
                      (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                   `P:A->bool`] lemma_fin_ops_at) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    EXISTS_TAC `ring_inv (finite_adele_ring r)
       (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (P:A->bool)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC
        `ring_inv (finite_adele_ring r)
           (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul (finite_adele_ring (r:A ring)) a
        (ring_inv (finite_adele_ring r) a) (P:A->bool) =
      ring_mul (fraction_ring (adic_completion_ring r P)) (a P)
        (ring_inv (finite_adele_ring r) a P)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_MUL_RINV] THEN
    ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]) in
  let lemma_unit_at_principal = prove
   (`!q P. rational q /\ ~(q = &0) /\
           prime_ideal (ring_of_integers rational_field) P /\
           ~(P = {ring_0(ring_of_integers rational_field)})
           ==> rat_idele_unit_at P (adele_map rational_field q) =
               ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers rational_field) P))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[rat_idele_unit_at; lemma_rho_principal] THEN
    REWRITE_TAC[adele_map; SND; ring_div] THEN
    MATCH_MP_TAC RING_MUL_RINV THEN
    MATCH_MP_TAC lemma_fin_unit_at THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`] GROUP_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                 IN_ELIM_THM]) in
  let lemma_index_val = prove
   (`!N p. ~(N = 0) /\ prime p /\ p divides N
        ==> index p N <= ideal_valuation (ring_of_integers rational_field)
              (ideal_generated (ring_of_integers rational_field) {&p:real})
              (ideal_generated (ring_of_integers rational_field) {&N:real})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p:real}) /\
      ~(ideal_generated (ring_of_integers rational_field) {&p:real} =
        {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`;
                   `ideal_generated (ring_of_integers rational_field)
                     {&p:real}`;
                   `&N:real`; `index p N`] DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                        RAT_IDELE_ADIC_OPS;
                      INTEGER_CLOSED; REAL_OF_NUM_EQ];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[RAT_IDELE_ADIC_OPS] THEN
    SIMP_TAC[IDEAL_GENERATED_SING; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides; RAT_IDELE_ADIC_OPS;
                RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
    SIMP_TAC[INTEGER_CLOSED] THEN
    MP_TAC(SPECL [`N:num`; `p:num`; `index p N`] PRIMEPOW_DIVIDES_INDEX) THEN
    ASM_REWRITE_TAC[LE_REFL; divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN EXISTS_TAC `&d:real` THEN
    REWRITE_TAC[INTEGER_CLOSED; REAL_OF_NUM_POW; REAL_OF_NUM_MUL;
                REAL_OF_NUM_EQ] THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let lemma_padic_one = prove
   (`!N (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p.
       ~(N = 0) /\ prime p /\ p divides N /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P v =
                &0) /\
       (v (ideal_generated (ring_of_integers rational_field) {&p}) =
        ring_1(fraction_ring(adic_completion_ring (ring_of_integers
          rational_field)
                              (ideal_generated (ring_of_integers rational_field)
                                {&p}))) \/
        &(index p N) <=
        finite_adele_valuation (ring_of_integers rational_field)
         (ideal_generated (ring_of_integers rational_field) {&p})
         (ring_sub (finite_adele_ring (ring_of_integers rational_field)) v
                   (ring_1(finite_adele_ring (ring_of_integers
                     rational_field)))))
       ==> real_of_int(&1) IN
           rat_idele_unit_padic_at p (ring_1(infinite_adele_ring
             rational_field),v)
            (index p N)`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p:real}) /\
      ~(ideal_generated (ring_of_integers rational_field) {&p:real} =
        {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(v:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
      (ideal_generated (ring_of_integers rational_field) {&p}) IN
      higher_units_at (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p}) (index p N)`
    MP_TAC THENL
     [ASM_SIMP_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION;
                   RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
      REWRITE_TAC[higher_units_at; IN_IMAGE; principal_units; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:num->real->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
                   `ideal_generated (ring_of_integers rational_field)
                     {&p:real}`]
      RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `rat_idele_unit_int_at
       (ideal_generated (ring_of_integers rational_field) {&p})
       (ring_1(infinite_adele_ring rational_field),
        (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) = z`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `adic_completion_ring (ring_of_integers rational_field)
                     (ideal_generated (ring_of_integers rational_field) {&p})`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ASM_REWRITE_TAC[rat_idele_unit_padic_at]] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`;
                   `ideal_generated (ring_of_integers rational_field)
                     {&p:real}`;
                   `index p N`] ADIC_COMPLETION_IDEAL_POW_SUBSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_sub (adic_completion_ring (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field) {&p}))
       z (ring_1(adic_completion_ring (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field)
                   {&p})))`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`;
                   `ideal_generated (ring_of_integers rational_field)
                     {&p:real}`;
                   `index p N`]
                     RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`z:num->real->bool`;
       `ring_1(adic_completion_ring (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field) {&p}))`]
        (MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
      MP_TAC(CONJUNCT1(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
        th))) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_1] THEN
    DISCH_THEN(MP_TAC o SPEC `z:num->real->bool`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:num->real->bool) (index p N) =
      ring_1(quotient_ring (ring_of_integers rational_field)
              (ideal_pow (ring_of_integers rational_field)
                (ideal_generated (ring_of_integers rational_field) {&p})
                (index p N)))`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`quotient_ring (ring_of_integers rational_field)
          (ideal_pow (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p:real})
            (index p N))`;
        `(z:num->real->bool) (index p N)`;
        `ring_1(quotient_ring (ring_of_integers rational_field)
          (ideal_pow (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p:real})
            (index p N)))`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW;
               RING_IDEAL_IDEAL_GENERATED] THEN
      ASM_SMT_TAC[];
      SIMP_TAC[QUOTIENT_RING_1; RING_IDEAL_IDEAL_POW;
               RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RAT_IDELE_ADIC_OPS;
        int_of_num_th] THEN
      MATCH_MP_TAC IN_RING_COSET_SELF THEN
      SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IDEAL_GENERATED;
               RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED]]) in
  let lemma_residues_one = prove
   (`!N (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p.
       ~(N = 0) /\ prime p /\ p divides N /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P v =
                &0) /\
       (v (ideal_generated (ring_of_integers rational_field) {&p}) =
        ring_1(fraction_ring(adic_completion_ring (ring_of_integers
          rational_field)
                              (ideal_generated (ring_of_integers rational_field)
                                {&p}))) \/
        &(index p N) <=
        finite_adele_valuation (ring_of_integers rational_field)
         (ideal_generated (ring_of_integers rational_field) {&p})
         (ring_sub (finite_adele_ring (ring_of_integers rational_field)) v
                   (ring_1(finite_adele_ring (ring_of_integers
                     rational_field)))))
       ==> rat_idele_unit_residues N
            (ring_1(infinite_adele_ring rational_field),v) p = &1`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP lemma_padic_one th)
      THEN MP_TAC th) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `1 < p EXP index p N` ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `p:num`; `1`] PRIMEPOW_DIVIDES_INDEX) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
      ASM_SIMP_TAC[EXP_1; ARITH_RULE `2 <= p ==> ~(p = 1)`] THEN DISCH_TAC THEN
      TRANS_TAC LTE_TRANS `p EXP 1` THEN
      ASM_SIMP_TAC[LE_EXP; EXP_1; PRIME_IMP_NZ;
        ARITH_RULE `2 <= p ==> 1 < p /\ ~(p = 1)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`;
      `(ideal_generated (ring_of_integers rational_field) {&p:real})`;
      `(rat_idele_unit_padic_at p (ring_1(infinite_adele_ring
      rational_field),v))`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; rat_idele_unit_padic_at] THEN
      MP_TAC(ISPECL
        [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
                     `(ideal_generated (ring_of_integers rational_field)
                       {&p:real})`] RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `index p N` o
                 CONJUNCT1)] THEN
    REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `m:int` THEN BETA_TAC THEN EQ_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[INT_OF_NUM_LT;
       INT_POS] THEN
      ASM_MESON_TAC[]] THEN
    STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
    EXISTS_TAC `&(p EXP index p N):int` THEN CONJ_TAC THENL
     [UNDISCH_TAC `1 < p EXP index p N`
       THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT]) THEN
    SUBGOAL_THEN
      `ring_coset (ring_of_integers rational_field) (ideal_pow (ring_of_integers
      rational_field) (ideal_generated (ring_of_integers rational_field)
      {&p:real}) (index p N)) (real_of_int m) =
                  ring_coset (ring_of_integers rational_field) (ideal_pow
                    (ring_of_integers rational_field) (ideal_generated
                    (ring_of_integers rational_field) {&p:real}) (index p N))
                    (real_of_int(&1))` MP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_coset (ring_of_integers rational_field) (ideal_pow
       (ring_of_integers rational_field) (ideal_generated (ring_of_integers
       rational_field) {&p:real}) (index p N)) a` THEN
      CONJ_TAC THEN ASM_SMT_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW;
        INTEGER_REAL_OF_INT; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW;
                 RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                   INTEGER_REAL_OF_INT] THEN
    SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[RAT_IDELE_ADIC_OPS] THEN
    SIMP_TAC[IDEAL_GENERATED_SING; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides; RAT_IDELE_ADIC_OPS;
                RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
    SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[int_congruent] THEN EXISTS_TAC `int_of_real x` THEN
    ASM_SIMP_TAC[int_eq; int_sub_th; int_mul_th; int_of_num_th;
                 REAL_OF_INT_OF_REAL; REAL_OF_NUM_POW]) in
  let lemma_numdiv = prove
   (`!N n. ~(N = 0) /\
           (!p. prime p /\ p divides N ==> p EXP index p N divides n)
           ==> N divides n`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[DIVIDES_INDEX] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:num) divides (N:num)` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN ASM_MESON_TAC[PRIME_1];
      ASM_MESON_TAC[INDEX_ZERO; LE_0]]) in
  let lemma_cong = prove
   (`!N (r:int). ~(N = 0) /\
           (!p. prime p /\ p divides N ==> r rem &(p EXP index p N) = &1)
           ==> (r == &1) (mod &N)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `N divides num_of_int(abs(r - &1:int))` MP_TAC THENL
     [MATCH_MP_TAC lemma_numdiv THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      REWRITE_TAC[num_divides] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS] THEN
      MP_TAC(SPECL [`r:int`; `r:int`; `&(p EXP index p N):int`]
                   INT_CONG_RREM) THEN
      ASM_SIMP_TAC[INTEGER_RULE `!x n:int. (x == x) (mod n)`] THEN
      REWRITE_TAC[int_congruent; int_divides] THEN MESON_TAC[];
      REWRITE_TAC[num_divides] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS] THEN
      REWRITE_TAC[int_congruent; int_divides] THEN MESON_TAC[]]) in
  let lemma_residue_one = prove
   (`!N. ~(N = 0)
         ==> (rat_idele_unit_residue N
                (ring_1(infinite_adele_ring rational_field),
             ring_1(finite_adele_ring(ring_of_integers rational_field))) == &1)
                 (mod &N)`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC lemma_cong THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!p. prime p /\ p divides N
          ==> rat_idele_unit_residues N
                (ring_1(infinite_adele_ring rational_field),
             ring_1(finite_adele_ring(ring_of_integers rational_field))) p =
                 (&1:int)`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_residues_one THEN ASM_REWRITE_TAC[RING_UNIT_1] THEN
      SUBGOAL_THEN
       `prime_ideal (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&(p:num)}) /\
        ~(ideal_generated (ring_of_integers rational_field) {&(p:num)} =
          {ring_0(ring_of_integers rational_field)})`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1;
                   RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      DISJ1_TAC THEN
      ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `rat_idele_unit_residues N
                (ring_1(infinite_adele_ring rational_field),
             ring_1(finite_adele_ring(ring_of_integers rational_field)))`]
                 RAT_IDELE_CRT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN
      REWRITE_TAC[ARITH_RULE `1 < q <=> ~(q = 0) /\ ~(q = 1)`; EXP_EQ_0;
                  EXP_EQ_1] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1; INDEX_EQ_0];
      DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
    REWRITE_TAC[GSYM rat_idele_unit_residue] THEN STRIP_TAC THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[]) in
  let lemma_residue_principal = prove
   (`!N q. ~(N = 0) /\ rational q /\ ~(q = &0)
           ==> (rat_idele_unit_residue N (adele_map rational_field q) == &1)
               (mod &N)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `rat_idele_unit_residue N (adele_map rational_field q) =
      rat_idele_unit_residue N
            (ring_1(infinite_adele_ring rational_field),
             ring_1(finite_adele_ring(ring_of_integers rational_field)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC lemma_residue_eq THEN X_GEN_TAC `P:real->bool` THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[lemma_unit_at_principal; RAT_IDELE_UNIT_AT_FINITE_UNIT;
                   RING_1; FINITE_ADELE_VALUATION_1;
                   RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
      ASM_SIMP_TAC[lemma_residue_one]]) in
  let lemma_fract_inj = prove
   (`!(r:A ring) a b.
       a IN ring_carrier r /\ b IN ring_carrier r /\
       ring_fractionate r {x | ring_regular r x} a =
       ring_fractionate r {x | ring_regular r x} b
       ==> a = b`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_sub r a b:A`] RING_FRACTIONATE_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_FRACTIONATE
             (ISPEC `r:A ring` RING_MULTSYS_REGULAR)) THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; fraction_ring]) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_FRACTIONATE
             (ISPEC `r:A ring` RING_MULTSYS_REGULAR)) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]) in
  let lemma_unit_int_mul = prove
   (`!(u:(real->bool)->(num->real->bool)#(num->real->bool)->bool) w P.
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
           ring_unit (finite_adele_ring(ring_of_integers rational_field)) w /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
           (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                &0) /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
           (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P w =
                &0) /\
       prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
           (ring_of_integers rational_field)})
       ==> rat_idele_unit_int_at P (ring_1(infinite_adele_ring rational_field),
           ring_mul (finite_adele_ring(ring_of_integers rational_field)) u w) =
           ring_mul (adic_completion_ring (ring_of_integers rational_field)
               (P:real->bool)) (rat_idele_unit_int_at P
                   (ring_1(infinite_adele_ring rational_field),u))
                       (rat_idele_unit_int_at P (ring_1(infinite_adele_ring
                           rational_field),w))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) Q
              (ring_mul (finite_adele_ring(ring_of_integers rational_field)) u
                  w) = &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MUL o
        lhand o snd) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_UNIT_IN_CARRIER;
                   FINITE_IDELE_COMPONENT_NONZERO; INT_ADD_LID; REAL_ADD_LID];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [t; `P:real->bool`]
                          RAT_IDELE_UNIT_INT_AT_FINITE_UNIT))
     [`u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `w:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `ring_mul (finite_adele_ring(ring_of_integers rational_field)) u w`] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC
      `adic_completion_ring (ring_of_integers rational_field) (P:real->bool)`
      lemma_fract_inj) THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_FRACTIONATE
             (ISPEC `(adic_completion_ring (ring_of_integers rational_field)
                 (P:real->bool))` RING_MULTSYS_REGULAR)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[lemma_fin_ops_at; fraction_ring]) in
  let lemma_coset_int = prove
   (`!p e m m'.
       prime p
       ==> (real_of_int m' IN
            ring_coset (ring_of_integers rational_field)
              (ideal_pow (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field) {&p}) e)
              (real_of_int m) <=>
            (m' == m) (mod &(p EXP e)))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW;
                 RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT]
                     THEN
    SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
             RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT;
             IN_ELIM_THM] THEN
    REWRITE_TAC[RAT_IDELE_ADIC_OPS] THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[ring_divides; RAT_IDELE_ADIC_OPS;
                RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT]
                    THEN
    SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
    REWRITE_TAC[int_congruent] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `int_of_real t` THEN ONCE_REWRITE_TAC[int_eq] THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
      ASM_SIMP_TAC[REAL_OF_INT_OF_REAL; REAL_OF_NUM_POW];
      DISCH_THEN(X_CHOOSE_THEN `d:int` MP_TAC) THEN
      DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_OF_NUM_POW] THEN
      DISCH_TAC THEN EXISTS_TAC `real_of_int d` THEN
      ASM_REWRITE_TAC[INTEGER_REAL_OF_INT]]) in
  let lemma_padic_component = prove
   (`!p e (y:num->real->bool) m.
       y IN ring_carrier(adic_completion_ring (ring_of_integers rational_field)
              (ideal_generated (ring_of_integers rational_field) {&p})) /\
       real_of_int m IN y e
       ==> y e = ring_coset (ring_of_integers rational_field)
                   (ideal_pow (ring_of_integers rational_field)
                      (ideal_generated (ring_of_integers rational_field) {&p})
                      e)
                   (real_of_int m)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`;
                   `ideal_generated (ring_of_integers rational_field) {&p}`;
                   `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `e:num` o
               CONJUNCT1) THEN
    UNDISCH_TAC `real_of_int m IN (y:num->real->bool) e` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW;
                 RING_IDEAL_IDEAL_GENERATED;
                 RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_REAL_OF_INT;
                 IN_ELIM_THM] THEN
    MESON_TAC[]) in
  let lemma_residues_mul = prove
   (`!N (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool) w p.
       ~(N = 0) /\ ring_unit (finite_adele_ring(ring_of_integers
           rational_field)) u /\ ring_unit (finite_adele_ring(ring_of_integers
               rational_field)) w /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
           (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                &0) /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
           (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P w =
                &0) /\
       prime p /\ p divides N
       ==> (rat_idele_unit_residues N (ring_1(infinite_adele_ring
           rational_field),ring_mul (finite_adele_ring(ring_of_integers
               rational_field)) u w) p ==
            rat_idele_unit_residues N (ring_1(infinite_adele_ring
                rational_field),u) p *
            rat_idele_unit_residues N (ring_1(infinite_adele_ring
                rational_field),w) p) (mod &(p EXP index p N))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers rational_field) (ideal_generated
        (ring_of_integers rational_field) {&p}) /\ ~(ideal_generated
            (ring_of_integers rational_field) {&p} = {ring_0 (ring_of_integers
                rational_field)})`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) Q
              (ring_mul (finite_adele_ring(ring_of_integers rational_field)) u
                  w) = &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MUL o
        lhand o snd) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_UNIT_IN_CARRIER;
                   FINITE_IDELE_COMPONENT_NONZERO; INT_ADD_LID; REAL_ADD_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
          (!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q = {ring_0
              (ring_of_integers rational_field)})
               ==> finite_adele_valuation (ring_of_integers rational_field) Q v
                   = &0)
          ==> rat_idele_unit_int_at (ideal_generated (ring_of_integers
              rational_field) {&p}) (ring_1(infinite_adele_ring rational_field),
                  v) IN ring_carrier (adic_completion_ring (ring_of_integers
                      rational_field) (ideal_generated (ring_of_integers
                          rational_field) {&p})) /\
              real_of_int(rat_idele_unit_residues N (ring_1(infinite_adele_ring
                  rational_field),v) p) IN
              rat_idele_unit_int_at (ideal_generated (ring_of_integers
                  rational_field) {&p}) (ring_1(infinite_adele_ring
                      rational_field),v) (index p N)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MP_TAC(SPECL [`v:(real->bool)->(num->real->bool)#(num->real->bool)->
           bool`;
                      `ideal_generated (ring_of_integers rational_field)
                          {&(p:num)}`] RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
        MP_TAC(SPECL [`v:(real->bool)->(num->real->bool)#(num->real->bool)->
            bool`;
                      `p:num`; `index p N`]
                 RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
        DISCH_THEN(MP_TAC o SELECT_RULE) THEN
        REWRITE_TAC[rat_idele_unit_padic_at] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:(real->bool)->(num->real->bool)#(num->real->
        bool)->bool`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:(real->bool)->(num->real->bool)#(num->real->
        bool)->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (finite_adele_ring(ring_of_integers
        rational_field)) u w`) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; lemma_unit_int_mul] THEN
    SPEC_TAC(`rat_idele_unit_residues N (ring_1(infinite_adele_ring
        rational_field),ring_mul (finite_adele_ring(ring_of_integers
            rational_field)) u w) p`,`c:int`) THEN
    SPEC_TAC(`rat_idele_unit_residues N (ring_1(infinite_adele_ring
        rational_field),w) p`,`b:int`) THEN
    SPEC_TAC(`rat_idele_unit_residues N (ring_1(infinite_adele_ring
        rational_field),u) p`,`a:int`) THEN
    SPEC_TAC(`rat_idele_unit_int_at (ideal_generated (ring_of_integers
        rational_field) {&p}) (ring_1(infinite_adele_ring rational_field),w)`,
            `yw:num->real->bool`) THEN
    SPEC_TAC(`rat_idele_unit_int_at (ideal_generated (ring_of_integers
        rational_field) {&p}) (ring_1(infinite_adele_ring rational_field),u)`,
            `yu:num->real->bool`) THEN
    REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`p:num`; `index p N`; `yu:num->real->bool`; `a:int`]
      lemma_padic_component) THEN
    MP_TAC(SPECL [`p:num`; `index p N`; `yw:num->real->bool`; `b:int`]
      lemma_padic_component) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `ideal_generated
        (ring_of_integers rational_field) {&(p:num)}`; `yu:num->real->bool`;
            `yw:num->real->bool`;
                   `index p N`; `real_of_int a`; `real_of_int b`]
      ADIC_COMPLETION_RING_MUL_COMPONENT) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; IN_ELIM_THM;
                    INTEGER_REAL_OF_INT; RAT_IDELE_ADIC_OPS] THEN
    REWRITE_TAC[GSYM int_mul_th] THEN DISCH_THEN(SUBST_ALL_TAC) THEN
    ASM_SMT_TAC[lemma_coset_int]) in
  let lemma_cong_crt = prove
   (`!N (x:int) (y:int).
       ~(N = 0) /\
       (!p. prime p /\ p divides N ==> (x == y) (mod &(p EXP index p N)))
       ==> (x == y) (mod &N)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[INT_CONG] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `num_of_int(abs(x - y:int))`] lemma_numdiv) THEN
    ASM_SIMP_TAC[num_divides; INT_OF_NUM_OF_INT; INT_ABS_POS;
                 INT_DIVIDES_RABS] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GSYM num_divides]) in
  let lemma_residue_mul_unit = prove
   (`!N (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool) w.
       ~(N = 0) /\ ring_unit (finite_adele_ring(ring_of_integers
           rational_field)) u /\ ring_unit (finite_adele_ring(ring_of_integers
               rational_field)) w /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
           (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                &0) /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
           (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P w =
                &0)
       ==> (rat_idele_unit_residue N (ring_1(infinite_adele_ring
           rational_field),ring_mul (finite_adele_ring(ring_of_integers
               rational_field)) u w) ==
            rat_idele_unit_residue N (ring_1(infinite_adele_ring
                rational_field),u) *
            rat_idele_unit_residue N (ring_1(infinite_adele_ring
                rational_field),w)) (mod &N)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) Q
              (ring_mul (finite_adele_ring(ring_of_integers rational_field)) u
                  w) = &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MUL o
        lhand o snd) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_UNIT_IN_CARRIER;
                   FINITE_IDELE_COMPONENT_NONZERO; INT_ADD_LID; REAL_ADD_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
          (!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q = {ring_0
              (ring_of_integers rational_field)})
               ==> finite_adele_valuation (ring_of_integers rational_field) Q v
                   = &0)
          ==> !p. prime p /\ p divides N
                  ==> rat_idele_unit_residue N (ring_1(infinite_adele_ring
                      rational_field),v) rem &(p EXP index p N) =
                      rat_idele_unit_residues N (ring_1(infinite_adele_ring
                          rational_field),v) p`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`N:num`; `rat_idele_unit_residues N
          (ring_1(infinite_adele_ring rational_field),v)`]
        RAT_IDELE_CRT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
        MP_TAC(SPECL [`v:(real->bool)->(num->real->bool)#(num->real->bool)->
            bool`;
                      `p:num`; `index p N`]
                 RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
        DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
        DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
      REWRITE_TAC[GSYM rat_idele_unit_residue] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC lemma_cong_crt THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `u:(real->bool)->(num->real->bool)#(num->real->
        bool)->bool`;
                  `w:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
                  `p:num`] lemma_residues_mul) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:(real->bool)->(num->real->bool)#(num->real->
        bool)->bool`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:(real->bool)->(num->real->bool)#(num->real->
        bool)->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (finite_adele_ring(ring_of_integers
        rational_field)) u w`) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    REPEAT(DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
           DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MP_TAC(SPECL [`rat_idele_unit_residue N (ring_1(infinite_adele_ring
        rational_field),u)`;
                  `&(p EXP index p N):int`] INT_REM_MOD_SELF) THEN
    MP_TAC(SPECL [`rat_idele_unit_residue N (ring_1(infinite_adele_ring
        rational_field),w)`;
                  `&(p EXP index p N):int`] INT_REM_MOD_SELF) THEN
    MP_TAC(SPECL [`rat_idele_unit_residue N (ring_1(infinite_adele_ring
        rational_field),ring_mul (finite_adele_ring(ring_of_integers
            rational_field)) u w)`;
                  `&(p EXP index p N):int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE) in
  let lemma_unit_at_mul = prove
   (`!(x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) y P.
       ring_unit (adele_ring rational_field) x /\
       ring_unit (adele_ring rational_field) y /\
       prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0 (ring_of_integers rational_field)})
       ==> rat_idele_unit_at P (ring_mul (adele_ring rational_field) x y) =
           ring_mul (fraction_ring(adic_completion_ring
                                     (ring_of_integers rational_field) P))
             (rat_idele_unit_at P x) (rat_idele_unit_at P y)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) z
        ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
              (SND z)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(ring_mul (adele_ring rational_field) x y) =
      ring_mul (finite_adele_ring(ring_of_integers rational_field))
        (SND x) (SND y)`
    ASSUME_TAC THENL
     [MAP_EVERY (fun t -> SPEC_TAC(t,t))
       [`y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
        `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`] THEN
      REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. rational q /\ ~(q = &0)
          ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
                (finite_adele_map ((ring_of_integers rational_field),
                                   rational_field) I q)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`] GROUP_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; group_homomorphism;
                  SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                   IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                   `P:real->bool`] lemma_val_rho) THEN
    MP_TAC(ISPECL [`y:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                   `P:real->bool`] lemma_val_rho) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[rat_idele_unit_at; lemma_rho_mul] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`] RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    DISCH_THEN(MP_TAC o SPECL [`rat_idele_normalizer x`;
                               `rat_idele_normalizer y`]) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`ring_of_integers rational_field`; t;
                                        `P:real->bool`] lemma_fin_unit_at))
     [`SND(x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`;
      `SND(y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`;
      `finite_adele_map (ring_of_integers rational_field,rational_field) I
         (rat_idele_normalizer x)`;
      `finite_adele_map (ring_of_integers rational_field,rational_field) I
         (rat_idele_normalizer y)`] THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[lemma_fin_ops_at; ring_div; RING_INV_MUL; RING_UNIT_IN_CARRIER]
        THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
            ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]) in
  let lemma_unit_part_unit = prove
   (`!x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ring_unit (adele_ring rational_field) x
       ==> ?u. ring_unit (finite_adele_ring(ring_of_integers rational_field)) u
           /\
               (!P. prime_ideal (ring_of_integers rational_field) P /\
                    ~(P = {ring_0(ring_of_integers rational_field)})
                    ==> finite_adele_valuation (ring_of_integers rational_field)
                          P u = &0) /\
               (!P. prime_ideal (ring_of_integers rational_field) P /\
                    ~(P = {ring_0(ring_of_integers rational_field)})
                    ==> rat_idele_unit_at P x = u P)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) z ==> ring_unit
            (finite_adele_ring(ring_of_integers rational_field)) (SND z)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                   `ideal_generated (ring_of_integers rational_field)
                      {&2:real}`] lemma_val_rho) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN MESON_TAC[PRIME_2];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
           (rat_idele_normalizer(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_unit (adele_ring rational_field)
          (adele_map rational_field (rat_idele_normalizer(x:((real->complex)->
              complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))))`
      MP_TAC THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `rational_field` THEN
        SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP;
                     NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                 FIELD_UNIT; FIELD_RATIONAL_FIELD] THEN
        ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
        DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[adele_map]];
      ALL_TAC] THEN
    ABBREV_TAC
     `d = finite_adele_map (ring_of_integers rational_field,rational_field) I
            (rat_idele_normalizer(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))` THEN
    SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (SND(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))`
              ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers rational_field))
        (SND(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))) (ring_inv
              (finite_adele_ring(ring_of_integers rational_field)) d)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                     `SND(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`; `ring_inv
              (finite_adele_ring(ring_of_integers rational_field)) d`]
                    FINITE_ADELE_VALUATION_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_UNIT_IN_CARRIER;
                     RING_INV] THEN
        CONJ_TAC THEN MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
        ASM_SIMP_TAC[ETA_AX; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                     RING_UNIT_INV];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                     `d:(real->bool)->(num->real->bool)#(num->real->bool)->
                         bool`]
                    FINITE_ADELE_VALUATION_INV) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "d" THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`;
                     `rat_idele_normalizer(x:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`]
                    FINITE_ADELE_VALUATION_MAP) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES;
                   IN_ELIM_THM; lemma_val_rho] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[lemma_fin_ops_at; rat_idele_unit_at; ring_div]]) in
  let lemma_residue_mul = prove
   (`!N (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) y.
       ~(N = 0) /\ ring_unit (adele_ring rational_field) x /\
       ring_unit (adele_ring rational_field) y
       ==> (rat_idele_unit_residue N (ring_mul (adele_ring rational_field) x y)
           ==
            rat_idele_unit_residue N x * rat_idele_unit_residue N y) (mod &N)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
           lemma_unit_part_unit) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
           lemma_unit_part_unit) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `w:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!Q. prime_ideal (ring_of_integers rational_field) Q /\
          ~(Q = {ring_0 (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) Q
                (ring_mul (finite_adele_ring(ring_of_integers rational_field))
                   u w) = &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MUL o
        lhand o snd) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_UNIT_IN_CARRIER;
                   FINITE_IDELE_COMPONENT_NONZERO; INT_ADD_LID; REAL_ADD_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `rat_idele_unit_residue N (ring_mul (adele_ring rational_field) x y) =
      rat_idele_unit_residue N
        (ring_1(infinite_adele_ring rational_field),
         ring_mul (finite_adele_ring(ring_of_integers rational_field)) u w) /\
      rat_idele_unit_residue N x =
      rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),u) /\
      rat_idele_unit_residue N y =
      rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),w)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC lemma_residue_eq THEN
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RAT_IDELE_UNIT_AT_FINITE_UNIT; RING_UNIT_IN_CARRIER;
                   RING_MUL; lemma_unit_at_mul; lemma_fin_ops_at];
      MATCH_MP_TAC lemma_residue_mul_unit THEN ASM_REWRITE_TAC[]]) in
  let lemma_char_int_mul = prove
   (`!N (c:num->complex) (i:int) (j:int).
       ~(N = 0) /\ dirichlet_character N c
       ==> c(num_of_int((i * j) rem &N)) =
           c(num_of_int(i rem &N)) * c(num_of_int(j rem &N))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?a b. (i:int) rem &N = &a /\ (j:int) rem &N = &b`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC [`num_of_int((i:int) rem &N)`;
                            `num_of_int((j:int) rem &N)`] THEN
      CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL
        th)]) THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL]) in
  let lemma_char_res_mul = prove
   (`!N (c:num->complex) (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) y.
       ~(N = 0) /\ dirichlet_character N c /\
       ring_unit (adele_ring rational_field) x /\
       ring_unit (adele_ring rational_field) y
       ==> c(num_of_int(rat_idele_unit_residue N
                          (ring_mul (adele_ring rational_field) x y) rem &N)) =
           c(num_of_int(rat_idele_unit_residue N x rem &N)) *
           c(num_of_int(rat_idele_unit_residue N y rem &N))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
               `y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
               lemma_residue_mul) THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[lemma_char_int_mul]) in
  let lemma_chi_hom = prove
   (`!N (c:num->complex).
       ~(N = 0) /\ dirichlet_character N c
       ==> group_homomorphism (unit_group(adele_ring rational_field),
                               unit_group complex_ring)
                              (dirichlet_idele_char N c)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) x /\
        ring_unit (adele_ring rational_field) y
        ==> dirichlet_idele_char N c (ring_mul (adele_ring rational_field) x y)
            =
            dirichlet_idele_char N c x * dirichlet_idele_char N c y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_idele_char] THEN
      ASM_SIMP_TAC[lemma_char_res_mul; COMPLEX_INV_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `dirichlet_idele_char N c (ring_1 (adele_ring rational_field)) = Cx(&1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DIRICHLET_IDELE_CHAR_EQ_1 THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN ASM_SIMP_TAC[lemma_residue_one];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)` THEN
               DISCH_TAC THEN
    SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`; `ring_inv
               (adele_ring rational_field) (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`]) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; COMPLEX_MUL_LZERO; CX_INJ;
                 REAL_OF_NUM_EQ; ARITH_EQ]) in
  let lemma_chi_principal = prove
   (`!N (c:num->complex) (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
       ~(N = 0) /\ dirichlet_character N c /\
       x IN principal_ideles rational_field
       ==> dirichlet_idele_char N c x = Cx(&1)`,
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_IDELE_CHAR_EQ_1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma_residue_principal THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit rational_field (x':real)` THEN
    SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
             IN_ELIM_THM]) in
  let lemma_chi_pow_phi = prove
   (`!N (c:num->complex) (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
       ~(N = 0) /\ dirichlet_character N c /\
       ring_unit (adele_ring rational_field) x
       ==> dirichlet_idele_char N c x pow phi N = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `c:num->complex`] lemma_chi_hom) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                    IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)` o
               CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[dirichlet_idele_char; COMPLEX_INV_EQ_0; COMPLEX_POW_INV] THEN
    ABBREV_TAC `a = num_of_int(rat_idele_unit_residue N (x:((real->complex)->
        complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) rem &N)`
               THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th;
                           GSYM(MATCH_MP DIRICHLET_CHARACTER_POW th)]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->complex)(a EXP phi N) = c 1` SUBST1_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
      ASM_SIMP_TAC[FERMAT_LITTLE];
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th])
          THEN
      REWRITE_TAC[COMPLEX_INV_1]]) in
  let lemma_residue_rem = prove
   (`!N (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p.
       ~(N = 0) /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
       (!Q. prime_ideal (ring_of_integers rational_field) Q /\
            ~(Q = {ring_0 (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) Q v =
                &0) /\
       prime p /\ p divides N
       ==> rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),
           v)
             rem &(p EXP index p N) =
           rat_idele_unit_residues N
             (ring_1(infinite_adele_ring rational_field),v) p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `rat_idele_unit_residues N
                     (ring_1(infinite_adele_ring rational_field),v:(real->
                         bool)->(num->real->bool)#(num->real->bool)->bool)`]
      RAT_IDELE_CRT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(SPECL [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
          `q:num`; `index q N`]
               RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
    REWRITE_TAC[GSYM rat_idele_unit_residue] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th])) in
  let lemma_residue_one_box = prove
   (`!N (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ~(N = 0) /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
       (!Q. prime_ideal (ring_of_integers rational_field) Q /\
            ~(Q = {ring_0 (ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) Q v =
                &0) /\
       (!p. prime p /\ p divides N
            ==> v (ideal_generated (ring_of_integers rational_field) {&p}) =
                ring_1(fraction_ring(adic_completion_ring
                  (ring_of_integers rational_field)
                  (ideal_generated (ring_of_integers rational_field) {&p}))) \/
                &(ideal_valuation (ring_of_integers rational_field)
                    (ideal_generated (ring_of_integers rational_field)
                        {&p:real})
                    (ideal_generated (ring_of_integers rational_field)
                       {&N:real})) <=
                finite_adele_valuation (ring_of_integers rational_field)
                  (ideal_generated (ring_of_integers rational_field) {&p})
                  (ring_sub (finite_adele_ring (ring_of_integers
                      rational_field))
                     v (ring_1(finite_adele_ring
                                (ring_of_integers rational_field)))))
       ==> (rat_idele_unit_residue N
              (ring_1(infinite_adele_ring rational_field),v) == &1) (mod &N)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma_cong THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[lemma_residue_rem] THEN
    MATCH_MP_TAC lemma_residues_one THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(ideal_valuation (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real})
          (ideal_generated (ring_of_integers rational_field) {&N:real})):int`
              THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_MESON_TAC[lemma_index_val]) in
  let lemma_chi_box = prove
   (`!N (c:num->complex) (y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
       ~(N = 0) /\ dirichlet_character N c /\
       ring_unit (adele_ring rational_field) y /\
       &0 < rat_idele_arch_coord y /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0 (ring_of_integers rational_field)})
            ==> SND y P IN higher_units_at (ring_of_integers rational_field) P
                  (ideal_valuation (ring_of_integers rational_field) P
                     (ideal_generated (ring_of_integers rational_field)
                         {&N:real})))
       ==> dirichlet_idele_char N c y = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (SND(y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))`
               ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (adele_ring rational_field) (y:((real->complex)->
         complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))` THEN
      SPEC_TAC(`y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`,
               `y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0 (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P
                (SND(y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))) = &0 /\
              (SND y P =
               ring_1(fraction_ring(adic_completion_ring
                        (ring_of_integers rational_field) P)) \/
               &(ideal_valuation (ring_of_integers rational_field) P
                     (ideal_generated (ring_of_integers rational_field)
                         {&N:real})) <=
               finite_adele_valuation (ring_of_integers rational_field) P
                 (ring_sub (finite_adele_ring (ring_of_integers rational_field))
                    (SND y)
                    (ring_1(finite_adele_ring
                             (ring_of_integers rational_field)))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                     `(ideal_valuation (ring_of_integers rational_field) P
                     (ideal_generated (ring_of_integers rational_field)
                         {&N:real}))`; `SND(y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`]
                    HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
      ALL_TAC] THEN
    SUBGOAL_THEN `rat_idele_normalizer (y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) = &1`
               ASSUME_TAC THENL
     [REWRITE_TAC[rat_idele_normalizer; rat_idele_arch_sign] THEN
      ASM_SIMP_TAC[TAUT `(a /\ b /\ ~c) <=> ~(a /\ b ==> c)`] THEN
      REWRITE_TAC[EMPTY_GSPEC; PRODUCT_CLAUSES; REAL_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC DIRICHLET_IDELE_CHAR_EQ_1 THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `rat_idele_unit_residue N (y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
      rat_idele_unit_residue N
        (ring_1(infinite_adele_ring rational_field),SND y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC lemma_residue_eq THEN X_GEN_TAC `P:real->bool` THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RAT_IDELE_UNIT_AT_FINITE_UNIT; RING_UNIT_IN_CARRIER] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `SND(y:((real->
          complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`;
                     `P:real->bool`] lemma_fin_unit_at) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`] RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[rat_idele_unit_at] THEN
      ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_DIV_1; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC lemma_residue_one_box THEN
    REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_SIMP_TAC[];
                           ALL_TAC] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `ideal_generated (ring_of_integers rational_field) {&p:real}`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; SIMP_TAC[]]) in
  let lemma_cone_open = prove
   (`open_in (infinite_idele_topology rational_field)
      {z | ring_unit (infinite_adele_ring rational_field) z /\
           &0 < Re(z (RESTRICTION (ring_carrier rational_field) Cx))}`,
    SUBGOAL_THEN
     `continuous_map (infinite_idele_topology rational_field,euclidean)
        (\z:(real->complex)->complex. z (RESTRICTION (ring_carrier
            rational_field) Cx))`
    MP_TAC THENL
     [REWRITE_TAC[infinite_idele_topology; infinite_adele_topology] THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
      MP_TAC(ISPECL [`(\g. euclidean):(real->complex)->complex topology`;
                     `complex_embeddings rational_field`;
                     `RESTRICTION (ring_carrier rational_field) Cx`]
             CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      BETA_TAC THEN REWRITE_TAC[RATIONAL_FIELD_CX_COMPLEX_EMBEDDING];
      DISCH_THEN(MP_TAC o SPEC `{w:complex | Re w > &0}` o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
      REWRITE_TAC[GSYM OPEN_IN; OPEN_HALFSPACE_RE_GT] THEN BETA_TAC THEN
      REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM; real_gt]]) in
  let lemma_nz_finite = prove
   (`!N. ~(N = 0)
         ==> FINITE {P | prime_ideal (ring_of_integers rational_field) P /\
                         ~(P = {ring_0 rational_field}) /\
                         ~(ideal_valuation (ring_of_integers rational_field) P
                            (ideal_generated (ring_of_integers rational_field)
                               {&N:real}) = 0)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_0(ring_of_integers rational_field) = ring_0
        rational_field`
    (SUBST1_TAC o SYM) THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MATCH_MP_TAC IDEAL_VALUATION_FINITE_SUPPORT THEN
    SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
             RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[IDEAL_GENERATED_SING; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
             INTEGER_CLOSED] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `&N:real`) THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                 INTEGER_CLOSED; REAL_OF_NUM_EQ]) in
  let lemma_one_box = prove
   (`!N. ring_1(adele_ring rational_field) IN
         {x | x IN group_carrier(unit_group(adele_ring rational_field)) /\
              FST x IN {z | ring_unit (infinite_adele_ring rational_field) z /\
                            &0 < Re(z (RESTRICTION (ring_carrier rational_field)
                                Cx))} /\
              !P. prime_ideal (ring_of_integers rational_field) P /\
                  ~(P = {ring_0 rational_field})
                  ==> SND x P IN higher_units_at (ring_of_integers
                      rational_field) P
                        (ideal_valuation (ring_of_integers rational_field) P
                           (ideal_generated (ring_of_integers rational_field)
                              {&N:real}))}`,
    GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; RING_UNIT_1] THEN
    REWRITE_TAC[adele_ring; PROD_RING; RING_UNIT_1] THEN CONJ_TAC THENL
     [SIMP_TAC[infinite_adele_ring; SUBRING_GENERATED; PRODUCT_RING;
         RESTRICTION;
               RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; COMPLEX_RING_CLAUSES; RE_CX;
               REAL_LT_01];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS; RESTRICTION;
          IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
        `ideal_valuation (ring_of_integers rational_field) P
           (ideal_generated (ring_of_integers rational_field) {&N:real})`]
        HIGHER_UNITS_AT_SUBGROUP) THEN
      SIMP_TAC[subgroup_of; UNIT_GROUP]]) in
  let lemma_kernel_open = prove
   (`!N (c:num->complex).
       ~(N = 0) /\ dirichlet_character N c
       ==> open_in (idele_topology rational_field)
             (group_kernel (unit_group(adele_ring rational_field),
                            unit_group complex_ring)
                (dirichlet_idele_char N c))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC
     [`unit_group(adele_ring rational_field)`;
      `{x | x IN group_carrier(unit_group(adele_ring rational_field)) /\
            FST x IN {z | ring_unit (infinite_adele_ring rational_field) z /\
                          &0 < Re(z (RESTRICTION (ring_carrier rational_field)
                              Cx))} /\
            !P. prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0 rational_field})
                ==> SND x P IN higher_units_at (ring_of_integers rational_field)
                    P
                      (ideal_valuation (ring_of_integers rational_field) P
                         (ideal_generated (ring_of_integers rational_field)
                            {&N:real}))}`] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
      ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL; lemma_chi_hom];
      MP_TAC(ISPECL
       [`rational_field`;
        `{z | ring_unit (infinite_adele_ring rational_field) z /\
              &0 < Re(z (RESTRICTION (ring_carrier rational_field) Cx))}`;
        `\P. ideal_valuation (ring_of_integers rational_field) P
               (ideal_generated (ring_of_integers rational_field) {&N:real})`]
       IDELE_TOPOLOGY_BOX_OPEN) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; lemma_cone_open;
                   lemma_nz_finite];
      MP_TAC(SPEC `N:num` lemma_one_box) THEN REWRITE_TAC[UNIT_GROUP];
      REWRITE_TAC[SUBSET; group_kernel; UNIT_GROUP; IN_ELIM_THM;
                  COMPLEX_RING_CLAUSES] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemma_chi_box THEN
      ASM_SIMP_TAC[rat_idele_arch_coord; RING_OF_INTEGERS]]) in
  let lemma_chi_cont = prove
   (`!N (c:num->complex).
       ~(N = 0) /\ dirichlet_character N c
       ==> continuous_map (idele_topology rational_field,euclidean)
             (dirichlet_idele_char N c)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (idele_topology rational_field,
                      discrete_topology(group_carrier(unit_group complex_ring)))
                     (dirichlet_idele_char N c)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`unit_group(adele_ring rational_field)`;
                     `unit_group complex_ring`;
                     `idele_topology rational_field`;
                     `dirichlet_idele_char N c`]
             CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                   lemma_chi_hom; lemma_kernel_open];
      DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(SPEC_ALL
          I_O_ID))] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `discrete_topology(group_carrier(unit_group complex_ring))`
          THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
                      TOPSPACE_EUCLIDEAN; SUBSET_UNIV]]) in
  CONJUNCTS (end_itlist CONJ
  [prove
   (`!N (c:num->complex).
          ~(N = 0) /\ dirichlet_character N c
          ==> finite_order_hecke_character rational_field
               (dirichlet_idele_char N c)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[finite_order_hecke_character; hecke_character] THEN
    ASM_SIMP_TAC[lemma_chi_hom; lemma_chi_principal; lemma_chi_cont] THEN
    EXISTS_TAC `phi N` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; lemma_chi_pow_phi] THEN
    MP_TAC(SPEC `N:num` PHI_LOWERBOUND_1_STRONG) THEN ASM_ARITH_TAC);
  lemma_residue_mul; lemma_cong_crt; lemma_coord_mul; lemma_coset_int;
   lemma_fin_ops_at; lemma_fract_inj; lemma_im0; lemma_residue_eq;
   lemma_residue_one; lemma_residue_rem; lemma_rho_pos; lemma_val_rho]);;

(* C3 HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS:                             *)
(* a finite-order Hecke character of rational_field admits a                  *)
(* modulus (N) with N nonzero.                                                *)
let HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS = prove
 (`!(chi:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex).
        finite_order_hecke_character rational_field chi
        ==> ?N. ~(N = 0) /\
                hecke_admits_modulus rational_field chi
                (ideal_generated (ring_of_integers rational_field) {&N:real})`,
  GEN_TAC THEN REWRITE_TAC[finite_order_hecke_character; hecke_character] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`;
    `chi:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?a:real. a IN m /\ ~(a = &0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field:real ring`;
                   `m:real->bool`] IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES] THEN
    UNDISCH_TAC `~(m:real->bool = {ring_0 rational_field})` THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `integer(a:real)` MP_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    REWRITE_TAC[integer] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num`)] THEN
  EXISTS_TAC `d:num` THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `abs(a:real) = &0` THEN
    ASM_REWRITE_TAC[REAL_ABS_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC HECKE_ADMITS_MODULUS_MONO THEN
  EXISTS_TAC `m:real->bool` THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
    RING_IDEAL_IDEAL_GENERATED] THEN
  SUBGOAL_THEN `(&d:real) IN m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[real_abs] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field:real ring`;
                   `m:real->bool`; `a:real`] IN_RING_IDEAL_NEG) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!z:real. z IN s /\ ~(z = c) ==> ~(s = {c})`) THEN
    EXISTS_TAC `&d:real` THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_SING; SING_SUBSET] THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[REAL_ABS_ZERO; REAL_OF_NUM_EQ]];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET]]);;

(* C4 FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS: a                  *)
(* finite-order Hecke character admitting the modulus (N) is the             *)
(* idele character of a Dirichlet character mod N. The local lemmas          *)
(* are in proof order.                                                       *)
let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS =
  let lemma_emb_cx = prove
   (`!(s:real->complex) x.
          s IN complex_embeddings rational_field /\ rational x ==> s x = Cx x`,
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_ELIM_THM] THEN
    REWRITE_TAC[prove
     (`!n. ring_of_int rational_field n = real_of_int n`,
      REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
      REWRITE_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                  int_neg_th])] THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RATIONAL_INT_FRAC] o
      check (fun th -> concl th = `rational x`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    SUBGOAL_THEN `~(real_of_int b = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`real_of_int a / real_of_int b`; `real_of_int b`] o
     check (is_forall o concl)) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_DIV_RMUL; prove
     (`!n. rational(real_of_int n)`,
      REWRITE_TAC[FORALL_INT_CASES; int_of_num_th; int_neg_th] THEN
      REWRITE_TAC[RATIONAL_NEG_EQ; RATIONAL_NUM])] THEN
    SPEC_TAC(`(s:real->complex)(real_of_int a / real_of_int b)`,`z:complex`)
      THEN
    REWRITE_TAC[CX_DIV] THEN
    UNDISCH_TAC `~(real_of_int b = &0)` THEN
    REWRITE_TAC[GSYM CX_INJ] THEN
    SPEC_TAC(`Cx(real_of_int b)`,`v:complex`) THEN
    SPEC_TAC(`Cx(real_of_int a)`,`u:complex`) THEN
    CONV_TAC COMPLEX_FIELD) in
  let lemma_emb_eq = prove
   (`!s:real->complex.
          s IN complex_embeddings rational_field
          ==> s = RESTRICTION (ring_carrier rational_field) Cx`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:real` THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[lemma_emb_cx; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      UNDISCH_TAC `(s:real->complex) IN complex_embeddings rational_field` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      ASM SET_TAC[]]) in
  let lemma_inf_pow = prove
   (`!(k:A ring) z n.
          z IN ring_carrier(infinite_adele_ring k)
          ==> ring_pow (infinite_adele_ring k) z n =
              RESTRICTION (complex_embeddings k) (\g. z g pow n)`,
    (* FLT/second_inequality.ml *)
    ACCEPT_TAC INFINITE_ADELE_RING_POW) in
  let lemma_root = prove
   (`!n (a:(real->complex)->complex)
       (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ~(n = 0) /\ ring_unit (adele_ring rational_field) (a,b) /\
       b = ring_1(finite_adele_ring(ring_of_integers rational_field)) /\
       &0 < rat_idele_arch_coord (a,b)
       ==> ?w. ring_unit (adele_ring rational_field) w /\
               ring_pow (adele_ring rational_field) w n = (a,b)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `t = Re(a(RESTRICTION (ring_carrier rational_field) Cx))` THEN
    SUBGOAL_THEN `a IN ring_carrier(infinite_adele_ring rational_field)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (adele_ring rational_field)
        ((a:(real->complex)->complex),
         (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool))` THEN
      REWRITE_TAC[ring_unit; adele_ring; PROD_RING; IN_CROSS] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (t:real)` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN UNDISCH_TAC `&0 < rat_idele_arch_coord
        ((a:(real->complex)->complex),
         (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool))` THEN
      REWRITE_TAC[rat_idele_arch_coord];
      ALL_TAC] THEN
    SUBGOAL_THEN `!G:real->complex. G IN complex_embeddings rational_field
                    ==> (a:(real->complex)->complex) G = Cx t` ASSUME_TAC THENL
     [X_GEN_TAC `G:real->complex` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP lemma_emb_eq) THEN
      MP_TAC(SPEC `a:(real->complex)->complex` INFINITE_ADELE_IM_CX_EMBEDDING)
        THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `w0 = RESTRICTION (complex_embeddings rational_field)
                      (\G:real->complex. Cx(root n t))` THEN
    SUBGOAL_THEN `w0 IN ring_carrier(infinite_adele_ring rational_field)`
    ASSUME_TAC THENL
     [EXPAND_TAC "w0" THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      X_GEN_TAC `G:real->complex` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP lemma_emb_eq) THEN
      SUBGOAL_THEN
       `RESTRICTION (ring_carrier rational_field)
         (cnj o RESTRICTION (ring_carrier rational_field) Cx) =
        RESTRICTION (ring_carrier rational_field) Cx`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN MESON_TAC[CNJ_CX];
        REWRITE_TAC[RESTRICTION; RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; CNJ_CX]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. ring_pow (adele_ring rational_field) (w0,b) m =
                      (ring_pow (infinite_adele_ring rational_field) w0 m,
                       ring_pow (finite_adele_ring(ring_of_integers
                                   rational_field)) b m)` ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring] THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_pow; PROD_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow (adele_ring rational_field) (w0,b) n =
                  ((a:(real->complex)->complex),b)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[lemma_inf_pow; RING_POW_ONE; PAIR_EQ] THEN
      EXPAND_TAC "w0" THEN
      UNDISCH_TAC `a IN ring_carrier(infinite_adele_ring rational_field)` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  EXTENSIONAL] THEN
      STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
      X_GEN_TAC `G:real->complex` THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GSYM CX_POW; REAL_POW_ROOT; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    EXISTS_TAC `((w0:(real->complex)->complex),
                 (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool))`
            THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit (adele_ring rational_field)
        ((a:(real->complex)->complex),
         (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `n:num` num_CASES) THEN REWRITE_TAC[ASSUME `~((n:num) = 0)`]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    REWRITE_TAC[ring_pow] THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_UNIT_MUL_EQ o lhand o snd) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_1; RING_POW]) in
  let lemma_ball_val = prove
   (`!r P (a:A) y.
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       a IN ring_carrier r /\ ~(a = ring_0 r) /\
       y IN IMAGE (ring_fractionate (adic_completion_ring r P)
                    {b | ring_regular (adic_completion_ring r P) b})
              (ideal_generated (adic_completion_ring r P)
                (IMAGE (adic_completion_ring_map r P) (ideal_generated r {a})))
       ==> y = ring_0(fraction_ring(adic_completion_ring r P)) \/
           &(ideal_valuation r P (ideal_generated r {a})) <=
           dedekind_valuation
            (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
            (ring_fractionate (adic_completion_ring r P)
              {b | ring_regular (adic_completion_ring r P) b})
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P)) y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `e = ideal_valuation r P (ideal_generated r {a:A})` THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring r (P:A->bool)`;
      `fraction_ring(adic_completion_ring r (P:A->bool))`;
      `ring_fractionate (adic_completion_ring r P)
        {b | ring_regular (adic_completion_ring r (P:A->bool)) b}`;
      `ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map r P) (P:A->bool))`; `e:num`]
     DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
    ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(MP_TAC o SPEC `y:(num->A->bool)#(num->A->bool)->bool` o
      MATCH_MP (SET_RULE `(s:B->bool) = {x | Q x} ==> !y. y IN s ==> Q y`)) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    UNDISCH_TAC
     `(y:(num->A->bool)#(num->A->bool)->bool) IN
      IMAGE (ring_fractionate (adic_completion_ring r P)
               {b | ring_regular (adic_completion_ring r P) b})
       (ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) (ideal_generated r {a:A})))` THEN
    MATCH_MP_TAC(SET_RULE `(s:B->bool) SUBSET t ==> (y:C) IN IMAGE (f:B->C) s
      ==> y IN IMAGE f t`) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IDEAL_GENERATED] THEN
    SUBGOAL_THEN `ideal_generated r {a:A} SUBSET ideal_pow r P e`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `ideal_generated r {a:A}`;
                     `e:num`] DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                      SING_SUBSET; IN_SING; LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {a:A}`]
      RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) DEDEKIND_ADIC_COMPLETION_POW o snd)
      THEN
    ASM_SIMP_TAC[]) in
  let lemma_res_bounds = prove
   (`!M (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ~(M = 0) /\
        u IN group_carrier(unit_group(finite_adele_ring
                                        (ring_of_integers rational_field))) /\
        (!P. prime_ideal (ring_of_integers rational_field) P /\
             ~(P = {ring_0(ring_of_integers rational_field)})
             ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                 &0)
        ==> &0 <= rat_idele_unit_residue M
                   (ring_1(infinite_adele_ring rational_field),u) /\
            rat_idele_unit_residue M
             (ring_1(infinite_adele_ring rational_field),u) < &M`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `u IN ring_carrier(finite_adele_ring (ring_of_integers
        rational_field))` ASSUME_TAC THENL
       [UNDISCH_TAC `u IN group_carrier(unit_group(finite_adele_ring
         (ring_of_integers rational_field)))` THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
          MESON_TAC[RING_UNIT_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!p. prime p /\ p divides M
            ==> &0 <= rat_idele_unit_residues M (ring_1(infinite_adele_ring
              rational_field),u) p /\ rat_idele_unit_residues M
                (ring_1(infinite_adele_ring rational_field),u) p < &(p EXP index
                  p M) /\
                real_of_int(rat_idele_unit_residues M
            (ring_1(infinite_adele_ring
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
         [MATCH_MP_TAC RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS THEN
           ASM_REWRITE_TAC[];
          DISCH_THEN(fun th -> REWRITE_TAC[th])];
        ALL_TAC] THEN
      MP_TAC(SPECL [`M:num`; `rat_idele_unit_residues M
        (ring_1(infinite_adele_ring rational_field),u)`] RAT_IDELE_CRT) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN
      REWRITE_TAC[GSYM rat_idele_unit_residue] THEN
      SIMP_TAC[]) in
  let lemma_adj_one = prove
   (`!N (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ~(N = 0) /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                &0) /\
       (rat_idele_unit_residue N
         (ring_1(infinite_adele_ring rational_field),u) == &1) (mod &N)
       ==> idele_adjuster rational_field
            (ideal_generated (ring_of_integers rational_field) {&N:real})
            (ring_1(infinite_adele_ring rational_field),u)
            (ring_1 rational_field)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SIMP_TAC[IDELE_ADJUSTER_ONE; NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      ALL_TAC;
      SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; real_embeddings; IN_ELIM_THM;
               RE_CX; REAL_LT_01]] THEN
    X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM finite_adele_valuation] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&N:real) IN ideal_generated (ring_of_integers rational_field) {&N}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_SING; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                  INTEGER_CLOSED];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [UNDISCH_TAC
       `(&N:real) IN ideal_generated (ring_of_integers rational_field) {&N}`
         THEN
      ASM_REWRITE_TAC[IN_SING; RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    ASM_CASES_TAC `N = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `prime_ideal (ring_of_integers rational_field) P` THEN
      REWRITE_TAC[prime_ideal; PROPER_IDEAL; RING_OF_INTEGERS;
                  RATIONAL_FIELD_CLAUSES] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `rat_idele_unit_residue N
       (ring_1(infinite_adele_ring rational_field),u) = &1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&N:int` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`N:num`;
        `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
        lemma_res_bounds) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_OF_INTEGERS] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `~(N = 1)` THEN UNDISCH_TAC `~(N = 0)` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:(real->bool)->(num->real->bool)#(num->real->bool)->bool) P IN
      ring_carrier(fraction_ring(adic_completion_ring
        (ring_of_integers rational_field) P))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_unit (finite_adele_ring(ring_of_integers rational_field))
         (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                  RING_OF_INTEGERS] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers rational_field,rational_field) I (&1) =
      ring_1(finite_adele_ring(ring_of_integers rational_field))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`] RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`;
      `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
      RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_OF_INTEGERS] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:real->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; FINITE_ADELE_RING_SUB; FINITE_ADELE_RING;
                    RESTRICTION; IN_ELIM_THM] THEN
    DISCH_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[RATIONAL_FIELD_CLAUSES]) THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
      `&N:real`;
      `ring_sub (fraction_ring(adic_completion_ring
          (ring_of_integers rational_field) P))
        ((u:(real->bool)->(num->real->bool)#(num->real->bool)->bool) P)
        (ring_1(fraction_ring(adic_completion_ring
          (ring_of_integers rational_field) P)))`] lemma_ball_val) THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_OF_INTEGERS;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
      RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1]) in
  let lemma_chi_root = prove
   (`!(chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
      (a:(real->complex)->complex)
      (b:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       finite_order_hecke_character rational_field chi /\
       ring_unit (adele_ring rational_field) (a,b) /\
       b = ring_1(finite_adele_ring(ring_of_integers rational_field)) /\
       &0 < rat_idele_arch_coord (a,b)
       ==> chi (a,b) = Cx(&1)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[finite_order_hecke_character; hecke_character] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`n:num`; `a:(real->complex)->complex`;
                   `b:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
                  lemma_root) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    MP_TAC(ISPECL [`unit_group(adele_ring rational_field)`;
                   `unit_group complex_ring`;
                   `chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`]
                  GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`w:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                               `n:num`]) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW; UNIT_GROUP;
                    IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]) in
  let lemma_adj_chi = prove
   (`!(chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
      N (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ~(N = 0) /\
       hecke_admits_modulus rational_field chi
         (ideal_generated (ring_of_integers rational_field) {&N:real}) /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                &0) /\
       (rat_idele_unit_residue N
         (ring_1(infinite_adele_ring rational_field),u) == &1) (mod &N)
       ==> chi (ring_1(infinite_adele_ring rational_field),u) = Cx(&1)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[hecke_admits_modulus] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FST] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ring_unit (adele_ring rational_field)
                      (ring_1(infinite_adele_ring rational_field),
                       (u:(real->bool)->(num->real->bool)#(num->real->bool)->
                          bool))`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                   NOT_IN_EMPTY] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS];
      MATCH_MP_TAC lemma_adj_one THEN ASM_REWRITE_TAC[]]) in
  let lemma_ring_cancel = prove
   (`!(r:A ring) d s.
       ring_unit r d /\ s IN ring_carrier r
       ==> ring_mul r d (ring_mul r s (ring_inv r d)) = s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier r /\ ring_inv r d IN ring_carrier r /\
                  ring_mul r d (ring_inv r d) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL_SYM; RING_MUL_ASSOC; RING_MUL_LID]) in
  let lemma_unit_split = prove
     (`!x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
         ring_unit (adele_ring rational_field) x
         ==> ?u. ring_unit (finite_adele_ring(ring_of_integers
           rational_field)) u
             /\
                 (!P. prime_ideal (ring_of_integers rational_field) P /\
                      ~(P = {ring_0(ring_of_integers rational_field)})
                      ==> finite_adele_valuation (ring_of_integers
            rational_field)
                            P u = &0) /\
                 (!P. prime_ideal (ring_of_integers rational_field) P /\
                      ~(P = {ring_0(ring_of_integers rational_field)})
                      ==> rat_idele_unit_at P x = u P) /\
                 SND x =
                 ring_mul (finite_adele_ring(ring_of_integers rational_field))
                   (finite_adele_map (ring_of_integers rational_field,
                                      rational_field) I
                      (rat_idele_normalizer x)) u`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `!z:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
          ring_unit (adele_ring rational_field) z ==> ring_unit
              (finite_adele_ring(ring_of_integers rational_field)) (SND z)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                     `ideal_generated (ring_of_integers rational_field)
                        {&2:real}`] RAT_IDELE_NORMALIZER_VALUATION) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN MESON_TAC[PRIME_2];
        STRIP_TAC] THEN
      SUBGOAL_THEN
       `ring_unit (finite_adele_ring(ring_of_integers rational_field))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
             (rat_idele_normalizer(x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_unit (adele_ring rational_field)
            (adele_map rational_field (rat_idele_normalizer(x:((real->complex)->
                complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))))`
        MP_TAC THENL
         [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
          EXISTS_TAC `rational_field` THEN
          SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_ADELE_MAP;
                       NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                   FIELD_UNIT; FIELD_RATIONAL_FIELD] THEN
          ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
          DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
          REWRITE_TAC[adele_map]];
        ALL_TAC] THEN
      ABBREV_TAC
       `d = finite_adele_map (ring_of_integers rational_field,rational_field) I
              (rat_idele_normalizer(x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))` THEN
      SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers
        rational_field))
          (SND(x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))`
                ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers rational_field))
          (SND(x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool)))
            (ring_inv
                (finite_adele_ring(ring_of_integers rational_field)) d)` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
        X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                       `SND(x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`;
            `ring_inv
                (finite_adele_ring(ring_of_integers rational_field)) d`]
                      FINITE_ADELE_VALUATION_MUL) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
           RING_UNIT_IN_CARRIER;
                       RING_INV] THEN
          CONJ_TAC THEN MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
          ASM_SIMP_TAC[ETA_AX; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                       RING_UNIT_INV];
          DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                       `d:(real->bool)->(num->real->bool)#(num->real->bool)->
                           bool`]
                      FINITE_ADELE_VALUATION_INV) THEN
        ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
        DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "d" THEN
        MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                       `I:real->real`; `P:real->bool`;
                       `rat_idele_normalizer(x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`]
                      FINITE_ADELE_VALUATION_MAP) THEN
        ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
          RATIONAL_FIELD_CLAUSES;
                     IN_ELIM_THM; RAT_IDELE_NORMALIZER_VALUATION] THEN
        INT_ARITH_TAC;
        X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[FINITE_ADELE_RING_MUL_INV_AT; rat_idele_unit_at; ring_div];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemma_ring_cancel THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]) in
  let lemma_coord_nz = prove
   (`!x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ring_unit (adele_ring rational_field) x
       ==> ~(rat_idele_arch_coord x = &0)`,
        REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
                    RING_UNIT_INFINITE_ADELE_RING] THEN
        MAP_EVERY X_GEN_TAC
         [`a:(real->complex)->complex`;
          `b:(real->bool)->(num->real->bool)#(num->real->bool)->bool`] THEN
        REWRITE_TAC[rat_idele_arch_coord] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP INFINITE_ADELE_IM_CX_EMBEDDING) THEN
        FIRST_X_ASSUM(MP_TAC o
          SPEC `RESTRICTION (ring_carrier rational_field) Cx`) THEN
        REWRITE_TAC[RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; COMPLEX_EQ; RE_CX;
                    IM_CX] THEN
        CONV_TAC TAUT) in
  let lemma_decomp = prove
   (`!x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ring_unit (adele_ring rational_field) x
       ==> ?q (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
            (z:((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
             rational q /\ ~(q = &0) /\
             ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
             (!P. prime_ideal (ring_of_integers rational_field) P /\
                  ~(P = {ring_0(ring_of_integers rational_field)})
                  ==> finite_adele_valuation (ring_of_integers rational_field)
                        P u = &0) /\
             (!P. prime_ideal (ring_of_integers rational_field) P /\
                  ~(P = {ring_0(ring_of_integers rational_field)})
                  ==> rat_idele_unit_at P x = u P) /\
             ring_unit (adele_ring rational_field) z /\
             SND z = ring_1(finite_adele_ring(ring_of_integers
            rational_field)) /\
             &0 < rat_idele_arch_coord z /\
             x = ring_mul (adele_ring rational_field)
                   (ring_mul (adele_ring rational_field)
                      (adele_map rational_field q)
                      (ring_1(infinite_adele_ring rational_field),u)) z`,
    GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC `q = rat_idele_normalizer (x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))` THEN
    MP_TAC(ISPECL [`x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                   `ideal_generated (ring_of_integers rational_field)
                      {&2:real}`] RAT_IDELE_NORMALIZER_VALUATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN MESON_TAC[PRIME_2];
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    MP_TAC(ISPEC `x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
                 lemma_unit_split) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
                 RAT_IDELE_ARCH_SIGN_NORMALIZER_POS) THEN
    MP_TAC(ISPEC `x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
                 lemma_coord_nz) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(!p p':((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        SND(ring_mul (adele_ring rational_field) p p') =
        ring_mul (finite_adele_ring(ring_of_integers rational_field))
          (SND p) (SND p')) /\
      (!p:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) p
        ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
              (SND p) /\
            SND p IN ring_carrier
              (finite_adele_ring(ring_of_integers rational_field)))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; RING_UNIT_PROD_RING]
       THEN
      SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring rational_field) (adele_map rational_field q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `rational_field` THEN
      SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_ADELE_MAP;
               NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
               FIELD_RATIONAL_FIELD] THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring rational_field)
        (ring_1(infinite_adele_ring rational_field),
         (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `rat_idele_arch_coord (adele_map rational_field q) = q /\
      rat_idele_arch_coord (ring_1(infinite_adele_ring rational_field),
         (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) = &1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[rat_idele_arch_coord; adele_map; infinite_adele_map;
                  INFINITE_ADELE_RING; RESTRICTION;
                  RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RE_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(ring_mul (adele_ring rational_field) (adele_map rational_field q)
            (ring_1(infinite_adele_ring rational_field),(u:(real->bool)->(num
            ->real->bool)#(num->real->bool)->bool))) =
      SND(x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_map]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring rational_field)
           (ring_mul (adele_ring rational_field) (adele_map rational_field q)
            (ring_1(infinite_adele_ring rational_field),(u:(real->bool)->(num
            ->real->bool)#(num->real->bool)->bool)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring rational_field)
        (ring_mul (adele_ring rational_field) (x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))
          (ring_inv (adele_ring rational_field) (ring_mul (adele_ring
            rational_field) (adele_map rational_field q)
            (ring_1(infinite_adele_ring rational_field),(u:(real->bool)->(num
            ->real->bool)#(num->real->bool)->bool))))) /\
      ring_mul (adele_ring rational_field) (ring_mul (adele_ring
        rational_field) (adele_map rational_field q)
            (ring_1(infinite_adele_ring rational_field),(u:(real->bool)->(num
            ->real->bool)#(num->real->bool)->bool)))
        (ring_mul (adele_ring rational_field) x
          (ring_inv (adele_ring rational_field) (ring_mul (adele_ring
            rational_field) (adele_map rational_field q)
            (ring_1(infinite_adele_ring rational_field),(u:(real->bool)->(num
            ->real->bool)#(num->real->bool)->bool))))) = x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
        MATCH_MP_TAC lemma_ring_cancel THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`q:real`; `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `ring_mul (adele_ring rational_field)
         (x:((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))
         (ring_inv (adele_ring rational_field)
           (ring_mul (adele_ring rational_field) (adele_map rational_field q)
             (ring_1(infinite_adele_ring rational_field),
              (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool))))`]
    THEN
    ABBREV_TAC
     `y = ring_mul (adele_ring rational_field) (adele_map rational_field q)
            (ring_1(infinite_adele_ring rational_field),(u:(real->bool)->(num
            ->real->bool)#(num->real->bool)->bool))` THEN
    ABBREV_TAC
     `z = ring_mul (adele_ring rational_field) (x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))
            (ring_inv (adele_ring rational_field) y)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `!a b. ring_unit (finite_adele_ring(ring_of_integers rational_field)) a
         /\
              b IN ring_carrier(finite_adele_ring(ring_of_integers
            rational_field)) /\
              ring_mul (finite_adele_ring(ring_of_integers rational_field)) a
            b = a
              ==> b = ring_1(finite_adele_ring(ring_of_integers
            rational_field))`
      MATCH_MP_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM
         `ring_mul (finite_adele_ring(ring_of_integers rational_field))
            (ring_inv (finite_adele_ring(ring_of_integers rational_field))
            a)`) THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                     RING_MUL_LINV; RING_MUL_LID];
        EXISTS_TAC `SND(y:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))` THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rat_idele_arch_sign]) THEN
    MP_TAC(ISPECL [`y:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
                   `z:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
                  RAT_IDELE_ARCH_COORD_MUL) THEN
    MP_TAC(ISPECL [`adele_map rational_field q`;
                   `(ring_1(infinite_adele_ring rational_field),(u:(real->bool)
            ->(num->real->bool)#(num->real->bool)->bool))`]
                  RAT_IDELE_ARCH_COORD_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN SUBST_ALL_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (free_in
      `rat_idele_arch_coord (z:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))` o concl)))
          THEN
    REWRITE_TAC[REAL_MUL_POS_LT; REAL_ENTIRE; REAL_MUL_RID] THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC) in
  let lemma_chi_res_one = prove
   (`!(chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
      N (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
       finite_order_hecke_character rational_field chi /\ ~(N = 0) /\
       hecke_admits_modulus rational_field chi
         (ideal_generated (ring_of_integers rational_field) {&N:real}) /\
       ring_unit (adele_ring rational_field) x /\
       (rat_idele_unit_residue N x == &1) (mod &N)
       ==> chi x = Cx(&1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
                 lemma_decomp) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:real` (X_CHOOSE_THEN
      `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
      (X_CHOOSE_THEN `z:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`
       STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o check ((=) `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)` o
           lhs o concl)) THEN
    SUBGOAL_THEN
     `rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),u) =
      rat_idele_unit_residue N (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RAT_IDELE_UNIT_RESIDUE_EQ THEN X_GEN_TAC `P:real->bool` THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RAT_IDELE_UNIT_AT_FINITE_UNIT; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
                   `N:num`;
                   `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
                  lemma_adj_chi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
                   `FST(z:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`;
                   `SND(z:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))`]
                  lemma_chi_root) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring rational_field) (adele_map rational_field q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `rational_field` THEN
      SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_ADELE_MAP;
               NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
               FIELD_RATIONAL_FIELD] THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring rational_field)
        (ring_1(infinite_adele_ring rational_field),
         (u:(real->bool)->(num->real->bool)#(num->real->bool)->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      ALL_TAC] THEN
    UNDISCH_TAC `finite_order_hecke_character rational_field
      (chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)`
    THEN
    REWRITE_TAC[finite_order_hecke_character; hecke_character;
                group_homomorphism; UNIT_GROUP; IN_ELIM_THM;
                COMPLEX_RING_CLAUSES; principal_ideles; IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
                  (adele_map rational_field q) = Cx(&1)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `q:real` THEN
      ASM_SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                   IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; COMPLEX_MUL_LID]) in
  let lemma_patch = prove
   (`!(r:A ring) (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) S.
       ring_unit (finite_adele_ring r) a
       ==> ring_unit (finite_adele_ring r)
            (RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
              (\P. if P IN S then a P
                   else ring_1(fraction_ring(adic_completion_ring r P))))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM]
      THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM IN] THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_UNIT_1];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPEC
       `subring_generated (fraction_ring (adic_completion_ring r (P:A->bool)))
         (IMAGE (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
                (ring_carrier (adic_completion_ring r P)))` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[]]) in
  let lemma_val_m = prove
   (`!(m:num) (P:real->bool).
       ~(m = 0) /\ prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0(ring_of_integers rational_field)}) /\ ~((&m:real) IN P)
       ==> finite_adele_valuation (ring_of_integers rational_field) P
            (finite_adele_map (ring_of_integers rational_field,rational_field)
              I (&m:real)) = &0`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MAP o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                      RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; REAL_OF_NUM_EQ] THEN
      REWRITE_TAC[RATIONAL_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`; `&m:real`]
                  DEDEKIND_VALUATION_IMAGE) THEN
    REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
                      RAT_IDELE_ADIC_OPS; REAL_OF_NUM_EQ] THEN
      ASM_SMT_TAC[field_of_fractions; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                   `ideal_generated (ring_of_integers rational_field)
                      {&m:real}`] IDEAL_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                    RING_IDEAL_IDEAL_GENERATED] THEN
    SUBGOAL_THEN `(&m:real) IN ring_carrier(ring_of_integers rational_field)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `(IN) (&m:real)`) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING; RAT_IDELE_ADIC_OPS;
                   REAL_OF_NUM_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL_EQ; PRIME_IMP_RING_IDEAL] THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_SING] THEN ASM_MESON_TAC[]) in
  let lemma_crt_unit = prove
   (`!(m:num) (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ~(m = 0) /\
       v = RESTRICTION {P | prime_ideal (ring_of_integers rational_field) P /\
                            ~(P = {ring_0(ring_of_integers rational_field)})}
            (\P. if P IN {P | ~((&m:real) IN P)}
                 then finite_adele_map (ring_of_integers rational_field,
                        rational_field) I (&m:real) P
                 else ring_1(fraction_ring(adic_completion_ring
                        (ring_of_integers rational_field) P)))
       ==> ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
           (!P. prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)})
                ==> finite_adele_valuation (ring_of_integers rational_field) P v
                    = &0) /\
           (!P. prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)}) /\
                ~((&m:real) IN P)
                ==> v P = finite_adele_map (ring_of_integers rational_field,
                            rational_field) I (&m:real) P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
           (&m:real))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `rational_field` THEN
      SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
               RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; FIELD_UNIT;
               FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lemma_patch THEN
      ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!a b:(real->bool)->(num->real->bool)#(num->real->bool)->bool.
          a P = b P
          ==> finite_adele_valuation (ring_of_integers rational_field) P a =
              finite_adele_valuation (ring_of_integers rational_field) P b`
      ASSUME_TAC THENL [SIMP_TAC[finite_adele_valuation]; ALL_TAC] THEN
      ASM_CASES_TAC `(&m:real) IN P` THENL
       [TRANS_TAC EQ_TRANS
         `finite_adele_valuation (ring_of_integers rational_field) P
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; FINITE_ADELE_RING];
          ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1;
                       RATIONAL_INTEGERS_DEDEKIND_FRACTIONS]];
        TRANS_TAC EQ_TRANS
         `finite_adele_valuation (ring_of_integers rational_field) P
            (finite_adele_map (ring_of_integers rational_field,rational_field) I
               (&m:real))` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
          MATCH_MP_TAC lemma_val_m THEN ASM_REWRITE_TAC[]]];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]) in
  let lemma_res_m = prove
   (`!(N:num) (m:num)
      (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ~(N = 0) /\ coprime(m:num,N:num) /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P v
                = &0) /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)}) /\
            ~((&m:real) IN P)
            ==> v P = finite_adele_map (ring_of_integers rational_field,
                        rational_field) I (&m:real) P)
       ==> (rat_idele_unit_residue N
              (ring_1(infinite_adele_ring rational_field),v) == &m)
           (mod &N)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC INT_CONG_PRIME_POWERS THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM INT_CONG_LREM] THEN
    MP_TAC(SPECL [`N:num`;
      `v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `p:num`] RAT_IDELE_UNIT_RESIDUE_REM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p:real}) /\
      ~(ideal_generated (ring_of_integers rational_field) {&p:real} =
        {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((&m:real) IN
        ideal_generated (ring_of_integers rational_field) {&p:real})`
    ASSUME_TAC THENL
     [SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ;
               RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
      REWRITE_TAC[ring_divides; RAT_IDELE_ADIC_OPS;
                  RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 <= (z:real)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`&p:real`; `z:real`] (CONJUNCT1 REAL_LE_MUL_EQ)) THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_POS] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ; REAL_POS];
        ALL_TAC] THEN
      MP_TAC(SPEC `z:real` INTEGER_POS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
      SUBGOAL_THEN `(p:num) divides m` ASSUME_TAC THENL
       [REWRITE_TAC[divides] THEN EXISTS_TAC `k:num` THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[COPRIME_DIVISORS; COPRIME_REFL; PRIME_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_of_int(rat_idele_unit_residues N
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p) IN
      rat_idele_unit_int_at
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_1(infinite_adele_ring rational_field),v) (index p N)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(SPECL
        [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
         `p:num`; `index p N`] RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN
      REWRITE_TAC[rat_idele_unit_padic_at] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
      [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
       `ideal_generated (ring_of_integers rational_field) {&p:real}`]
      RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `rat_idele_unit_int_at
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) =
      adic_completion_ring_map (ring_of_integers rational_field)
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (&m:real)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `adic_completion_ring_map (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real})
          (&m:real) IN
        ring_carrier(adic_completion_ring (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real}))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers rational_field`;
          `ideal_generated (ring_of_integers rational_field) {&p:real}`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        SIMP_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
                 IN_ELIM_THM];
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPEC
        `adic_completion_ring (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real})`
        RING_FRACTIONATE_REGULAR_INJ) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
        `I:real->real`;
        `ideal_generated (ring_of_integers rational_field) {&p:real}`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; I_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      SIMP_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
               IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `index p N`; `&m:int`;
      `rat_idele_unit_residues N
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p`]
      RAT_IDEAL_POW_COSET_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `real_of_int(rat_idele_unit_residues N
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p) IN
      rat_idele_unit_int_at
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_1(infinite_adele_ring rational_field),v) (index p N)` THEN
    ASM_REWRITE_TAC[adic_completion_ring_map] THEN BETA_TAC THEN
    REWRITE_TAC[]) in
  let lemma_crt_idele = prove
   (`!(N:num) (m:num).
       ~(N = 0) /\ coprime(m:num,N:num)
       ==> ?y. ring_unit (adele_ring rational_field) y /\
               (rat_idele_unit_residue N y == &m) (mod &N)`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
     [EXISTS_TAC `ring_1(adele_ring rational_field)` THEN
      REWRITE_TAC[RING_UNIT_1] THEN
      UNDISCH_TAC `coprime(m:num,N:num)` THEN ASM_REWRITE_TAC[COPRIME_0] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_CONG_MOD_1];
      ALL_TAC] THEN
    ABBREV_TAC
     `v = RESTRICTION {P | prime_ideal (ring_of_integers rational_field) P /\
                           ~(P = {ring_0(ring_of_integers rational_field)})}
           (\P. if P IN {P | ~((&m:real) IN P)}
                then finite_adele_map (ring_of_integers rational_field,
                       rational_field) I (&m:real) P
                else ring_1(fraction_ring(adic_completion_ring
                       (ring_of_integers rational_field) P)))` THEN
    MP_TAC(SPECL [`m:num`;
      `v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
      lemma_crt_unit) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `(ring_1(infinite_adele_ring rational_field),
      v:(real->bool)->(num->real->bool)#(num->real->bool)->bool)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      MATCH_MP_TAC lemma_res_m THEN ASM_REWRITE_TAC[]]) in
  let lemma_res_inv = prove
   (`!N (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
       ~(N = 0) /\ ring_unit (adele_ring rational_field) x
       ==> (rat_idele_unit_residue N x *
            rat_idele_unit_residue N (ring_inv (adele_ring rational_field) x)
            == &1) (mod &N)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_1(adele_ring rational_field) =
      (ring_1(infinite_adele_ring rational_field),
       ring_1(finite_adele_ring(ring_of_integers rational_field)))`
    ASSUME_TAC THENL [REWRITE_TAC[adele_ring; PROD_RING]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
      `ring_inv (adele_ring rational_field) x`] RAT_IDELE_UNIT_RESIDUE_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; RING_UNIT_IN_CARRIER] THEN
    MP_TAC(SPEC `N:num` RAT_IDELE_UNIT_RESIDUE_ONE) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[INT_CONG_SYM; INT_CONG_TRANS]) in
  let lemma_chi_eq = prove
   (`!(chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
      N (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) y.
       finite_order_hecke_character rational_field chi /\ ~(N = 0) /\
       hecke_admits_modulus rational_field chi
         (ideal_generated (ring_of_integers rational_field) {&N:real}) /\
       ring_unit (adele_ring rational_field) x /\
       ring_unit (adele_ring rational_field) y /\
       (rat_idele_unit_residue N x == rat_idele_unit_residue N y) (mod &N)
       ==> chi x = chi y`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
      `N:num`; `ring_mul (adele_ring rational_field) x
                  (ring_inv (adele_ring rational_field) y)`]
      lemma_chi_res_one) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
      MP_TAC(SPECL [`N:num`; `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
        `ring_inv (adele_ring rational_field) y`] RAT_IDELE_UNIT_RESIDUE_MUL)
          THEN
      MP_TAC(SPECL [`N:num`; `y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
        lemma_res_inv) THEN
      ASM_SIMP_TAC[RING_UNIT_INV] THEN
      UNDISCH_TAC `(rat_idele_unit_residue N x == rat_idele_unit_residue N y)
                   (mod &N)` THEN
      MESON_TAC[INTEGER_RULE
       `!a b c d n:int. (a == b) (mod n) ==> (b * c == &1) (mod n) ==>
                       (d == a * c) (mod n) ==> (d == &1) (mod n)`];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`adele_ring rational_field`;
      `y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
      `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
      lemma_ring_cancel) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    SUBGOAL_THEN
     `group_homomorphism (unit_group(adele_ring rational_field),
                          unit_group complex_ring)
       (chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)`
    MP_TAC THENL
     [ASM_SMT_TAC[finite_order_hecke_character; hecke_character];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
      `ring_mul (adele_ring rational_field) x
         (ring_inv (adele_ring rational_field) y)`] o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID]) in
  let lemma_res_coprime = prove
   (`!N (x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)).
       ~(N = 0) /\ ring_unit (adele_ring rational_field) x
       ==> &(num_of_int(rat_idele_unit_residue N x rem &N)) =
           rat_idele_unit_residue N x rem &N /\
           coprime(num_of_int(rat_idele_unit_residue N x rem &N),N)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
      lemma_res_inv) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= rat_idele_unit_residue N x rem &N` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; num_coprime] THEN
    REWRITE_TAC[INT_REM_DIV] THEN
    SPEC_TAC(`rat_idele_unit_residue N x div &N`,`q:int`) THEN
    SPEC_TAC(`rat_idele_unit_residue N
                (ring_inv (adele_ring rational_field) x)`,`b:int`) THEN
    SPEC_TAC(`rat_idele_unit_residue N x`,`a:int`) THEN
    SPEC_TAC(`&N:int`,`n:int`) THEN
    CONV_TAC INTEGER_RULE) in
  prove
   (`!(chi:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
     (N:num).
          finite_order_hecke_character rational_field chi /\ ~(N = 0) /\
          hecke_admits_modulus rational_field chi
           (ideal_generated (ring_of_integers rational_field) {&N:real})
          ==> ?c:num->complex.
                  dirichlet_character N c /\
                  !x. x IN group_carrier(unit_group(adele_ring rational_field))
                      ==> dirichlet_idele_char N c x = chi x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism (unit_group(adele_ring rational_field),
                          unit_group complex_ring)
       (chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)`
    MP_TAC THENL
     [ASM_SMT_TAC[finite_order_hecke_character; hecke_character];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nz") (LABEL_TAC "mul" o last o
      CONJUNCTS)) THEN
    ABBREV_TAC
     `ys = \n. @y:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
             ring_unit (adele_ring rational_field) y /\
             (rat_idele_unit_residue N y == &n) (mod &N)` THEN
    SUBGOAL_THEN
     `!n. coprime(n:num,N:num)
          ==> ring_unit (adele_ring rational_field)
                ((ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) n) /\
              (rat_idele_unit_residue N (ys n) == &n) (mod &N)`
    (LABEL_TAC "ys") THENL
     [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "ys" THEN BETA_TAC THEN
      CONV_TAC SELECT_CONV THEN MATCH_MP_TAC lemma_crt_idele THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) n.
        ring_unit (adele_ring rational_field) x /\ coprime(n:num,N:num) /\
        (rat_idele_unit_residue N x == &n) (mod &N)
        ==> (chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
             ((ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) n) =
            chi x`
    (LABEL_TAC "h5") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma_chi_eq THEN
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[INT_CONG_SYM; INT_CONG_TRANS];
      ALL_TAC] THEN
    EXISTS_TAC `\n. if coprime(n:num,N:num)
                    then complex_inv(chi((ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) n))
                    else Cx(&0)` THEN
    REWRITE_TAC[dirichlet_character; dirichlet_idele_char] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN BETA_TAC THEN
      SUBGOAL_THEN `coprime(n + N:num,N:num) <=> coprime(n:num,N:num)`
        ASSUME_TAC THENL
       [CONV_TAC NUMBER_RULE; ASM_REWRITE_TAC[]] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "h5" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      USE_THEN "ys" (fun th -> MP_TAC(CONJUNCT2(MP (SPEC `n:num` th)
        (ASSUME `coprime(n:num,N:num)`)))) THEN CONV_TAC INTEGER_RULE;
      X_GEN_TAC `n:num` THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_INV_EQ_0] THEN ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN BETA_TAC THEN
      REWRITE_TAC[COPRIME_LMUL] THEN
      ASM_CASES_TAC `coprime(m:num,N:num)` THEN ASM_CASES_TAC `coprime(n:num,
        N:num)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_INV_MUL] THEN AP_TERM_TAC THEN
      USE_THEN "ys" (fun th -> MP_TAC(MP (SPEC `n:num` th)
        (ASSUME `coprime(n:num,N:num)`))) THEN
      USE_THEN "ys" (fun th -> MP_TAC(MP (SPEC `m:num` th)
        (ASSUME `coprime(m:num,N:num)`))) THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(chi:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
        (ring_mul (adele_ring rational_field)
        ((ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) m)
        (ys n))` THEN
      CONJ_TAC THENL
       [USE_THEN "h5" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_UNIT_MUL; COPRIME_LMUL] THEN
        MP_TAC(SPECL [`N:num`;
          `(ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) m`;
          `(ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) n`]
          RAT_IDELE_UNIT_RESIDUE_MUL) THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
        UNDISCH_TAC `(rat_idele_unit_residue N
          ((ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) m) == &m)
          (mod &N)` THEN
        UNDISCH_TAC `(rat_idele_unit_residue N
          ((ys:num->((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)) n) == &n)
          (mod &N)` THEN
        CONV_TAC INTEGER_RULE;
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)` THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `x:((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
        lemma_res_coprime) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `k = num_of_int(rat_idele_unit_residue N x rem &N)` THEN
      STRIP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[COMPLEX_INV_INV] THEN
      USE_THEN "h5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INT_CONG_RREM; INT_CONG_REFL]]);;

(* C5 FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR: every                         *)
(* finite-order Hecke character of rational_field is the idele               *)
(* character of a Dirichlet character.                                       *)
let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR = prove
 (`!(chi:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex).
        finite_order_hecke_character rational_field chi
        ==> ?(N:num) (c:num->complex).
                ~(N = 0) /\ dirichlet_character N c /\
                !x. x IN group_carrier(unit_group(adele_ring rational_field))
                    ==> dirichlet_idele_char N c x = chi x`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`chi:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
    `N:num`] FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `c:num->complex`] THEN ASM_REWRITE_TAC[]);;


(* C7 DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR: for a Dirichlet     *)
(* character c mod N and a prime p not dividing N, at the determinant d of   *)
(* the Hecke generator hecke_generator rational_field (p) of                 *)
(* FLT/adelicgl2.ml, chi(d) * |d| = c p / p, where chi =                     *)
(* dirichlet_idele_char N c and |d| = idele_norm rational_field d (the Haar  *)
(* modulus of an idele is its idele norm). The form here holds for every p   *)
(* not dividing N. The local lemmas: lemma_hdet (d = uniformizer_idele       *)
(* rational_field (p)), lemma_unorm (its idele norm is 1 / p), lemma_vx,     *)
(* lemma_yv and lemma_chiu (chi(d) = c p, through the unit (1, p * inv(SND   *)
(* d)) of residue p mod N and the principal idele of p). lemma_res_m is a    *)
(* copy of a local lemma of C3-C5, lemma_char and lemma_val_char are copies  *)
(* of local lemmas of C1, lemma_vmul is a copy of                            *)
(* FINITE_ADELE_VALUATION_MUL_UNIT of FLT/automorphic.ml and lemma_vcomp a   *)
(* copy of FINITE_ADELE_VALUATION_COMPONENT of FLT/idelic_compositum.ml      *)
(* (neither file is loaded here).                                            *)
let DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR =
  let lemma_hdet = prove
   (`!(k:A ring) (P:A->bool).
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k})
       ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
           uniformizer_idele k P`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(hecke_generator (k:A ring) P)$1$1 IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(hecke_generator (k:A ring) P)$1$2 = ring_0(adele_ring k) /\
      (hecke_generator k P)$2$1 = ring_0(adele_ring k) /\
      (hecke_generator k P)$2$2 = ring_1(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
               LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
      REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                  finite_adele_splice; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO] THEN
    SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[uniformizer_idele; PAIR_EQ; finite_adele_splice;
                FINITE_ADELE_RING; RESTRICTION_EXTENSION;
                CONJUNCT1 RING_OF_INTEGERS] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]) in
  let lemma_unorm = prove
   (`!p. prime p
         ==> idele_norm rational_field
               (uniformizer_idele rational_field
                 (ideal_generated (ring_of_integers rational_field)
                     {&p:real})) =
             inv(&p:real)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `subfield_generated rational_field {} =
         rational_field`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`real_ring`; `{}:real->bool`]
        PRIME_SUBFIELD_SUBFIELD_GENERATED) THEN
      REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num rational_field p = &p:real` ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RATIONAL_FIELD_PRIME_SUBFIELD_EQ]
      THEN REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; REAL_RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `&p:int`]
      RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; INT_OF_NUM_EQ;
                 PRIME_IMP_NZ; RING_OF_INT_OF_NUM; EXTENSION_DEGREE_REFL;
                 FIELD_RATIONAL_FIELD; INT_ABS_NUM; NUM_OF_INT_OF_NUM; EXP_1]
    THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`;
                   `ideal_generated (ring_of_integers rational_field)
                       {&p:real}`]
      IDELE_NORM_UNIFORMIZER_IDELE) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `ring_0 rational_field = ring_0(ring_of_integers
        rational_field)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]) in
  let lemma_res_m = prove
   (`!(N:num) (m:num)
      (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
       ~(N = 0) /\ coprime(m:num,N:num) /\
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P v
                = &0) /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)}) /\
            ~((&m:real) IN P)
            ==> v P = finite_adele_map (ring_of_integers rational_field,
                        rational_field) I (&m:real) P)
       ==> (rat_idele_unit_residue N
              (ring_1(infinite_adele_ring rational_field),v) == &m)
           (mod &N)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC INT_CONG_PRIME_POWERS THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM INT_CONG_LREM] THEN
    MP_TAC(SPECL [`N:num`;
      `v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
      `p:num`] RAT_IDELE_UNIT_RESIDUE_REM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p:real}) /\
      ~(ideal_generated (ring_of_integers rational_field) {&p:real} =
        {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((&m:real) IN
        ideal_generated (ring_of_integers rational_field) {&p:real})`
    ASSUME_TAC THENL
     [SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ;
               RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
      REWRITE_TAC[ring_divides; RAT_IDELE_ADIC_OPS;
                  RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 <= (z:real)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`&p:real`; `z:real`] (CONJUNCT1 REAL_LE_MUL_EQ)) THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_POS] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ; REAL_POS];
        ALL_TAC] THEN
      MP_TAC(SPEC `z:real` INTEGER_POS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
      SUBGOAL_THEN `(p:num) divides m` ASSUME_TAC THENL
       [REWRITE_TAC[divides] THEN EXISTS_TAC `k:num` THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[COPRIME_DIVISORS; COPRIME_REFL; PRIME_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_of_int(rat_idele_unit_residues N
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p) IN
      rat_idele_unit_int_at
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_1(infinite_adele_ring rational_field),v) (index p N)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(SPECL
        [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
         `p:num`; `index p N`] RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN
      REWRITE_TAC[rat_idele_unit_padic_at] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
      [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
       `ideal_generated (ring_of_integers rational_field) {&p:real}`]
      RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `rat_idele_unit_int_at
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) =
      adic_completion_ring_map (ring_of_integers rational_field)
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (&m:real)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `adic_completion_ring_map (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real})
          (&m:real) IN
        ring_carrier(adic_completion_ring (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real}))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers rational_field`;
          `ideal_generated (ring_of_integers rational_field) {&p:real}`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        SIMP_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
                 IN_ELIM_THM];
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPEC
        `adic_completion_ring (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real})`
        RING_FRACTIONATE_REGULAR_INJ) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
        `I:real->real`;
        `ideal_generated (ring_of_integers rational_field) {&p:real}`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; I_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      SIMP_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
               IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `index p N`; `&m:int`;
      `rat_idele_unit_residues N
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p`]
      RAT_IDEAL_POW_COSET_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `real_of_int(rat_idele_unit_residues N
        (ring_1(infinite_adele_ring rational_field),
         v:(real->bool)->(num->real->bool)#(num->real->bool)->bool) p) IN
      rat_idele_unit_int_at
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_1(infinite_adele_ring rational_field),v) (index p N)` THEN
    ASM_REWRITE_TAC[adic_completion_ring_map] THEN BETA_TAC THEN
    REWRITE_TAC[]) in
  let lemma_char = prove
   (`!p. prime p
         ==> ring_char(quotient_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field)
                 {&p:real})) = p`,
    (* Library/rational_field.ml *)
    ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR) in
  let lemma_val_char = prove
   (`!P Q. prime_ideal (ring_of_integers rational_field) P /\
           ~(P = {ring_0(ring_of_integers rational_field)}) /\
           prime_ideal (ring_of_integers rational_field) Q /\
           ~(Q = {ring_0(ring_of_integers rational_field)})
           ==> dedekind_valuation (ring_of_integers rational_field,
               rational_field)
                 I P (&(ring_char(quotient_ring
                         (ring_of_integers rational_field) Q))) =
               if Q = P then &1 else &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?q. prime q /\
                      Q = ideal_generated (ring_of_integers rational_field)
                            {&q:real}`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_char(quotient_ring (ring_of_integers rational_field) Q) = q`
    SUBST1_TAC THENL [ASM_MESON_TAC[lemma_char]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`; `&q:real`]
                  DEDEKIND_VALUATION_IMAGE) THEN
    REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
                      RAT_IDELE_ADIC_OPS; REAL_OF_NUM_EQ] THEN
      ASM_SMT_TAC[field_of_fractions; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                    PRIME_IMP_NZ];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (ring_of_integers rational_field) {&q:real} = Q`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                   `Q:real->bool`] IDEAL_VALUATION_PRIME) THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  let lemma_vcomp = prove
   (`!r P (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) y.
          x P = y P
          ==> finite_adele_valuation r P x = finite_adele_valuation r P y`,
    SIMP_TAC[finite_adele_valuation]) in
  let lemma_vx = prove
   (`!p (Q:real->bool).
       prime p /\ prime_ideal (ring_of_integers rational_field) Q /\
       ~(Q = {ring_0(ring_of_integers rational_field)})
       ==> finite_adele_valuation (ring_of_integers rational_field) Q
             (SND(uniformizer_idele rational_field
                   (ideal_generated (ring_of_integers rational_field)
                     {&p:real}))) =
           (if Q = ideal_generated (ring_of_integers rational_field) {&p:real}
            then &1 else &0):int`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_0 rational_field = ring_0(ring_of_integers
        rational_field)`
    ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
    THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field) P /\
      ~(P = {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:real. w IN ring_carrier(ring_of_integers rational_field) /\
               ~(w = ring_0(ring_of_integers rational_field)) /\
               dedekind_valuation (ring_of_integers rational_field,
                                   rational_field) I P w = (&1:int)`
    MP_TAC THENL
     [EXISTS_TAC `&p:real` THEN
      SUBGOAL_THEN `ring_of_num rational_field p = &p:real` ASSUME_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
          [RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
        REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; REAL_RING_OF_NUM];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `&p:int`]
          RING_OF_INT_IN_RING_OF_INTEGERS) THEN
        ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
        REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ]
        THEN
        ASM_MESON_TAC[PRIME_IMP_NZ];
        MP_TAC(SPECL [`P:real->bool`; `P:real->bool`] lemma_val_char) THEN
        MP_TAC(SPEC `p:num` lemma_char) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[uniformizer_idele] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    SPEC_TAC(`@w:real. w IN ring_carrier(ring_of_integers rational_field) /\
                 ~(w = ring_0(ring_of_integers rational_field)) /\
                 dedekind_valuation (ring_of_integers rational_field,
                                     rational_field) I P w = (&1:int)`,
             `w:real`) THEN
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SND] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `finite_adele_valuation (ring_of_integers rational_field) P
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
           (w:real))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC lemma_vcomp THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
        W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MAP o
          lhand o snd) THEN
        ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
        ANTS_TAC THENL
         [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; SIMP_TAC[]]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `finite_adele_valuation (ring_of_integers rational_field) Q
         (ring_1(finite_adele_ring(ring_of_integers rational_field)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC lemma_vcomp THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; FINITE_ADELE_RING];
        ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1;
                     RATIONAL_INTEGERS_DEDEKIND_FRACTIONS]]]) in
  let lemma_vmul = prove
   (`!(r:A ring) P a b.
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       ring_unit (finite_adele_ring r) a /\ ring_unit (finite_adele_ring r) b
       ==> finite_adele_valuation r P (ring_mul (finite_adele_ring r) a b) =
           finite_adele_valuation r P a + finite_adele_valuation r P b`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO]) in
  let lemma_yv = prove
   (`!p. prime p
         ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
               (ring_mul (finite_adele_ring(ring_of_integers rational_field))
                 (finite_adele_map (ring_of_integers rational_field,
                                    rational_field) I (&p:real))
                 (ring_inv (finite_adele_ring(ring_of_integers rational_field))
                   (SND(uniformizer_idele rational_field
                     (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))) /\
             (!Q. prime_ideal (ring_of_integers rational_field) Q /\
                  ~(Q = {ring_0(ring_of_integers rational_field)})
                  ==> finite_adele_valuation (ring_of_integers rational_field) Q
                       (ring_mul
                         (finite_adele_ring(ring_of_integers rational_field))
                         (finite_adele_map (ring_of_integers rational_field,
                                            rational_field) I (&p:real))
                         (ring_inv
                           (finite_adele_ring(ring_of_integers rational_field))
                           (SND(uniformizer_idele rational_field
                             (ideal_generated (ring_of_integers rational_field)
                               {&p:real}))))) = &0) /\
             (!Q. prime_ideal (ring_of_integers rational_field) Q /\
                  ~(Q = {ring_0(ring_of_integers rational_field)}) /\
                  ~((&p:real) IN Q)
                  ==> ring_mul
                        (finite_adele_ring(ring_of_integers rational_field))
                        (finite_adele_map (ring_of_integers rational_field,
                                           rational_field) I (&p:real))
                        (ring_inv
                          (finite_adele_ring(ring_of_integers rational_field))
                          (SND(uniformizer_idele rational_field
                            (ideal_generated (ring_of_integers rational_field)
                              {&p:real})))) Q =
                      finite_adele_map (ring_of_integers rational_field,
                                        rational_field) I (&p:real) Q)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `p:num` lemma_vx) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
    THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field) P /\
      ~(P = {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
        ring_unit (adele_ring rational_field) x
        ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
                      (SND x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (SND(uniformizer_idele rational_field P))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `P:real->bool`] lemma_hdet) THEN
      MP_TAC(ISPECL [`rational_field`; `P:real->bool`] HECKE_GENERATOR) THEN
      SUBGOAL_THEN
       `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; GENERAL_LINEAR_GROUP;
                      IN_ELIM_THM] THEN
      STRIP_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field /\
                  ~((&p:real) = ring_0 rational_field)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                  REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (&p:real))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `&p:real`] RING_UNIT_ADELE_MAP) THEN
      ASM_SIMP_TAC[adele_map; adele_ring; RING_UNIT_PROD_RING;
                   NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
                   FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN CONJ_TAC THENL
     [X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[lemma_vmul; RING_UNIT_INV;
                   FINITE_ADELE_VALUATION_INV;
                   RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MAP o
        lhand o lhand o snd) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`Q:real->bool`; `P:real->bool`] lemma_val_char) THEN
      MP_TAC(SPEC `p:num` lemma_char) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_CASES_TAC `Q:real->bool = P` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(Q:real->bool = P)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((&p:real) IN P)` THEN
        EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER; IN_SING; NOT_IN_EMPTY]
          (ISPECL [`ring_of_integers rational_field`; `{&p:real}`]
            IDEAL_GENERATED_INC_GEN)) THEN
        MP_TAC(ISPECL [`rational_field`; `&p:int`]
          RING_OF_INT_IN_RING_OF_INTEGERS) THEN
        SUBGOAL_THEN `ring_of_num rational_field p = &p:real` ASSUME_TAC THENL
         [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
            [RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
          REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; REAL_RING_OF_NUM];
          ASM_REWRITE_TAC[RING_OF_INT_OF_NUM]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_ADELE_RING_MUL_INV_AT] THEN
      REWRITE_TAC[uniformizer_idele; SND] THEN
      SUBGOAL_THEN
       `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `finite_adele_map (ring_of_integers rational_field,rational_field) I
          (&p:real) Q IN
        ring_carrier(fraction_ring(adic_completion_ring
          (ring_of_integers rational_field) Q))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_unit (finite_adele_ring(ring_of_integers rational_field))
            (finite_adele_map (ring_of_integers rational_field,rational_field)
              I (&p:real))` THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
        REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product] THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_INV_1; RING_MUL_RID]]]) in
  let lemma_chiu = prove
   (`!N (c:num->complex) p.
       ~(N = 0) /\ dirichlet_character N c /\ prime p /\ ~(p divides N)
       ==> dirichlet_idele_char N c
             (uniformizer_idele rational_field
               (ideal_generated (ring_of_integers rational_field) {&p:real})) =
           c p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
    THEN
    ABBREV_TAC `fp = finite_adele_map (ring_of_integers rational_field,
                                       rational_field) I (&p:real)` THEN
    ABBREV_TAC `s = SND(uniformizer_idele rational_field P)` THEN
    ABBREV_TAC
     `v = ring_mul (finite_adele_ring(ring_of_integers rational_field))
            (fp:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
            (ring_inv (finite_adele_ring(ring_of_integers rational_field))
               (s:(real->bool)->(num->real->bool)#(num->real->bool)->bool))`
                   THEN
    MP_TAC(SPEC `p:num` lemma_yv) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field) P /\
      ~(P = {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring rational_field) (uniformizer_idele rational_field
         P)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `P:real->bool`] lemma_hdet) THEN
      MP_TAC(ISPECL [`rational_field`; `P:real->bool`] HECKE_GENERATOR) THEN
      SUBGOAL_THEN
       `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; GENERAL_LINEAR_GROUP;
                      IN_ELIM_THM] THEN
      STRIP_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `uniformizer_idele rational_field P =
      (ring_1(infinite_adele_ring rational_field),
       (s:(real->bool)->(num->real->bool)#(num->real->bool)->bool))`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[uniformizer_idele; SND]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (s:(real->bool)->(num->real->bool)#(num->real->bool)->bool) /\
      ring_unit (finite_adele_ring(ring_of_integers rational_field))
        (fp:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_unit (adele_ring rational_field) (uniformizer_idele
           rational_field P)`
      THEN ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "fp" THEN
      SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field /\
                    ~((&p:real) = ring_0 rational_field)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                    REAL_OF_NUM_EQ] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`rational_field`; `&p:real`] RING_UNIT_ADELE_MAP) THEN
      ASM_SIMP_TAC[adele_map; adele_ring; RING_UNIT_PROD_RING;
                   NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
                   FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(rat_idele_unit_residue N
         (ring_1(infinite_adele_ring rational_field),
          (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) ==
       &p) (mod &N)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC lemma_res_m THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC]
         THEN
    SUBGOAL_THEN
     `rat_idele_unit_residue N
        (ring_1(infinite_adele_ring rational_field),
         (fp:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
      rat_idele_unit_residue N (adele_map rational_field (&p))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RAT_IDELE_UNIT_RESIDUE_EQ THEN X_GEN_TAC `Q:real->bool` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `rat_idele_arch_coord (adele_map rational_field (&p)) = &p /\
        rat_idele_arch_coord (ring_1(infinite_adele_ring rational_field),
           (fp:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) = &1`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[rat_idele_arch_coord; adele_map; infinite_adele_map;
                    INFINITE_ADELE_RING; RESTRICTION;
                    RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
        REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RE_CX; RATIONAL_NUM];
        ALL_TAC] THEN
      REWRITE_TAC[rat_idele_unit_at; rat_idele_normalizer;
                  rat_idele_arch_sign] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_map; SND] THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ; REAL_LT_01];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `c:num->complex`] DIRICHLET_IDELE_CHAR_FINITE_ORDER)
    THEN ASM_REWRITE_TAC[finite_order_hecke_character; hecke_character;
                         group_homomorphism; UNIT_GROUP; IN_ELIM_THM;
                         COMPLEX_RING_CLAUSES; principal_ideles; IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `dirichlet_idele_char N c (adele_map rational_field (&p)) = Cx(&1)`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `&p:real` THEN REWRITE_TAC[] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                  REAL_OF_NUM_EQ] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring rational_field) (uniformizer_idele rational_field P)
        (ring_1(infinite_adele_ring rational_field),
         (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
      (ring_1(infinite_adele_ring rational_field),
       (fp:(real->bool)->(num->real->bool)#(num->real->bool)->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
      SIMP_TAC[RING_MUL_LID; RING_1] THEN EXPAND_TAC "v" THEN
      SUBGOAL_THEN
       `ring_mul (finite_adele_ring(ring_of_integers rational_field))
         (s:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
         (ring_mul (finite_adele_ring(ring_of_integers rational_field))
           (fp:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
           (ring_inv (finite_adele_ring(ring_of_integers rational_field)) s)) =
        ring_mul (finite_adele_ring(ring_of_integers rational_field)) fp
         (ring_mul (finite_adele_ring(ring_of_integers rational_field)) s
           (ring_inv (finite_adele_ring(ring_of_integers rational_field)) s))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_UNIT_IN_CARRIER]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `dirichlet_idele_char N c
        (ring_1(infinite_adele_ring rational_field),
         (fp:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
      Cx(&1)`
    ASSUME_TAC THENL
     [REWRITE_TAC[dirichlet_idele_char] THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[GSYM dirichlet_idele_char];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `dirichlet_idele_char N c
        (ring_1(infinite_adele_ring rational_field),
         (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) =
      complex_inv(c p)`
    ASSUME_TAC THENL
     [REWRITE_TAC[dirichlet_idele_char] THEN
      UNDISCH_TAC
       `(rat_idele_unit_residue N
           (ring_1(infinite_adele_ring rational_field),
            (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool)) ==
         &p) (mod &N)` THEN
      REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[DIVISION; DIRICHLET_CHARACTER_PERIODIC_GEN];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`uniformizer_idele rational_field P`;
      `(ring_1(infinite_adele_ring rational_field),
        (v:(real->bool)->(num->real->bool)#(num->real->bool)->bool))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1]; ALL_TAC]
         THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:num`; `c:num->complex`; `p:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN CONV_TAC COMPLEX_FIELD) in
  prove
   (`!N (c:num->complex) p.
       ~(N = 0) /\ dirichlet_character N c /\ prime p /\ ~(p divides N)
       ==> dirichlet_idele_char N c
             (ring_matrix_det (adele_ring rational_field)
                (hecke_generator rational_field
                   (ideal_generated (ring_of_integers rational_field)
                      {&p:real}))) *
           Cx(idele_norm rational_field
                (ring_matrix_det (adele_ring rational_field)
                   (hecke_generator rational_field
                      (ideal_generated (ring_of_integers rational_field)
                         {&p:real})))) =
           c p * inv(Cx(&p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers rational_field)
        (ideal_generated (ring_of_integers rational_field) {&p:real}) /\
      ~(ideal_generated (ring_of_integers rational_field) {&p:real} =
        {ring_0(ring_of_integers rational_field)})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`;
                   `ideal_generated (ring_of_integers rational_field)
                       {&p:real}`]
                  lemma_hdet) THEN
    SUBGOAL_THEN
     `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[lemma_chiu; lemma_unorm; CX_INV]);;


(* Restore the interface of load time (dirichletidele_iface0, head).         *)
the_interface := dirichletidele_iface0;;
