(* ========================================================================= *)
(* Dedekind's psi function and the degree of the modular polynomial.         *)
(*                                                                           *)
(*   dedekind_psi n = n prod_(p | n) (p + 1) / prod_(p | n) p;               *)
(*   DEDEKIND_PSI_GAMMA0_INDEX: it is [SL2(Z) : Gamma0(n)] for n /= 0, so    *)
(*   psi(1) = 1, psi(p^k) = p^(k-1) (p + 1) and psi is multiplicative        *)
(*   (DEDEKIND_PSI_1, DEDEKIND_PSI_PRIMEPOW, DEDEKIND_PSI_PRIME,             *)
(*   DEDEKIND_PSI_MULT).                                                     *)
(*                                                                           *)
(*   CARD_HNF_PRIM: the primitive HNFs of determinant n correspond to the    *)
(*   cosets Gamma0(n) g through the HNF of diag(n, 1) g                      *)
(*   (DIAG_HNFREP_COSET_EQ, DIAG_HNFREP_SURJ), so there are psi(n) of them   *)
(*   (CARD_HNF_PRIM_DEDEKIND_PSI).                                           *)
(*                                                                           *)
(*   MODULAR_POLYNOMIAL_DEGREE: Phi_n is monic of degree psi(n) in x.        *)
(*                                                                           *)
(* Proofs. The real form of GAMMA0_INDEX gives n prod (p + 1) =              *)
(* prod p * [SL2(Z) : Gamma0(n)], so the division in dedekind_psi is         *)
(* exact. Two                                                                *)
(* matrices of determinant n have the same HNF iff they differ by SL2(Z) on  *)
(* the left (HNFREP_EQ_SL2Z); for diag(n, 1) g and diag(n, 1) g' this means  *)
(* that n divides c d' - d c' (DIAG_MUL_SL2Z_EQ), the condition for          *)
(* Gamma0(n) g = Gamma0(n) g' (GAMMA0_COSET_EQ_ROWS). A primitive [a b; 0 d] *)
(* is reached by g = [x y; a w] with w == b (mod d) coprime to a             *)
(* (CONG_AVOID_PRIMES), x w - a y = 1. Maps with the same fibres have images *)
(* of the same size (CARD_IMAGE_EQ_KERNEL).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 25 theorems of this file are kept.  *)

needs "FLT/mf_modpoly.ml";;
let mf_dedpsi_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Dedekind's psi function, psi(n) = n prod_(p | n) (1 + 1/p): it is the     *)
(* index of Gamma0(n) in SL2(Z).                                             *)
(* ------------------------------------------------------------------------- *)

let dedekind_psi = new_definition
 `dedekind_psi n =
    (n * nproduct {p | prime p /\ p divides n} (\p. p + 1)) DIV
    nproduct {p | prime p /\ p divides n} (\p. p)`;;

let DEDEKIND_PSI_GAMMA0_INDEX = prove
 (`!n. ~(n = 0)
  ==> dedekind_psi n =
      CARD (group_cosets modular_group (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dedekind_psi] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides n}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nproduct {p | prime p /\ p divides n} (\p. p) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; IN_ELIM_THM] THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n * nproduct {p | prime p /\ p divides n} (\p. p + 1) =
    nproduct {p | prime p /\ p divides n} (\p. p) *
        CARD (group_cosets modular_group (congruence_subgroup_0 n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT; GAMMA0_INDEX] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `p * n * q = n * (q * p):real`] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(&p = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN CONV_TAC REAL_FIELD];
    ASM_SIMP_TAC[DIV_MULT]]);;

let DEDEKIND_PSI_1 = prove
 (`dedekind_psi 1 = 1`,
  SIMP_TAC[DEDEKIND_PSI_GAMMA0_INDEX; ARITH_EQ; GAMMA0_INDEX_1]);;

let DEDEKIND_PSI_PRIMEPOW = prove
 (`!p k. prime p /\ 1 <= k
         ==> dedekind_psi (p EXP k) = p EXP (k - 1) * (p + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p EXP k = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_PSI_GAMMA0_INDEX; GAMMA0_INDEX_PRIMEPOW]);;

let DEDEKIND_PSI_PRIME = prove
 (`!p. prime p ==> dedekind_psi p = p + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `1`] DEDEKIND_PSI_PRIMEPOW) THEN
  ASM_REWRITE_TAC[EXP_1; LE_REFL; SUB_REFL; EXP; MULT_CLAUSES]);;

let DEDEKIND_PSI_MULT = prove
 (`!m n. coprime(m,n)
         ==> dedekind_psi (m * n) = dedekind_psi m * dedekind_psi n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  ASM_SIMP_TAC[DEDEKIND_PSI_GAMMA0_INDEX; MULT_EQ_0; GAMMA0_INDEX_MULT] THEN
  REWRITE_TAC[dedekind_psi; MULT_CLAUSES; DIV_0]);;

(* ------------------------------------------------------------------------- *)
(* More on psi: psi(0) = 0, n <= psi(n), psi(m l) for a prime l, and psi as  *)
(* a product over the prime factors (the squarefree case first).             *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_PSI_0 = prove
 (`dedekind_psi 0 = 0`,
  REWRITE_TAC[dedekind_psi; MULT_CLAUSES; DIV_0]);;

let LE_DEDEKIND_PSI = prove
 (`!n. n <= dedekind_psi n`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[DEDEKIND_PSI_0; LE_REFL] THEN REWRITE_TAC[dedekind_psi] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides n}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nproduct {p | prime p /\ p divides n} (\p. p) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; IN_ELIM_THM] THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_RDIV_EQ] THEN GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  MATCH_MP_TAC NPRODUCT_LE THEN ASM_REWRITE_TAC[LE_ADD]);;

let DEDEKIND_PSI_POS = prove
 (`!n. ~(n = 0) ==> 0 < dedekind_psi n`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` LE_DEDEKIND_PSI) THEN ARITH_TAC);;

let DEDEKIND_PSI_MUL_PRIME = prove
 (`!m l. prime l
         ==> dedekind_psi (m * l) =
             (if l divides m then l else l + 1) * dedekind_psi m`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; DEDEKIND_PSI_0] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides m}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{p | prime p /\ p divides m * l} = l INSERT {p | prime p /\ p divides m}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[DEDEKIND_PSI_GAMMA0_INDEX; MULT_EQ_0; GAMMA0_INDEX] THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES; IN_ELIM_THM; GSYM REAL_OF_NUM_MUL] THEN
  SPEC_TAC(`product {p | prime p /\ p divides m} (\p. &1 + inv(&p:real))`,
           `P:real`) THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  UNDISCH_TAC `~(l = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Avoiding finitely many primes in a residue class to a coprime modulus.    *)
(* ------------------------------------------------------------------------- *)

let CONG_AVOID_PRIMES = prove
 (`!P. FINITE P
       ==> !M c. (!p. p IN P ==> prime p /\ ~(p divides M))
                 ==> ?x. (x == c) (mod M) /\ !p. p IN P ==> ~(p divides x)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN MESON_TAC[CONG_REFL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `P:num->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `c:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?c'. (c' == c) (mod M) /\ ~((l:num) divides c')`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(l:num) divides c` THENL
     [EXISTS_TAC `c + M:num` THEN CONJ_TAC THENL
       [CONV_TAC NUMBER_RULE;
        DISCH_TAC THEN UNDISCH_TAC `~((l:num) divides M)` THEN
        REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`(l:num) divides c`; `(l:num) divides (c + M)`] THEN
        CONV_TAC NUMBER_RULE];
      EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[CONG_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`M * l:num`; `c':num`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime p /\ ~(p divides M) /\ ~(p = l:num)` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x == c') (mod (M * l:num))`; `(c' == c) (mod (M:num))`] THEN
    CONV_TAC NUMBER_RULE;
    DISCH_TAC THEN UNDISCH_TAC `~((l:num) divides c')` THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x == c') (mod (M * l:num))`; `(l:num) divides x`] THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The cosets of Gamma0(n) and the primitive HNFs: g |-> the HNF of          *)
(* diag(n, 1) g is a bijection from Gamma0(n) \ SL2(Z) onto hnf_prim n.      *)
(* ------------------------------------------------------------------------- *)

let CARD_IMAGE_EQ_KERNEL = prove
 (`!(f:A->B) (h:A->C) s.
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> h x = h y)) /\
        FINITE(IMAGE f s)
        ==> CARD(IMAGE f s) = CARD(IMAGE h s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> (@y. y IN s /\ (f:A->B) y = f x) IN s /\
            (h:A->C) (@y. y IN s /\ f y = f x) = h x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(@y. y IN s /\ (f:A->B) y = f x) IN s /\
      f(@y. y IN s /\ f y = f x) = f x`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->C) s = IMAGE (\u. h(@y. y IN s /\ (f:A->B) y = u)) (IMAGE f s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]]);;

let MAT2_PRIMITIVE_DIAG_MUL = prove
 (`!n g. g IN group_carrier modular_group
         ==> mat2_primitive
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_primitive; RING_MAT2_COMPONENT]
  THEN
  CONV_TAC INTEGER_RULE);;

let HNFREP_EQ_SL2Z = prove
 (`!n X Y. ~(n = 0) /\ ring_matrix_det integer_ring X = &n /\
  ring_matrix_det integer_ring Y = &n
           ==> (hnfrep n X = hnfrep n Y <=>
                ?u. u IN group_carrier modular_group /\
                    X = ring_matrix_mul integer_ring u Y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `X:mat2`] HNFREP) THEN
  MP_TAC(SPECL [`n:num`; `Y:mat2`] HNFREP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `MX = hnfrep n X` THEN ABBREV_TAC `MY = hnfrep n Y` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hY:mat2` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hX:mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (hX:mat2) = &1 /\
      ring_matrix_det integer_ring (hY:mat2) = &1` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `ring_matrix_mul integer_ring (hX:mat2) (mat2_adj hY)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
    UNDISCH_TAC `(X:mat2) = ring_matrix_mul integer_ring hX (MX:mat2)` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(Y:mat2) = ring_matrix_mul integer_ring hY (MY:mat2)` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `MX:mat2 = MY` THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                 INTEGER_MATRIX_MUL_LID];
    DISCH_THEN(X_CHOOSE_THEN `u:mat2` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "MX" THEN MATCH_MP_TAC HNFREP_UNIQUE THEN
    EXISTS_TAC `ring_matrix_mul integer_ring (u:mat2) (hY:mat2)` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MAT2_MUL_IN_SL2Z THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `(X:mat2) = ring_matrix_mul integer_ring u (Y:mat2)` THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `(Y:mat2) = ring_matrix_mul integer_ring hY (MY:mat2)` THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC]]]);;

let DIAG_MUL_SL2Z_EQ = prove
 (`!n a b c d a' b' c' d'.
        a * d - b * c = &1 /\ a' * d' - b' * c' = &1
        ==> ((?u. u IN group_carrier modular_group /\
                  ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1))
                      (ring_mat2 a b c d) =
                  ring_matrix_mul integer_ring u
                      (ring_matrix_mul integer_ring
                       (ring_mat2 (&n) (&0) (&0) (&1))
                                       (ring_mat2 a' b' c' d'))) <=>
             (&n:int) divides (c * d' - d * c'))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXISTS_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
              MAT2_EQ; int_divides] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
    STRIP_TAC THEN EXISTS_TAC `r:int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
    MAP_EVERY EXISTS_TAC
     [`(a:int) * d' - b * c'`; `(&n:int) * (b * a' - a * b')`; `t:int`;
      `(d:int) * a' - c * b'`] THEN
    REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING]);;

let DIAG_HNFREP_COSET_EQ = prove
 (`!n g g'.
        ~(n = 0) /\ g IN group_carrier modular_group /\
            g' IN group_carrier modular_group
        ==>
        (hnfrep n
         (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g) =
             hnfrep n
                 (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1))
                  g') <=>
             right_coset modular_group (congruence_subgroup_0 n) g =
             right_coset modular_group (congruence_subgroup_0 n) g')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring
       (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) g) =
           &n /\
    ring_matrix_det integer_ring
        (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) g')
            = &n`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[HNFREP_EQ_SL2Z; GAMMA0_COSET_EQ_ROWS] THEN
  UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
  UNDISCH_TAC `(g':mat2) IN group_carrier modular_group` THEN
  SPEC_TAC(`g':mat2`,`g':mat2`) THEN SPEC_TAC(`g:mat2`,`g:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAG_MUL_SL2Z_EQ THEN
  ASM_REWRITE_TAC[]);;

let DIAG_HNFREP_PRIM = prove
 (`!n g. ~(n = 0) /\ g IN group_carrier modular_group
         ==> hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g)
                 IN hnf_prim n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
         [`n:num`; `ring_matrix_mul integer_ring
          (ring_mat2 (&n) (&0) (&0) (&1):mat2) (g:mat2)`] HNFREP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `M =
      hnfrep n
          (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
           g)`
          THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[hnf_prim; IN_ELIM_THM] THEN
  SUBGOAL_THEN `(M:mat2) = ring_matrix_mul integer_ring (mat2_adj h)
                     (ring_matrix_mul integer_ring
                      (ring_matrix_mul integer_ring
                       (ring_mat2 (&n) (&0) (&0) (&1):mat2) g)
                               (ring_matrix_1 integer_ring))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_RID] THEN
    UNDISCH_TAC `(h:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_MUL_ASSOC;
             MAT2_MUL_ADJ_LEFT;
             INTEGER_MATRIX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN
      group_carrier modular_group` ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; IN_MODULAR_GROUP_MAT2] THEN
    INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MAT2_PRIMITIVE_MUL_SL2Z; MAT2_ADJ_IN_SL2Z;
               MAT2_PRIMITIVE_DIAG_MUL]);;

let DIAG_HNFREP_SURJ = prove
 (`!n M. ~(n = 0) /\ M IN hnf_prim n
         ==> ?g. g IN group_carrier modular_group /\
                 hnfrep n
                     (ring_matrix_mul integer_ring
                      (ring_mat2 (&n) (&0) (&0) (&1)) g) = M`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `mat2_primitive M` THEN
  UNDISCH_TAC `(M:mat2) = (ring_mat2 (&a) (&b) (&0) (&d):mat2)` THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `a * d = n:num` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPEC `{p | prime p /\ p divides a /\ ~(p divides d)}`
    CONG_AVOID_PRIMES) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p | p divides a}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`d:num`; `b:num`]) THEN
  ANTS_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(w:num,a)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_PRIME_EQ] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:num) divides d` THENL
     [SUBGOAL_THEN `(p:num) divides b` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(w == b) (mod (d:num))`; `(p:num) divides d`;
          `(p:num) divides w`] THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `&p:int`) THEN
      ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_0; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y:int. x * &w - &a * y = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(w:num,a)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?p:int. &w - &b = &d * p` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w == b) (mod (d:num))` THEN
    REWRITE_TAC[num_congruent; int_congruent];
    ALL_TAC] THEN
  EXISTS_TAC `(ring_mat2 x y (&a) (&w):mat2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
    UNDISCH_TAC `(x:int) * &w - &a * y = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC HNFREP_UNIQUE THEN
  EXISTS_TAC `(ring_mat2 (&d * x) (p * &d * x - &1) (&1) p:mat2)` THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; IN_HECKE_MATRICES] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_RING;
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `d:num`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    SUBGOAL_THEN `(&n:int) = &a * &d` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_MUL]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:int) * &w - &a * y = &1`; `(&w:int) - &b = &d * p`] THEN
    CONV_TAC INT_RING]);;

let CARD_HNF_PRIM = prove
 (`!n. ~(n = 0)
  ==> CARD(hnf_prim n) =
      CARD (group_cosets modular_group (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_cosets] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  SUBGOAL_THEN
   `hnf_prim n =
    IMAGE
        (\g. hnfrep n
         (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) g))
             (group_carrier modular_group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `M:mat2` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `M:mat2`] DIAG_HNFREP_SURJ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[DIAG_HNFREP_PRIM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE
           (\g. hnfrep n
            (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
             g))
                 (group_carrier modular_group))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FINITE_HNF_PRIM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_IMAGE_EQ_KERNEL THEN
  ASM_SIMP_TAC[DIAG_HNFREP_COSET_EQ]);;

let CARD_HNF_PRIM_DEDEKIND_PSI = prove
 (`!n. ~(n = 0) ==> CARD(hnf_prim n) = dedekind_psi n`,
  SIMP_TAC[CARD_HNF_PRIM; DEDEKIND_PSI_GAMMA0_INDEX]);;

let MODULAR_POLYNOMIAL_DEGREE = prove
 (`!n. ~(n = 0)
       ==> (!i. modular_polynomial n (dedekind_psi n) i =
                if i = 0 then Cx(&1) else Cx(&0)) /\
           (!k i. dedekind_psi n < k ==> modular_polynomial n k i = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_POLYNOMIAL) THEN
  ASM_SIMP_TAC[CARD_HNF_PRIM_DEDEKIND_PSI]);;
the_interface := mf_dedpsi_saved_interface;;
