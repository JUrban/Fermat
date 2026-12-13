(* ========================================================================= *)
(* The index of Gamma0(N) in SL2(Z), and weight 2 cusp forms of small level. *)
(* For N /= 0,                                                               *)
(*   [SL2(Z) : Gamma0(N)] = N prod_(p|N) (1 + 1/p)                           *)
(* (GAMMA0_INDEX), so [SL2(Z) : Gamma0(p^k)] = p^(k-1) (p + 1)               *)
(* (GAMMA0_INDEX_PRIMEPOW) and the index is multiplicative on coprime levels *)
(* (GAMMA0_INDEX_MULT). With the Sturm bound and the dimension of the weight *)
(* 2 Eisenstein space, S_2(Gamma0(N)) = 0 for N in {1,2,3,4,6,8,9,12,16,18}  *)
(* (S2_GAMMA0_SMALL).                                                        *)
(*                                                                           *)
(* Cosets. For A, B in SL2(Z), Gamma0(N) A = Gamma0(N) B iff N divides       *)
(* c_A d_B - d_A c_B (GAMMA0_COSET_EQ_ROWS), and the condition is unchanged  *)
(* by right multiplication (RIGHT_COSET_GAMMA0_RMUL). A map from a finite    *)
(* set onto T with fibres of a constant size m multiplies the size by m      *)
(* (CARD_FIBRES_CONST).                                                      *)
(*                                                                           *)
(* The tower. For p prime, the cosets of Gamma0(N p) in Gamma0(N) are        *)
(* represented by L_j = (1 0; j N 1) for j < p, and when p does not divide N *)
(* also by W = (a b; N p) with a p - b N = 1 (GAMMA0_TOWER_REPS): an element *)
(* of Gamma0(N) with bottom row (N c, d) is equivalent to L_j iff p divides  *)
(* c - d j (LOWER_COSET_EXISTS), and to W iff p divides d. The map           *)
(* Gamma0(N p) g -> Gamma0(N) g on cosets has the fibres Gamma0(N p) R g     *)
(* over the representatives R, so                                            *)
(*   [SL2(Z) : Gamma0(N p)] =                                                *)
(*   [SL2(Z) : Gamma0(N)] * (p if p | N, p + 1 otherwise)                    *)
(* (GAMMA0_INDEX_TOWER), and GAMMA0_INDEX follows by induction on N through  *)
(* a prime factor.                                                           *)
(*                                                                           *)
(* Weight 2. The q-coefficients up to n <= [SL2(Z) : Gamma0(N)] k/12         *)
(* determine a                                                               *)
(* form in M_k(Gamma0(N)) (FDIMLE_MODULAR_GAMMA0), so                        *)
(* dim M_2(Gamma0(N)) <= (2 [SL2(Z) : Gamma0(N)]) DIV 12 + 1, while          *)
(* dim M_2(Gamma0(N)) + 1 is the number of cusps plus dim S_2(Gamma0(N))     *)
(* (FDIM_MODULAR_FORM_GAMMA0_2). Hence S_2(Gamma0(N)) = 0 when               *)
(* (2 [SL2(Z) : Gamma0(N)]) DIV 12 + 2 is at most the number of cusps        *)
(* (S2_GAMMA0_ZERO_CRITERION). The indices and cusp counts of the small      *)
(* levels are evaluated explicitly (GAMMA0_INDEX_SMALL, CUSPS_GAMMA0_SMALL); *)
(* for N <= 3 the plain Sturm bound suffices.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 24 theorems of this file are kept.  *)

needs "FLT/mf_eishecke.ml";;
needs "FLT/zsigmondy.ml";;
let mf_gamma0idx_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Right cosets of Gamma0(N) through bottom rows, and counting by fibres.    *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_COSET_EQ_ROWS = prove
 (`!N A B.
        A IN group_carrier modular_group /\ B IN group_carrier modular_group
        ==> (right_coset modular_group (congruence_subgroup_0 N) A =
             right_coset modular_group (congruence_subgroup_0 N) B <=>
             (&N:int) divides (A$2$1 * B$2$2 - A$2$2 * B$2$1))`,
  REWRITE_TAC[FORALL_MAT2] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RIGHT_COSET_GAMMA0_EQ; IN_MODULAR_GROUP_MAT2] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  MATCH_MP_TAC(TAUT `p /\ (q <=> r) ==> (p /\ q <=> r)`) THEN CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    AP_TERM_TAC THEN INT_ARITH_TAC]);;

let RIGHT_COSET_GAMMA0_RMUL = prove
 (`!N A B g.
        A IN group_carrier modular_group /\ B IN group_carrier modular_group /\
            g IN group_carrier modular_group
        ==>
        (right_coset modular_group (congruence_subgroup_0 N)
         (ring_matrix_mul integer_ring A g) =
             right_coset modular_group (congruence_subgroup_0 N)
                 (ring_matrix_mul integer_ring B g) <=>
             right_coset modular_group (congruence_subgroup_0 N) A =
             right_coset modular_group (congruence_subgroup_0 N) B)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RIGHT_COSET_GAMMA0_EQ; MAT2_MUL_IN_SL2Z] THEN
  REWRITE_TAC[MAT2_ADJ_MUL; INTEGER_MATRIX_MUL_ASSOC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring (A:mat2) g) (mat2_adj g) = A`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring g (mat2_adj g) =
      ring_matrix_1 integer_ring` SUBST1_TAC THENL
   [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN
    UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    REWRITE_TAC[INTEGER_MATRIX_MUL_RID]]);;

let GAMMA0_INDEX_1 = prove
 (`CARD (group_cosets modular_group (congruence_subgroup_0 1)) = 1`,
  REWRITE_TAC[group_cosets] THEN
  MATCH_MP_TAC(MESON[CARD_SING] `!s a:A. s = {a} ==> CARD s = 1`) THEN
  EXISTS_TAC `right_coset modular_group (congruence_subgroup_0 1)
      (ring_matrix_1 integer_ring)` THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `C:mat2->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS; MAT2_ID_IN_SL2Z] THEN
    REWRITE_TAC[INTEGER_RULE `!x:int. &1 divides x`];
    DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z]]);;

let CARD_FIBRES_CONST = prove
 (`!(f:A->B) s t m.
        FINITE s /\ FINITE t /\ IMAGE f s SUBSET t /\
        (!y. y IN t ==> CARD {x | x IN s /\ f x = y} = m)
        ==> CARD s = m * CARD t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  MP_TAC(ISPECL [`f:A->B`; `\x:A. 1`; `s:A->bool`; `t:B->bool`]
    NSUM_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME `(y:B) IN t`)) THEN
  MATCH_MP_TAC(GSYM CARD_EQ_NSUM) THEN ASM_SIMP_TAC[FINITE_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* Gamma0(N p) inside Gamma0(N): p or p + 1 cosets, hence the tower formula. *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_CANCEL_NZ = prove
 (`!n p x:int. ~(n = &0) /\ (n * p) divides (x * n) ==> p divides x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:int`)) THEN
  EXISTS_TAC `y:int` THEN
  MP_TAC(SPECL [`x:int`; `p * y:int`; `n:int`] INT_EQ_MUL_RCANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let NUM_LT_INT_CONG_EQ = prove
 (`!p i j. i < p /\ j < p /\ (&p:int) divides (&i - &j) ==> i = j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[num_congruent; int_congruent] THEN
  ASM_MESON_TAC[int_divides]);;

let GAMMA0_COSET_EQ_ROWS_GAMMA0 = prove
 (`!N p a b c d a' b' c' d'.
        ring_mat2 a b c d IN congruence_subgroup_0 N /\
            ring_mat2 a' b' c' d' IN congruence_subgroup_0 N
        ==>
        (right_coset modular_group (congruence_subgroup_0 (N * p))
         (ring_mat2 a b c d) =
             right_coset modular_group (congruence_subgroup_0 (N * p))
                 (ring_mat2 a' b' c' d') <=>
             (&N * &p:int) divides (c * d' - d * c'))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mat2 a b c d IN group_carrier modular_group /\
      ring_mat2 a' b' c' d' IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; INT_OF_NUM_MUL]);;

let LOWER_IN_GAMMA0 = prove
 (`!N x:int. ring_mat2 (&1) (&0) (x * &N) (&1) IN congruence_subgroup_0 N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; CONV_TAC INTEGER_RULE]);;

let LOWER_COSETS_INJ = prove
 (`!N p i j.
        ~(N = 0) /\ i < p /\ j < p /\
        right_coset modular_group (congruence_subgroup_0 (N * p))
          (ring_mat2 (&1) (&0) (&i * &N) (&1)) =
        right_coset modular_group (congruence_subgroup_0 (N * p))
          (ring_mat2 (&1) (&0) (&j * &N) (&1))
        ==> i = j`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[GAMMA0_COSET_EQ_ROWS_GAMMA0; LOWER_IN_GAMMA0] THEN STRIP_TAC THEN
  MATCH_MP_TAC NUM_LT_INT_CONG_EQ THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_CANCEL_NZ THEN
  EXISTS_TAC `&N:int` THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let LOWER_COSET_EXISTS = prove
 (`!N p g.
        ~(N = 0) /\ prime p /\ g IN congruence_subgroup_0 N /\
            ~((&p:int) divides g$2$2)
        ==> ?j. j < p /\
                right_coset modular_group (congruence_subgroup_0 (N * p)) g =
                right_coset modular_group (congruence_subgroup_0 (N * p))
                  (ring_mat2 (&1) (&0) (&j * &N) (&1))`,
  REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`N:num`; `p:num`; `a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  UNDISCH_TAC `ring_mat2 a b c d IN congruence_subgroup_0 N` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c0:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
  MP_TAC(SPECL [`p:num`; `d:int`] INT_COPRIME_OF_PRIME_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:int`; `c0:int`; `&p:int`]
   (INTEGER_RULE `!a b n:int. coprime(a,n) ==> ?x. (a * x == b) (mod n)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
  EXISTS_TAC `num_of_int(x rem &p)` THEN
  MP_TAC(SPECL [`x:int`; `&p:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_ABS_NUM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT] THEN
  SUBGOAL_THEN `(ring_mat2 a b (&N * c0) d:mat2) IN
      congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS_GAMMA0; LOWER_IN_GAMMA0] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!n p c0 d x q r:int.
        x = q * p + r /\ (d * x == c0) (mod p)
        ==> (n * p) divides ((n * c0) * &1 - d * r * n)`) THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `x div &p`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let INT_PRIME_NOT_DIVIDES_1 = prove
 (`!p. prime p ==> ~((&p:int) divides &1)`,
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN MESON_TAC[PRIME_1]);;

let TOWER_W_LEMMA = prove
 (`!n p i:int.
        ~(n = &0) /\
        ((n * p) divides ((i * n) * p - &1 * n) \/
         (n * p) divides (n * &1 - p * (i * n)))
        ==> p divides &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `p divides (i * p - &1:int)` MP_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_CANCEL_NZ THEN EXISTS_TAC `n:int` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(n * p) divides ((i * n) * p - &1 * n:int)` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    SUBGOAL_THEN `p divides (&1 - p * i:int)` MP_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_CANCEL_NZ THEN EXISTS_TAC `n:int` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(n * p) divides (n * &1 - p * (i * n):int)` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE]]);;

let GAMMA0_TOWER_REPS = prove
 (`!N p. ~(N = 0) /\ prime p
         ==> ?R. (!j. j < (if p divides N then p else p + 1)
                      ==> R j IN congruence_subgroup_0 N) /\
                 (!i j. i < (if p divides N then p else p + 1) /\
                        j < (if p divides N then p else p + 1) /\
                        right_coset modular_group
                            (congruence_subgroup_0 (N * p))
                            (R i) =
                        right_coset modular_group
                            (congruence_subgroup_0 (N * p))
                            (R j)
                        ==> i = j) /\
                 (!g. g IN congruence_subgroup_0 N
                      ==> ?j. j < (if p divides N then p else p + 1) /\
                              right_coset modular_group
                                  (congruence_subgroup_0 (N * p)) g =
                              right_coset modular_group
                                  (congruence_subgroup_0 (N * p))
                                (R j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:int = &0) /\ ~(&N:int = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_CASES_TAC `p divides N` THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `\j. (ring_mat2 (&1) (&0) (&j * &N) (&1):mat2)` THEN
    REWRITE_TAC[LOWER_IN_GAMMA0] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOWER_COSETS_INJ THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `p:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC LOWER_COSET_EXISTS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:mat2) IN congruence_subgroup_0 N` THEN
    SPEC_TAC(`g:mat2`,`g:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT;
                IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      UNDISCH_TAC `(&p:int) divides d'` THEN
      UNDISCH_TAC `(&N:int) divides c'` THEN
      UNDISCH_TAC `p divides N` THEN REWRITE_TAC[num_divides] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[INT_PRIME_NOT_DIVIDES_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&N:int,&p)` MP_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `!n p:int. coprime(n,p) ==> ?a b. a * p - b * n = &1`)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ring_mat2 a b (&N) (&p):mat2) IN
      congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  EXISTS_TAC
   `\j. if j < p then (ring_mat2 (&1) (&0) (&j * &N) (&1):mat2)
        else (ring_mat2 a b (&N) (&p):mat2)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LOWER_IN_GAMMA0];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    ASM_CASES_TAC `(i:num) < p` THEN ASM_CASES_TAC `(j:num) < p` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MATCH_MP_TAC LOWER_COSETS_INJ THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `p:num`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS_GAMMA0; LOWER_IN_GAMMA0] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
       [MATCH_MP_TAC TOWER_W_LEMMA THEN
        MAP_EVERY EXISTS_TAC [`&N:int`; `&i:int`] THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[INT_PRIME_NOT_DIVIDES_1]];
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS_GAMMA0; LOWER_IN_GAMMA0] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
       [MATCH_MP_TAC TOWER_W_LEMMA THEN
        MAP_EVERY EXISTS_TAC [`&N:int`; `&j:int`] THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[INT_PRIME_NOT_DIVIDES_1]];
      MAP_EVERY UNDISCH_TAC
       [`~((i:num) < p)`; `~((j:num) < p)`; `(i:num) < p + 1`;
        `(j:num) < p + 1`] THEN
      ARITH_TAC];
    X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(&p:int) divides (g:mat2)$2$2` THENL
     [EXISTS_TAC `p:num` THEN REWRITE_TAC[LT_REFL; ARITH_RULE `p < p + 1`] THEN
      UNDISCH_TAC `(&p:int) divides (g:mat2)$2$2` THEN
      UNDISCH_TAC `(g:mat2) IN congruence_subgroup_0 N` THEN
      SPEC_TAC(`g:mat2`,`g:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
      REPEAT DISCH_TAC THEN ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS_GAMMA0] THEN
      UNDISCH_TAC `ring_mat2 a' b' c' d' IN congruence_subgroup_0 N` THEN
      REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
      UNDISCH_TAC `(&N:int) divides c'` THEN
      UNDISCH_TAC `(&p:int) divides d'` THEN CONV_TAC INTEGER_RULE;
      MP_TAC(SPECL [`N:num`; `p:num`; `g:mat2`] LOWER_COSET_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(j:num) < p` THEN ARITH_TAC]]);;

let GAMMA0_INDEX_TOWER = prove
 (`!N p. ~(N = 0) /\ prime p
         ==> CARD (group_cosets modular_group (congruence_subgroup_0 (N * p)))
             =
             CARD (group_cosets modular_group (congruence_subgroup_0 N)) *
                 (if p divides N then p else p + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`] GAMMA0_TOWER_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = if p divides N then p else p + 1` THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(N * p = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < m
      ==> (R:num->mat2) j IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier modular_group
        ==> right_coset modular_group (congruence_subgroup_0 N)
              (@g. g IN group_carrier modular_group /\
                   right_coset modular_group (congruence_subgroup_0 (N * p)) h
                       =
                   right_coset modular_group (congruence_subgroup_0 (N * p)) g)
                       =
            right_coset modular_group (congruence_subgroup_0 N) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `g = @g. g IN group_carrier modular_group /\
              right_coset modular_group (congruence_subgroup_0 (N * p)) h =
              right_coset modular_group (congruence_subgroup_0 (N * p)) g` THEN
    SUBGOAL_THEN
     `g IN group_carrier modular_group /\
      right_coset modular_group (congruence_subgroup_0 (N * p)) h =
      right_coset modular_group (congruence_subgroup_0 (N * p)) g`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `h:mat2` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `right_coset modular_group (congruence_subgroup_0 (N * p)) h =
      right_coset modular_group (congruence_subgroup_0 (N * p)) g` THEN
    ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  MATCH_MP_TAC CARD_FIBRES_CONST THEN
  EXISTS_TAC
   `\C:mat2->bool.
      right_coset modular_group (congruence_subgroup_0 N)
        (@g. g IN group_carrier modular_group /\
         C = right_coset modular_group (congruence_subgroup_0 (N * p)) g)` THEN
  ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_cosets; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `h:mat2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_cosets; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `CARD(IMAGE (\j. right_coset modular_group (congruence_subgroup_0 (N * p))
                      (ring_matrix_mul integer_ring ((R:num->mat2) j) g))
                          {j | j < m})` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `C:mat2->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC) MP_TAC) THEN
      ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[RIGHT_COSET_GAMMA0_EQ] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_mul integer_ring (h:mat2)
                    (mat2_adj g)` o check
       (fun th -> is_forall(concl th) &&
                  free_in `congruence_subgroup_0 N` (concl th) &&
                  is_imp(snd(strip_forall(concl th))) &&
                  is_exists(rand(snd(strip_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL
             [`N *
              p:num`; `ring_matrix_mul integer_ring (h:mat2) (mat2_adj g)`;
              `(R:num->mat2) j`;
                    `g:mat2`] RIGHT_COSET_GAMMA0_RMUL) THEN
      ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring (mat2_adj g) g =
          ring_matrix_1 integer_ring` SUBST1_TAC THENL
       [MATCH_MP_TAC MAT2_MUL_ADJ_LEFT THEN
        UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
        REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
        REWRITE_TAC[INTEGER_MATRIX_MUL_RID]];
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring ((R:num->mat2) j) g IN
          group_carrier modular_group` ASSUME_TAC THENL
       [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z]; ALL_TAC] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `ring_matrix_mul integer_ring ((R:num->mat2) j) (g:mat2)`
        THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_GAMMA0_EQ] THEN
      REWRITE_TAC[MAT2_ADJ_MUL; INTEGER_MATRIX_MUL_ASSOC] THEN
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring g (mat2_adj g) =
          ring_matrix_1 integer_ring` SUBST1_TAC THENL
       [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN
        UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
        REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
        ASM_SIMP_TAC[INTEGER_MATRIX_MUL_RID]]];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD {j:num | j < m}` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check
     (fun th -> is_forall(concl th) &&
                length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `right_coset modular_group (congruence_subgroup_0 (N * p))
        (ring_matrix_mul integer_ring ((R:num->mat2) i) g) =
      right_coset modular_group (congruence_subgroup_0 (N * p))
          (ring_matrix_mul integer_ring (R j) g)` THEN
    ASM_SIMP_TAC[RIGHT_COSET_GAMMA0_RMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The index of Gamma0(N): N prod_{p | N} (1 + 1/p).                         *)
(* ------------------------------------------------------------------------- *)

let PRIME_DIVISORS_MUL_PRIME = prove
 (`!N p. prime p
         ==> {q | prime q /\ q divides N * p} =
             p INSERT {q | prime q /\ q divides N}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN
  X_GEN_TAC `q:num` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `N:num`; `p:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `(q:num) divides N` THEN CONV_TAC NUMBER_RULE]]);;

let GAMMA0_INDEX = prove
 (`!N. ~(N = 0)
       ==> &(CARD (group_cosets modular_group (congruence_subgroup_0 N))) =
           &N * product {p | prime p /\ p divides N} (\p. &1 + inv(&p))`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `N = 1` THENL
   [ASM_REWRITE_TAC[GAMMA0_INDEX_1; DIVIDES_ONE] THEN
    SUBGOAL_THEN `{p | prime p /\ p = 1} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      MESON_TAC[PRIME_1];
      REWRITE_TAC[PRODUCT_CLAUSES] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(M = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(M:num) < p * M` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(M = 0)` THEN
    REWRITE_TAC[ARITH_RULE `(M:num) < p * M <=> 1 * M < p * M`;
                LT_MULT_RCANCEL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GAMMA0_INDEX_TOWER; PRIME_DIVISORS_MUL_PRIME] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `p IN {q | prime q /\ q divides M}` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[SET_RULE `(x:A) IN s ==> x INSERT s = s`] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    ABBREV_TAC
     `P = product {q | prime q /\ q divides M} (\q. &1 + inv(&q))` THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `~(p IN {q | prime q /\ q divides M})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES; PRIME_DIVISORS_FINITE] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
    ABBREV_TAC
     `P = product {q | prime q /\ q divides M} (\q. &1 + inv(&q))` THEN
    SUBGOAL_THEN `~(&p = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]]);;

let GAMMA0_INDEX_PRIMEPOW = prove
 (`!p k. prime p /\ 1 <= k
         ==> CARD
             (group_cosets modular_group (congruence_subgroup_0 (p EXP k))) =
                 p EXP (k - 1) * (p + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. CARD
      (group_cosets modular_group (congruence_subgroup_0 (p EXP (j + 1)))) =
          p EXP j * (p + 1)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[ADD_CLAUSES; EXP_1; EXP; GAMMA0_INDEX_PRIME; MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `p EXP (SUC j + 1) = p EXP (j + 1) * p` SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; EXP; MULT_AC]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p EXP (j + 1) = 0) /\ p divides p EXP (j + 1)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
      REWRITE_TAC[GSYM ADD1; EXP] THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GAMMA0_INDEX_TOWER] THEN REWRITE_TAC[EXP; MULT_AC];
    DISCH_THEN(MP_TAC o SPEC `k - 1`) THEN ASM_SIMP_TAC[SUB_ADD]]);;

let GAMMA0_INDEX_MULT = prove
 (`!M N. ~(M = 0) /\ ~(N = 0) /\ coprime(M,N)
         ==> CARD (group_cosets modular_group (congruence_subgroup_0 (M * N)))
             =
             CARD (group_cosets modular_group (congruence_subgroup_0 M)) *
                 CARD (group_cosets modular_group (congruence_subgroup_0 N))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[GAMMA0_INDEX; MULT_EQ_0] THEN
  SUBGOAL_THEN
   `{p | prime p /\ p divides M * N} =
    {p | prime p /\ p divides M} UNION {p | prime p /\ p divides N}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[PRIME_DIVPROD; DIVIDES_LMUL; DIVIDES_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `DISJOINT {p | prime p /\ p divides M} {p | prime p /\ p divides N}`
  ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[COPRIME_PRIME];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_UNION; PRIME_DIVISORS_FINITE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  ABBREV_TAC
   `P1 = product {p | prime p /\ p divides M} (\p. &1 + inv(&p))` THEN
  ABBREV_TAC
   `P2 = product {p | prime p /\ p divides N} (\p. &1 + inv(&p))` THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Weight 2 cusp forms of small level: the Sturm bound on M_2(Gamma0(N))     *)
(* against the dimension of the Eisenstein space.                            *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_gamma0idx_saved_interface;;
