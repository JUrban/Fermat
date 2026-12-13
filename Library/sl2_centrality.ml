(* ========================================================================= *)
(* Centrality of the congruence kernel of SL_2(Z[1/q]) modulo elementary     *)
(* matrices (Mennicke's Lemmas 2.1 and 2.2).                                 *)
(*                                                                           *)
(* Let q be a prime, Z[1/q] = subring_generated real_ring {inv(&q)} (a       *)
(* subring of the reals), G = SL_2(Z[1/q]) = special_linear_group of it (on  *)
(* the type real^2^2), M a positive integer prime to q, and Gamma(M) the     *)
(* principal congruence subgroup of level M of G (the matrices congruent to  *)
(* the identity modulo the ideal M Z[1/q]):                                  *)
(*   ring_principal_congruence_subgroup (subring_generated ..)               *)
(*                                      (ideal_generated (..) {&M}).         *)
(* MAIN THEOREMS.                                                            *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRAL: if a normal subgroup s of G *)
(*     contains [1 0; M 1], then for g in G and x in Gamma(M) the commutator *)
(*     (g x) (g^-1 x^-1) lies in s. In words: Gamma(M) is central in G       *)
(*     modulo the normal closure of the elementary matrix [1 0; M 1].        *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRAL_HOMOMORPHISM: the same for a *)
(*     homomorphism f from G into any group H that kills [1 0; M 1]: f g and *)
(*     f x commute; SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRALIZER: the      *)
(*     image of Gamma(M) lies in the centralizer of the image of G.          *)
(* The normal closure never appears as an object. In the whole file "x lies  *)
(* in y N" is expressed as f x = f y for a homomorphism f killing            *)
(* [1 0; M 1]; the first theorem is the second for the map to the quotient   *)
(* (right_coset G s, quotient_group G s).                                    *)
(*                                                                           *)
(* The sources of the method are Mennicke (On Ihara's modular group, Invent. *)
(* Math. 4, 1967) and Serre (Le probleme des groupes de congruence pour      *)
(* SL2, Ann. of Math. 92, 1970). The proof is given in a form that needs no  *)
(* finite group theory. Its arithmetic input is Dirichlet's theorem on       *)
(* primes in arithmetic progressions (DIRICHLET, 100/dirichlet.ml), used     *)
(* three times, with Fermat's little theorem.                                *)
(*                                                                           *)
(* The file rests on two library files. Library/congruence_subgroups.ml has  *)
(* the congruence subgroups of SL_N over a ring (normal subgroups:           *)
(* RING_PRINCIPAL_CONGRUENCE_SUBGROUP) and the ring Z[1/q] with its ideals   *)
(* n Z[1/q] (INTEGER_INV_SUBRING_CARRIER, INTEGER_INV_SUBRING_IDEAL_INTEGER, *)
(* INTEGER_INV_SUBRING_IDEAL_LIFT, INTEGER_INV_SUBRING_PRIME_POWER_FACTOR).  *)
(* Library/sl2_amalgam.ml has SL_2(Z[1/q]) in coordinates                    *)
(* (SL2_INTEGER_INV_MAT2) and the theorem that a normal subgroup of          *)
(* SL_2(Z[1/q]) containing [1 0; 1 1] is the whole group                     *)
(* (SPECIAL_LINEAR_GROUP_2_INTEGER_INV_NORMAL_CLOSURE).                      *)
(*                                                                           *)
(* Contents, in the order of the file.                                       *)
(*  General lemmas, which belong to other library files: DIRICHLET_INT_BOUND *)
(*   (a prime p > n with p == a mod d, a and d integers);                    *)
(*   INT_POW_SUB1_COFACTOR_CONG, REAL_ADDITIVE_INT_MULTIPLES;                *)
(*   DIVIDES_EXP_COPRIME_DECOMPOSITION (n = a c with a | m^k and c prime to  *)
(*   m); GROUP_COMMUTES_MUL_RCANCEL, GROUP_COMMUTES_CONJUGATE,               *)
(*   GROUP_COMMUTATOR_EQ_ID_ALT.                                             *)
(*  Number theory of the two lemmas: FERMAT_LITTLE_HALF_INT;                 *)
(*   MENNICKE_PRIME_PAIR (the two primes of Lemma 2.1); MENNICKE_PRIME_HALF  *)
(*   (the prime of Lemma 2.2); MENNICKE_EXPONENT;                            *)
(*   MENNICKE_ADMISSIBLE_MULTIPLE (every M prime to q divides an M' with     *)
(*   the same prime divisors such that q^(2 s) - 1 = M' c, c prime to M').   *)
(*  The ring Z[1/q] and its ideals n Z[1/q]: the tactic                      *)
(*   INTEGER_INV_SUBRING_TAC; INTEGER_INV_SUBRING_COPRIME_PART (a nonzero    *)
(*   element is an integer prime to q times a unit), .._IDEAL_ONE,           *)
(*   .._INVERSE_MOD, .._COPRIME_IDEAL and consequences, .._IDEAL_MONO,       *)
(*   .._IDEAL_POW, .._GEOMETRIC.                                             *)
(*  SL_2(Z[1/q]) in coordinates: tactics for memberships and products;       *)
(*   SL2_INTEGER_INV_FIRST_ROW_COPRIME (the integer parts of the first row   *)
(*   of an element are coprime).                                             *)
(*  Homomorphisms f killing [1 0; M 1]: SL2_INTEGER_INV_KERNEL_ELEMENTARY (f *)
(*   kills [1 0; y 1] and [1 y; 0 1] for y in M Z[1/q]), .._KERNEL_WHITEHEAD *)
(*   (Whitehead's identity: f kills [u 0; 0 1/u] for a unit u == 1 mod M),   *)
(*   .._KERNEL_INVARIANT, SL2_INTEGER_INV_FIRST_ROW (the FIRST-ROW LEMMA:    *)
(*   two elements of Gamma(M) with the same first row have the same image),  *)
(*   SL2_INTEGER_INV_LEVEL_DESCENT (for M | M' | M^k every element of        *)
(*   Gamma(M) has the image of an element of Gamma(M')).                     *)
(*  Lemma 2.1: SL2_INTEGER_INV_DIAGONAL_KEY, .._DIAGONAL_STEP,               *)
(*   SL2_INTEGER_INV_DIAGONAL_CENTRAL (the image of [q 0; 0 1/q] commutes    *)
(*   with the image of Gamma(M)), .._DIAGONAL_POW_CENTRAL.                   *)
(*  Lemma 2.2: SL2_INTEGER_INV_LOWER_CENTRAL_ADMISSIBLE (for an admissible M *)
(*   the image of [1 0; 1 1] commutes with the image of Gamma(M)),           *)
(*   SL2_INTEGER_INV_CENTRAL_ADMISSIBLE (hence so does every element, G      *)
(*   being the normal closure of [1 0; 1 1]), and the main theorems (by      *)
(*   descent from M to an admissible multiple).                              *)
(*                                                                           *)
(* Method. Matrices are written ring_mat2 a b c d with real entries; a       *)
(* product is computed entry by entry (SL2_INTEGER_INV_HOMOMORPHISM_MUL,     *)
(* the tactic SL2_INTEGER_INV_STEP_THEN), the entry identities by REAL_RING, *)
(* memberships in Z[1/q] and in M Z[1/q] by INTEGER_INV_SUBRING_TAC. A unit  *)
(* of Z[1/q] is carried with its inverse (u v = 1), so that no inverse other *)
(* than inv(&q) occurs. Lemma 2.1 uses that if the t1-th and the t2-th power *)
(* of an element commute with x and t1 divides t2 + 1 then the element       *)
(* commutes with x (no classification of the subgroups of Z); Lemma 2.2      *)
(* uses the exponent (l - 1)/2 in the place of a multiplicative order.       *)
(* ========================================================================= *)

let sl2_centrality_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/congruence_subgroups.ml";;
type_invention_error := false;;
needs "Library/sl2_amalgam.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := true;;

let sl2_centrality_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* GENERAL LEMMAS. They are not about SL_2 and belong to other library       *)
(* files, named at each group; they stand here until they are moved.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* For 100/dirichlet.ml: Dirichlet's theorem for an integer residue and      *)
(* with a lower bound on the prime.                                          *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_INT_BOUND = prove
 (`!(a:int) d n.
        ~(d = &0) /\ coprime(a,d)
        ==> ?p. prime p /\ n < p /\ (&p == a) (mod d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `d:int`] INT_CONG_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  SUBGOAL_THEN `&(num_of_int(abs d)):int = abs d` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`num_of_int(abs d)`; `k:num`] DIRICHLET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN DISCH_TAC THEN
      UNDISCH_TAC `&(num_of_int(abs d)):int = abs d` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(d:int = &0)` THEN
      INT_ARITH_TAC;
      ASM_REWRITE_TAC[num_coprime; INT_COPRIME_RABS] THEN
      UNDISCH_TAC `(&k:int == a) (mod d)` THEN
      UNDISCH_TAC `coprime(a:int,d)` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[num_INFINITE_EQ; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `n + 1`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
  ASM_REWRITE_TAC[num_congruent; INT_CONG_MOD_ABS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `n + 1 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(&p:int == &k) (mod d)` THEN
  UNDISCH_TAC `(&k:int == a) (mod d)` THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* For Library/integer.ml: if y == 1 modulo m then y^n - 1 = (y - 1) d       *)
(* with d == n modulo m; and a set of reals that contains 0 and is closed    *)
(* under addition and negation is closed under multiplication by integers.   *)
(* ------------------------------------------------------------------------- *)

let INT_POW_SUB1_COFACTOR_CONG = prove
 (`!(m:int) y n.
        (y == &1) (mod m)
        ==> ?d. y pow n - &1 = (y - &1) * d /\ (d == &n) (mod m)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `&0:int` THEN REWRITE_TAC[INT_POW] THEN
    CONV_TAC INTEGER_RULE;
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y * d + &1:int` THEN
    REWRITE_TAC[INT_POW; GSYM INT_OF_NUM_SUC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(y:int) pow n - &1 = (y - &1) * d` THEN
      CONV_TAC INT_RING;
      MAP_EVERY UNDISCH_TAC
       [`(d:int == &n) (mod m)`; `(y:int == &1) (mod m)`] THEN
      CONV_TAC INTEGER_RULE]]);;

let REAL_ADDITIVE_INT_MULTIPLES = prove
 (`!P:real->bool.
        P(&0) /\ (!x y. P x /\ P y ==> P(x + y)) /\ (!x. P x ==> P(--x))
        ==> !x a. P x ==> P(real_of_int a * x)`,
  GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. (P:real->bool)(&n * x)` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; GSYM REAL_OF_NUM_SUC;
                    REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_INT_CASES; int_neg_th; int_of_num_th;
              REAL_MUL_LNEG] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For Library/prime.ml: every n <> 0 is a c with a dividing a power of m    *)
(* and c prime to m.                                                         *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_EXP_COPRIME_DECOMPOSITION = prove
 (`!m n. ~(n = 0)
         ==> ?a c k. n = a * c /\ a divides m EXP k /\ coprime(c,m)`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `coprime(n:num,m)` THENL
   [MAP_EVERY EXISTS_TAC [`1`; `n:num`; `0`] THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; EXP; DIVIDES_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [COPRIME_PRIME_EQ]) THEN
  REWRITE_TAC[NOT_FORALL_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  UNDISCH_TAC `(p:num) divides n` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `~(p * n1 = 0)` THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n1 = 1 * n1`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `c:num`; `k:num`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`p * a:num`; `c:num`; `SUC k`] THEN
  ASM_REWRITE_TAC[EXP; MULT_ASSOC] THEN
  MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For Library/grouptheory.ml, on commuting elements of a group: if x y      *)
(* and y commute with z then so does x; if z commutes with a^-1 x a then     *)
(* a z a^-1 commutes with x; and a, b commute if and only if the commutator  *)
(* (a b) (a^-1 b^-1) is trivial (GROUP_COMMUTATOR_EQ_ID is the same for      *)
(* a^-1 (b^-1 (a b))).                                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_COMMUTES_MUL_RCANCEL = prove
 (`!G x y z:A.
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\
        group_mul G (group_mul G x y) z = group_mul G z (group_mul G x y) /\
        group_mul G y z = group_mul G z y
        ==> group_mul G x z = group_mul G z x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x:A = group_mul G (group_mul G x y) (group_inv G y)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_COMMUTES_MUL THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MATCH_MP_TAC GROUP_COMMUTES_INV THEN ASM_REWRITE_TAC[]);;

let GROUP_COMMUTES_CONJUGATE = prove
 (`!G a z x:A.
        a IN group_carrier G /\ z IN group_carrier G /\
        x IN group_carrier G /\
        group_mul G z (group_mul G (group_inv G a) (group_mul G x a)) =
        group_mul G (group_mul G (group_inv G a) (group_mul G x a)) z
        ==> group_mul G (group_mul G a (group_mul G z (group_inv G a))) x =
            group_mul G x (group_mul G a (group_mul G z (group_inv G a)))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  GROUP_TAC);;

let GROUP_COMMUTATOR_EQ_ID_ALT = prove
 (`!G a b:A.
        a IN group_carrier G /\ b IN group_carrier G
        ==> (group_mul G (group_mul G a b)
                         (group_mul G (group_inv G a) (group_inv G b)) =
             group_id G <=>
             group_mul G a b = group_mul G b a)`,
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* NUMBER THEORY OF MENNICKE'S LEMMAS. First, Fermat's little theorem for    *)
(* an odd prime p other than q in the form "p divides q^(p - 1) - 1" with    *)
(* p = 2 t + 1.                                                              *)
(* ------------------------------------------------------------------------- *)

let FERMAT_LITTLE_HALF_INT = prove
 (`!q p. prime q /\ prime p /\ q + 2 < p
         ==> ?t w. 2 * t + 1 = p /\ ~(t = 0) /\ t < p /\
                   (&q:int) pow (2 * t) - &1 = &p * w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ODD p` MP_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    UNDISCH_TAC `q + 2 < p` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ODD_EXISTS; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `t:num` THEN
  DISCH_THEN SUBST_ALL_TAC THEN EXISTS_TAC `t:num` THEN
  MP_TAC(SPECL [`q:num`; `SUC(2 * t)`] FERMAT_LITTLE_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `q + 2 < SUC(2 * t)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1; num_congruent; GSYM INT_OF_NUM_POW] THEN
  REWRITE_TAC[INT_CONG; int_divides] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:int` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `q + 2 < SUC(2 * t)` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two primes of Mennicke's Lemma 2.1. For a prime to m there are        *)
(* p1 = a + m x1 and p2 = -(a + m x2), both prime, with t1 = (p1 - 1) / 2    *)
(* dividing t2 + 1, t2 = (p2 - 1) / 2 (the second prime is congruent to      *)
(* -p1 modulo 2 t1 m); by Fermat a + m xi divides q^(2 ti) - 1.              *)
(* ------------------------------------------------------------------------- *)

let MENNICKE_PRIME_PAIR = prove
 (`!q (a:int) m.
        prime q /\ ~(m = &0) /\ coprime(a,m)
        ==> ?t1 t2 x1 x2 w1 w2.
                (a + m * x1) * w1 = &q pow (2 * t1) - &1 /\
                (a + m * x2) * w2 = &q pow (2 * t2) - &1 /\
                t1 divides t2 + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `m:int`; `q + 2`] DIRICHLET_INT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`q:num`; `p1:num`] FERMAT_LITTLE_HALF_INT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t1:num`; `w1:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--(&p1):int`; `&2 * &t1 * m:int`; `q + 2`]
        DIRICHLET_INT_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
    REWRITE_TAC[INT_COPRIME_LNEG; INT_COPRIME_RMUL] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `2 * t1 + 1 = p1` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
      SPEC_TAC(`&2:int`,`d:int`) THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(t1 = 0)` THEN ARITH_TAC;
      UNDISCH_TAC `(&p1:int == a) (mod m)` THEN
      UNDISCH_TAC `coprime(a:int,m)` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p2:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`q:num`; `p2:num`] FERMAT_LITTLE_HALF_INT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t2:num`; `w2:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&p1:int = &2 * &t1 + &1 /\ &p2:int = &2 * &t2 + &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(&p1:int == a) (mod m)` THEN
  UNDISCH_TAC `(&p2:int == --(&p1)) (mod (&2 * &t1 * m))` THEN
  REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d2:int` THEN DISCH_TAC THEN
  X_GEN_TAC `d1:int` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`t1:num`; `t2:num`; `d1:int`; `d1 - &2 * &t1 * d2:int`;
    `w1:int`; `--w2:int`] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&p1 - a:int = m * d1`;
      `(&q:int) pow (2 * t1) - &1 = &p1 * w1`] THEN
    CONV_TAC INT_RING;
    MAP_EVERY UNDISCH_TAC
     [`&p2 - --(&p1):int = (&2 * &t1 * m) * d2`;
      `&p1 - a:int = m * d1`;
      `(&q:int) pow (2 * t2) - &1 = &p2 * w2`] THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[num_divides; int_divides; GSYM INT_OF_NUM_ADD] THEN
    EXISTS_TAC `m * d2 - &1:int` THEN
    MAP_EVERY UNDISCH_TAC
     [`&p2 - --(&p1):int = (&2 * &t1 * m) * d2`;
      `&p1:int = &2 * &t1 + &1`; `&p2:int = &2 * &t2 + &1`] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The prime of Mennicke's Lemma 2.2. For a prime to M and to b there is     *)
(* a prime l = b + y a, as large as we please, such that h = (l - 1) / 2 is  *)
(* prime to M: take l == -1 modulo 2 M when a is odd, and modulo M when a    *)
(* is even (then M and b are odd).                                           *)
(* ------------------------------------------------------------------------- *)

let MENNICKE_PRIME_HALF = prove
 (`!q M (a:int) b.
        prime q /\ ~(M = 0) /\ ~(a = &0) /\ coprime(a,&M) /\ coprime(a,b)
        ==> ?l y h. prime l /\ q + 2 < l /\ M < l /\
                    &l = b + y * a /\ 2 * h + 1 = l /\ coprime(h,M)`,
  let lemma = prove
   (`!M (a:int).
        ~(M = 0) /\ coprime(a,&M)
        ==> ?m. ~(m = &0) /\ coprime(a,m) /\
                !h. m divides (&2 * h + &2) ==> &M divides (h + &1)`,
    REPEAT STRIP_TAC THEN
    DISJ_CASES_TAC
     (MATCH_MP (SPEC `a:int` INT_PRIME_COPRIME) INT_PRIME_2) THENL
     [EXISTS_TAC `&M:int` THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
      SUBGOAL_THEN `coprime(&M:int,&2)` MP_TAC THENL
       [UNDISCH_TAC `(&2:int) divides a` THEN
        UNDISCH_TAC `coprime(a:int,&M)` THEN
        SPEC_TAC(`&2:int`,`d:int`) THEN CONV_TAC INTEGER_RULE;
        SPEC_TAC(`&2:int`,`d:int`) THEN CONV_TAC INTEGER_RULE];
      EXISTS_TAC `&2 * &M:int` THEN
      ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; ARITH_EQ;
                      INT_COPRIME_RMUL] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `coprime(&2:int,a)` THEN
        SPEC_TAC(`&2:int`,`d:int`) THEN CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      REWRITE_TAC[int_divides] THEN X_GEN_TAC `h:int` THEN
      MATCH_MP_TAC MONO_EXISTS THEN INT_ARITH_TAC]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `a:int`] lemma) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:int`; `m:int`; `b:int`; `-- &1:int`]
        INT_CHINESE_REMAINDER_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `coprime(a:int,b)` THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:int`; `a * m:int`; `q + 2 + M`] DIRICHLET_INT_BOUND) THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`q:num`; `l:num`] FERMAT_LITTLE_HALF_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `q + 2 + M < l` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:num`; `w:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&l:int == b) (mod a)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&l:int == c) (mod (a * m))`; `(c:int == b) (mod a)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `y:int` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`l:num`; `y:int`; `h:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `q + 2 + M < l` THEN ARITH_TAC;
    UNDISCH_TAC `q + 2 + M < l` THEN ARITH_TAC;
    UNDISCH_TAC `&l - b:int = a * y` THEN INT_ARITH_TAC;
    REWRITE_TAC[num_coprime] THEN
    SUBGOAL_THEN `(&M:int) divides (&h + &1)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `&2 * &h + &2:int = &l + &1` SUBST1_TAC THENL
       [UNDISCH_TAC `2 * h + 1 = l` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
        INT_ARITH_TAC;
        MAP_EVERY UNDISCH_TAC
         [`(&l:int == c) (mod (a * m))`;
          `(c:int == -- &1) (mod m)`] THEN
        CONV_TAC INTEGER_RULE];
      CONV_TAC INTEGER_RULE]]);;

(* ------------------------------------------------------------------------- *)
(* The exponent of Mennicke's Lemma 2.2. If q^(2 s0) - 1 is M c0 with c0     *)
(* prime to M, and l = 2 h + 1 is a prime that does not divide q M with h    *)
(* prime to M, then for s = s0 h the number q^(2 s) - 1 is M l t0 with t0    *)
(* prime to M.                                                               *)
(* ------------------------------------------------------------------------- *)

let MENNICKE_EXPONENT = prove
 (`!q M l h s0 (c0:int).
        prime q /\ prime l /\ q + 2 < l /\ M < l /\ ~(M = 0) /\
        2 * h + 1 = l /\ coprime(h,M) /\
        &q pow (2 * s0) - &1 = &M * c0 /\ coprime(c0,&M)
        ==> ?s t0. (&q:int) pow (2 * s) - &1 = &M * &l * t0 /\
                   coprime(t0,&M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `l:num`] FERMAT_LITTLE_HALF_INT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `w:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `t:num = h` SUBST_ALL_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`2 * t + 1 = l`; `2 * h + 1 = l`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `y:int = &q pow (2 * s0)` THEN
  MP_TAC(SPECL [`&M:int`; `y:int`; `h:num`] INT_POW_SUB1_COFACTOR_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[int_congruent] THEN EXISTS_TAC `c0:int` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(&l:int) divides (y pow h - &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_1_DIVIDES THEN
    SUBGOAL_THEN `(y:int) pow h = (&q pow (2 * h)) pow s0` SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN REWRITE_TAC[INT_POW_POW] THEN AP_TERM_TAC THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC INT_CONG_POW_1 THEN REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `w:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&l:int,&M)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(M = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&l:int) divides (c0 * d)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&l:int) divides (y pow h - &1)`; `coprime(&l:int,&M)`;
      `(y:int) pow h - &1 = (y - &1) * d`; `y - &1:int = &M * c0`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t0:int` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`s0 * h:num`; `t0:int`] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(&q:int) pow (2 * s0 * h) = y pow h` SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN REWRITE_TAC[INT_POW_POW; MULT_ASSOC]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y:int) pow h - &1 = (y - &1) * d`; `y - &1:int = &M * c0`;
      `c0 * d:int = &l * t0`] THEN
    CONV_TAC INT_RING;
    MAP_EVERY UNDISCH_TAC
     [`c0 * d:int = &l * t0`; `coprime(c0:int,&M)`;
      `(d:int == &h) (mod &M)`; `coprime(h:num,M)`] THEN
    REWRITE_TAC[num_coprime] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The admissible multiple of a level. The decomposition of                  *)
(* n = q^(2 phi(M)) - 1, which M divides, as a c with a dividing a power of  *)
(* M and c prime to M gives M' = a with M | M', M' | M^k, and                *)
(* q^(2 s0) - 1 = M' c0 with c0 prime to M' ("M' is q-admissible").          *)
(* ------------------------------------------------------------------------- *)

let MENNICKE_ADMISSIBLE_MULTIPLE = prove
 (`!q M. prime q /\ ~(M = 0) /\ coprime(M,q)
         ==> ?M' k s0 (c0:int).
                ~(M' = 0) /\ coprime(M',q) /\ M divides M' /\
                M' divides M EXP k /\
                &q pow (2 * s0) - &1 = &M' * c0 /\ coprime(c0,&M')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q EXP (2 * phi M) == 1) (mod M)` ASSUME_TAC THENL
   [SUBGOAL_THEN `q EXP (2 * phi M) = (q EXP (phi M)) EXP 2` SUBST1_TAC
    THENL [REWRITE_TAC[EXP_EXP] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONG_EXP_1 THEN MATCH_MP_TAC FERMAT_LITTLE THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(q EXP (2 * phi M) = 0) /\ ~(q EXP (2 * phi M) = 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; EXP_EQ_1; MULT_EQ_0; ARITH_EQ; PHI_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = q EXP (2 * phi M)` THEN
  SUBGOAL_THEN `?n. N = n + 1` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `N - 1` THEN UNDISCH_TAC `~(N = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `n:num`] DIVIDES_EXP_COPRIME_DECOMPOSITION) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(n + 1 = 1)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `c:num`; `k:num`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `k:num`; `phi M`; `&c:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(n + 1 = 1)` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    MP_TAC(SPECL [`a:num`; `q:num`; `2 * phi M`] COPRIME_REXP) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ; PHI_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(n + 1 == 1) (mod M)`; `n = a * c`; `coprime(c:num,M)`] THEN
    CONV_TAC NUMBER_RULE;
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    REWRITE_TAC[GSYM num_coprime] THEN
    MP_TAC(SPECL [`k:num`; `M:num`; `c:num`] COPRIME_EXP) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `a divides M EXP k` THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* THE RING Z[1/q] = subring_generated real_ring {inv(&q)} AND ITS IDEALS    *)
(* n Z[1/q] = ideal_generated (..) {&n} (Library/congruence_subgroups.ml).   *)
(* A tactic for goals "t IN Z[1/q]" and "t IN n Z[1/q]" (and conjunctions    *)
(* of them): backward chaining through the closure clauses of that file      *)
(* (REAL_SUBRING_GENERATED_CLOSED, INTEGER_INV_SUBRING_IDEAL_CLOSED), down   *)
(* to assumptions of these two forms. A product lies in the ideal if either  *)
(* factor does; both ways are tried. A second tactic for "t IN n Z[1/q]":    *)
(* rewrite t by REAL_RING (from the assumptions eqs) into a form tm that     *)
(* the first tactic decomposes.                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGER_INV_SUBRING_TAC : tactic =
  let sub = prove
   (`!(r:A ring) s x. x IN ideal_generated r s ==> x IN ring_carrier r`,
    MESON_TAC[IDEAL_GENERATED_SUBSET; SUBSET])
  and gen = prove
   (`!q n. &n IN ideal_generated
                  (subring_generated real_ring {inv(&q:real)}) {&n:real}`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_SING; REAL_SUBRING_GENERATED_CLOSED]) in
  let ths =
    CONJUNCT1(SPEC_ALL IN_INTEGER_INV_SUBRING) :: SPEC_ALL gen ::
    CONJUNCTS(SPEC_ALL REAL_SUBRING_GENERATED_CLOSED) @
    CONJUNCTS(SPEC_ALL INTEGER_INV_SUBRING_IDEAL_CLOSED) in
  let atoms = filter (not o is_imp o snd o strip_forall o concl) ths
  and rules = filter (is_imp o snd o strip_forall o concl) ths in
  let rec tac g =
   ((CONJ_TAC THENL [tac; tac]) ORELSE
    FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
    FIRST(map MATCH_ACCEPT_TAC atoms) ORELSE
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP sub) ORELSE
    FIRST(map (fun th -> MATCH_MP_TAC th THEN tac) rules)) g in
  tac;;

let INTEGER_INV_SUBRING_DECOMP_TAC eqs tm : tactic =
  fun (asl,w) ->
    (SUBGOAL_THEN (mk_eq(lhand w,tm)) SUBST1_TAC THENL
      [MAP_EVERY UNDISCH_TAC eqs THEN CONV_TAC REAL_RING;
       INTEGER_INV_SUBRING_TAC]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The ideals n Z[1/q] for n prime to q: 1 lies in n Z[1/q] only for         *)
(* n = 1; an element congruent to 1 modulo M Z[1/q], M > 1, is not zero.     *)
(* Every nonzero element is a u with an integer a prime to q and a unit u,   *)
(* given with its inverse v (from INTEGER_INV_SUBRING_PRIME_POWER_FACTOR).   *)
(* ------------------------------------------------------------------------- *)

let INTEGER_INV_SUBRING_IDEAL_ONE = prove
 (`!q n. ~(q = 0) /\ coprime(n,q) /\
         &1 IN ideal_generated (subring_generated real_ring {inv(&q:real)})
                               {&n:real}
         ==> n = 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `n:num`; `&1:int`]
        INTEGER_INV_SUBRING_IDEAL_INTEGER) THEN
  ASM_REWRITE_TAC[int_of_num_th; GSYM num_divides; DIVIDES_ONE]);;

let INTEGER_INV_SUBRING_IDEAL_NONZERO = prove
 (`!q M a.
        ~(q = 0) /\ coprime(M,q) /\ ~(M = 1) /\
        a - &1 IN ideal_generated (subring_generated real_ring {inv(&q:real)})
                                  {&M:real}
        ==> ~(a = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`] INTEGER_INV_SUBRING_IDEAL_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 = --(&0 - &1)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; INTEGER_INV_SUBRING_TAC]);;

let INTEGER_INV_SUBRING_COPRIME_PART = prove
 (`!q x. prime q /\
         x IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
         ~(x = &0)
         ==> ?a u v.
               x = real_of_int a * u /\
               u IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
               v IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
               u * v = &1 /\ coprime(a,&q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`q:num`; `x:real`]
        INTEGER_INV_SUBRING_PRIME_POWER_FACTOR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `k:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [MAP_EVERY EXISTS_TAC
     [`a:int`; `(&q:real) pow k`; `inv(&q:real) pow k`];
    MAP_EVERY EXISTS_TAC
     [`a:int`; `inv(&q:real) pow k`; `(&q:real) pow k`]] THEN
  ASM_REWRITE_TAC[real_div; REAL_INV_POW] THEN
  (CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC]) THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_MUL_LINV; REAL_OF_NUM_EQ;
               REAL_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Residues modulo M Z[1/q] for M prime to q: an integer c prime to M        *)
(* times a unit has an integer inverse modulo M; a criterion for             *)
(* coprimality of integers through the ideals n Z[1/q], with two             *)
(* consequences.                                                             *)
(* ------------------------------------------------------------------------- *)

let INTEGER_INV_SUBRING_INVERSE_MOD = prove
 (`!q M (c:int) u v.
        ~(q = 0) /\ coprime(M,q) /\ coprime(c,&M) /\
        u IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        v IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        u * v = &1
        ==> ?k. real_of_int k * (real_of_int c * u) - &1 IN
                ideal_generated (subring_generated real_ring {inv(&q:real)})
                                {&M:real}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`; `v:real`]
        INTEGER_INV_SUBRING_IDEAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k1:int`) THEN
  MP_TAC(SPECL [`c:int`; `&1:int`; `&M:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k0:int`) THEN
  SUBGOAL_THEN
   `real_of_int(c * k0 - &1) IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_INV_SUBRING_IDEAL_INTEGER] THEN
    UNDISCH_TAC `(c * k0:int == &1) (mod &M)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `k0 * k1:int` THEN
  SUBGOAL_THEN
   `real_of_int(k0 * k1) * (real_of_int c * u) - &1 =
    real_of_int(c * k0 - &1) * (real_of_int k1 * u) -
    (v - real_of_int k1) * u`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_mul_th; int_sub_th; int_of_num_th] THEN
    UNDISCH_TAC `u * v = &1` THEN CONV_TAC REAL_RING;
    INTEGER_INV_SUBRING_TAC]);;

let INTEGER_INV_SUBRING_COPRIME_IDEAL = prove
 (`!q (a:int) b.
        ~(q = 0) /\ coprime(a,&q) /\
        (!n. coprime(n,q) /\ (&n:int) divides a /\ (&n:int) divides b
             ==> &1 IN
                 ideal_generated (subring_generated real_ring {inv(&q:real)})
                                 {&n:real})
        ==> coprime(a,b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_COPRIME] THEN
  X_GEN_TAC `d:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d:int,&q)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:int) divides a` THEN
    UNDISCH_TAC `coprime(a:int,&q)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(num_of_int(abs d)):int = abs d` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `num_of_int(abs d)`]
        INTEGER_INV_SUBRING_IDEAL_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[num_coprime; INT_COPRIME_LABS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[num_coprime; INT_COPRIME_LABS; INT_DIVIDES_LABS];
    ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[INT_DIVIDES_ONE_ABS] THEN
  ASM_REWRITE_TAC[]);;

let INTEGER_INV_SUBRING_CONG_1_COPRIME = prove
 (`!q M (a:int) u.
        ~(q = 0) /\ coprime(a,&q) /\
        u IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        real_of_int a * u - &1 IN
        ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}
        ==> coprime(a,&M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGER_INV_SUBRING_COPRIME_IDEAL THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a':int` SUBST_ALL_TAC)
   (X_CHOOSE_THEN `m1:int` (MP_TAC o AP_TERM `real_of_int`)))) THEN
  REWRITE_TAC[int_of_num_th; int_mul_th] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_binary "IN" (concl th) &&
    is_binary "real_sub" (lhand(concl th)))) THEN
  REWRITE_TAC[IN_INTEGER_INV_SUBRING_IDEAL; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[int_mul_th; int_of_num_th] THEN
  STRIP_TAC THEN
  EXISTS_TAC `real_of_int a' * u - real_of_int m1 * r` THEN
  CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&n * real_of_int a') * u - &1 = &M * r`;
    `&M = &n * real_of_int m1`] THEN
  CONV_TAC REAL_RING);;

let INTEGER_INV_SUBRING_IDEAL_UNIT_MULTIPLE = prove
 (`!q M (b:int) u v.
        ~(q = 0) /\ coprime(M,q) /\
        u IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        v IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        u * v = &1 /\
        real_of_int b * u IN
        ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}
        ==> (&M:int) divides b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`; `b:int`]
        INTEGER_INV_SUBRING_IDEAL_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `real_of_int b = (real_of_int b * u) * v` SUBST1_TAC THENL
   [UNDISCH_TAC `u * v = &1` THEN CONV_TAC REAL_RING;
    INTEGER_INV_SUBRING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Three facts about the ideals n Z[1/q] for the descent of the level:       *)
(* they decrease along divisibility; x in n Z[1/q] gives x^k in              *)
(* n^k Z[1/q]; and for every a and k there is s with 1 - a s = (1 - a)^k     *)
(* (a geometric sum), so that an element congruent to 1 modulo M is          *)
(* invertible modulo every M' that divides a power of M.                     *)
(* ------------------------------------------------------------------------- *)

let INTEGER_INV_SUBRING_IDEAL_MONO = prove
 (`!q m n x.
        m divides n /\
        x IN ideal_generated (subring_generated real_ring {inv(&q:real)})
                             {&n:real}
        ==> x IN ideal_generated (subring_generated real_ring {inv(&q:real)})
                                 {&m:real}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides; IN_INTEGER_INV_SUBRING_IDEAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `d:num`)
   (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `&d * r:real` THEN
  ASM_SIMP_TAC[REAL_SUBRING_GENERATED_CLOSED; GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_RING);;

let INTEGER_INV_SUBRING_IDEAL_POW = prove
 (`!q n k x.
        x IN ideal_generated (subring_generated real_ring {inv(&q:real)})
                             {&n:real}
        ==> x pow k IN
            ideal_generated (subring_generated real_ring {inv(&q:real)})
                            {&(n EXP k):real}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTEGER_INV_SUBRING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(r:real) pow k` THEN
  ASM_SIMP_TAC[REAL_SUBRING_GENERATED_CLOSED; REAL_POW_MUL;
               REAL_OF_NUM_POW]);;

let INTEGER_INV_SUBRING_GEOMETRIC = prove
 (`!q a k.
        a IN ring_carrier(subring_generated real_ring {inv(&q:real)})
        ==> ?s. s IN
                ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
                &1 - a * s = (&1 - a) pow k`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `&0:real` THEN
    REWRITE_TAC[real_pow; REAL_SUBRING_GENERATED_CLOSED] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s + (&1 - a) pow k` THEN REWRITE_TAC[real_pow] THEN
    CONJ_TAC THENL
     [INTEGER_INV_SUBRING_TAC;
      UNDISCH_TAC `&1 - a * s = (&1 - a) pow k` THEN CONV_TAC REAL_RING]]);;

(* ------------------------------------------------------------------------- *)
(* THE GROUP SL_2(Z[1/q]) IN COORDINATES (SL2_INTEGER_INV_MAT2 of            *)
(* Library/sl2_amalgam.ml): tactics.                                         *)
(*   SL2_INTEGER_INV_MEMBER_TAC   "ring_mat2 .. IN group_carrier .." by an   *)
(*        assumption, or from the entries when the determinant is plain:     *)
(*        the elementary matrices [1 0; y 1], [1 y; 0 1], [0 -1; 1 0], and   *)
(*        [u 0; 0 v] with u v = 1 among the assumptions;                     *)
(*   SL2_INTEGER_INV_MAT2_TAC eqs  the same from the entries, the            *)
(*        determinant by REAL_RING from the assumptions eqs;                 *)
(*   SL2_INTEGER_INV_ENTRIES_TAC   adds the entries and the determinant of   *)
(*        every matrix that the assumptions put into the group;              *)
(*   SL2_INTEGER_INV_CONGRUENCE_TAC, _RULE   membership of ring_mat2 a b c d *)
(*        in a principal congruence subgroup, entry by entry in M Z[1/q]     *)
(*        (IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2 in real arithmetic);   *)
(*   SL2_INTEGER_INV_STEP_THEN hom args eqs ttac   one product: hom is the   *)
(*        third clause of SL2_INTEGER_INV_HOMOMORPHISM_MUL below for a       *)
(*        homomorphism f, args the entries a b c d a' b' c' d' of the two    *)
(*        factors and the entries p11 p12 p21 p22 of the product; the        *)
(*        entry identities are proved by REAL_RING from the assumptions      *)
(*        eqs; the product is assumed to lie in the group and ttac is        *)
(*        applied to |- group_mul H (f m) (f m') = f(product);               *)
(*   SL2_INTEGER_INV_TOOL_THEN tms tool ttac   specializes a theorem         *)
(*        "context ==> clauses" to tms, proves the context from the          *)
(*        assumptions and applies ttac to the clauses;                       *)
(*   SL2_INTEGER_INV_HOM_THEN tool ttac   applies ttac to the consequence    *)
(*        of a theorem "group_homomorphism (..) f ==> .." for the            *)
(*        homomorphism among the assumptions;                                *)
(*   SL2_INTEGER_INV_IMAGE_TAC   "f(ring_mat2 ..) IN group_carrier H" from   *)
(*        the first clause of SL2_INTEGER_INV_HOMOMORPHISM_MUL among the     *)
(*        assumptions.                                                       *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_MEMBER_TAC : tactic =
  FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
  (REWRITE_TAC[SL2_INTEGER_INV_MAT2] THEN
   CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
   CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
   CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
   CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
   REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
    REAL_ARITH_TAC));;

let SL2_INTEGER_INV_MAT2_TAC eqs : tactic =
  REWRITE_TAC[SL2_INTEGER_INV_MAT2] THEN
  CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC eqs THEN CONV_TAC REAL_RING;;

let SL2_INTEGER_INV_ENTRIES_TAC : tactic =
  let th = CONJUNCT1(SPEC_ALL SL2_INTEGER_INV_MAT2) in
  EVERY_ASSUM(fun a ->
    try STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [th] a)
    with Failure _ -> ALL_TAC);;

let SL2_INTEGER_INV_CONGRUENCE_RULE =
  REWRITE_RULE[REAL_SUBRING_GENERATED_CLAUSES] o
  GEN_REWRITE_RULE I [IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2];;

let SL2_INTEGER_INV_CONGRUENCE_TAC : tactic =
  REWRITE_TAC[IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              REAL_SUBRING_GENERATED_CLAUSES];;

let SL2_INTEGER_INV_STEP_THEN hom args eqs (ttac:thm_tactic) : tactic =
  MP_TAC(SPECL args hom) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [SL2_INTEGER_INV_MEMBER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [SL2_INTEGER_INV_MEMBER_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC eqs THEN CONV_TAC REAL_RING;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ttac)];;

let SL2_INTEGER_INV_TOOL_THEN tms tool (ttac:thm_tactic) : tactic =
  MP_TAC(ISPECL tms tool) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN ttac];;

let SL2_INTEGER_INV_HOM_THEN tool (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    let th = tryfind (fun (_,th) -> MATCH_MP tool th) asl in
    ttac th (asl,w);;

let SL2_INTEGER_INV_IMAGE_TAC : tactic =
  FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN SL2_INTEGER_INV_MEMBER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The principal congruence subgroup lies in SL_2(Z[1/q]); and the integer   *)
(* parts of the first row of an element of SL_2(Z[1/q]) are coprime.         *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_CONGRUENCE_SUBSET = prove
 (`!q M x:real^2^2.
        x IN ring_principal_congruence_subgroup
              (subring_generated real_ring {inv(&q:real)})
              (ideal_generated (subring_generated real_ring {inv(&q:real)})
                               {&M:real})
        ==> x IN group_carrier(special_linear_group
                   (subring_generated real_ring {inv(&q:real)}))`,
  REWRITE_TAC[ring_principal_congruence_subgroup; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let SL2_INTEGER_INV_FIRST_ROW_COPRIME = prove
 (`!q (a:int) b u v c e.
        ~(q = 0) /\ coprime(a,&q) /\
        u IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        v IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        ring_mat2 (real_of_int a * u) (real_of_int b * v) c e IN
        group_carrier(special_linear_group
         (subring_generated real_ring {inv(&q:real)}))
        ==> coprime(a,b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL2_INTEGER_INV_MAT2] THEN
  STRIP_TAC THEN MATCH_MP_TAC INTEGER_INV_SUBRING_COPRIME_IDEAL THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  REWRITE_TAC[int_divides; IN_INTEGER_INV_SUBRING_IDEAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a':int` SUBST_ALL_TAC)
   (X_CHOOSE_THEN `b':int` SUBST_ALL_TAC))) THEN
  EXISTS_TAC `real_of_int a' * u * e - real_of_int b' * v * c` THEN
  CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[int_mul_th; int_of_num_th] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms f from SL_2(Z[1/q]) into any group H. Throughout, "x lies   *)
(* in g N" for a normal subgroup N is expressed by f x = f g for a           *)
(* homomorphism f with kernel N (for N itself, the map to the quotient).     *)
(* First: f maps into H, kills the identity matrix, and turns the product    *)
(* of two matrices, computed entry by entry, into the product in H.          *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_HOMOMORPHISM_MUL = prove
 (`!q (H:B group) f.
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B)
        ==> (!m. m IN group_carrier(special_linear_group
                   (subring_generated real_ring {inv(&q:real)}))
                 ==> f m IN group_carrier H) /\
            f(ring_mat2 (&1) (&0) (&0) (&1)) = group_id H /\
            (!a b c d a' b' c' d' p11 p12 p21 p22.
                ring_mat2 a b c d IN
                group_carrier(special_linear_group
                 (subring_generated real_ring {inv(&q:real)})) /\
                ring_mat2 a' b' c' d' IN
                group_carrier(special_linear_group
                 (subring_generated real_ring {inv(&q:real)})) /\
                p11 = a * a' + b * c' /\ p12 = a * b' + b * d' /\
                p21 = c * a' + d * c' /\ p22 = c * b' + d * d'
                ==> ring_mat2 p11 p12 p21 p22 IN
                    group_carrier(special_linear_group
                     (subring_generated real_ring {inv(&q:real)})) /\
                    group_mul H (f(ring_mat2 a b c d))
                                (f(ring_mat2 a' b' c' d')) =
                    f(ring_mat2 p11 p12 p21 p22))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `q:num` SL2_INTEGER_INV_MAT2))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `d:real`;
                `a':real`; `b':real`; `c':real`; `d':real`]
   (CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `q:num` SL2_INTEGER_INV_MAT2))))) THEN
  ANTS_TAC THENL
   [SL2_INTEGER_INV_ENTRIES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism that kills [1 0; 1 1] is trivial (SL_2(Z[1/q]) is the      *)
(* normal closure of this matrix).                                           *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_HOMOMORPHISM_TRIVIAL = prove
 (`!q (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&1) (&1)) = group_id H
        ==> !x. x IN group_carrier(special_linear_group
                  (subring_generated real_ring {inv(&q:real)}))
                ==> f x = group_id H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`q:num`;
    `group_kernel
      (special_linear_group (subring_generated real_ring {inv(&q:real)}),
       (H:B group)) (f:real^2^2->B)`]
   SPECIAL_LINEAR_GROUP_2_INTEGER_INV_NORMAL_CLOSURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_GROUP_KERNEL] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SL2_INTEGER_INV_MEMBER_TAC;
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* f turns sums of the parameters of lower and of upper unipotent matrices   *)
(* into products.                                                            *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_HOMOMORPHISM_ADD = prove
 (`!q (H:B group) f.
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B)
        ==> (!x y. x IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)}) /\
                   y IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)})
                   ==> group_mul H (f(ring_mat2 (&1) (&0) x (&1)))
                                   (f(ring_mat2 (&1) (&0) y (&1))) =
                       f(ring_mat2 (&1) (&0) (x + y) (&1))) /\
            (!x y. x IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)}) /\
                   y IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)})
                   ==> group_mul H (f(ring_mat2 (&1) x (&0) (&1)))
                                   (f(ring_mat2 (&1) y (&0) (&1))) =
                       f(ring_mat2 (&1) (x + y) (&0) (&1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL (fun th ->
    let hom = CONJUNCT2(CONJUNCT2 th) in
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SL2_INTEGER_INV_STEP_THEN hom
       [`&1:real`; `&0:real`; `x:real`; `&1:real`;
        `&1:real`; `&0:real`; `y:real`; `&1:real`;
        `&1:real`; `&0:real`; `x + y:real`; `&1:real`] [] ACCEPT_TAC;
      SL2_INTEGER_INV_STEP_THEN hom
       [`&1:real`; `x:real`; `&0:real`; `&1:real`;
        `&1:real`; `y:real`; `&0:real`; `&1:real`;
        `&1:real`; `x + y:real`; `&0:real`; `&1:real`] [] ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* From now on f kills [1 0; M 1]. Then f kills [1 0; y 1] and [1 y; 0 1]    *)
(* for every y in M Z[1/q]: the set of y with f [1 0; y 1] = 1 is an         *)
(* additive group containing M, hence all integer multiples of M; it is      *)
(* stable under multiplication by q^-2 (conjugation by [q 0; 0 1/q]); and    *)
(* M a / q^n = (q^-2)^n (a q^n) M. The upper matrices are conjugate to the   *)
(* lower ones by [0 -1; 1 0].                                                *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_KERNEL_ELEMENTARY = prove
 (`!q M (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> (!y. y IN ideal_generated
                       (subring_generated real_ring {inv(&q:real)})
                       {&M:real}
                 ==> f(ring_mat2 (&1) (&0) y (&1)) = group_id H) /\
            (!y. y IN ideal_generated
                       (subring_generated real_ring {inv(&q:real)})
                       {&M:real}
                 ==> f(ring_mat2 (&1) y (&0) (&1)) = group_id H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(&q:real) * inv(&q) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_ADD (fun add ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  (* integer multiples of M *)
  SUBGOAL_THEN
   `!a. (f:real^2^2->B)(ring_mat2 (&1) (&0) (real_of_int a * &M) (&1)) =
        group_id H`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `\y:real. y IN ring_carrier
                     (subring_generated real_ring {inv(&q:real)}) /\
               (f:real^2^2->B)(ring_mat2 (&1) (&0) y (&1)) = group_id H`
     REAL_ADDITIVE_INT_MULTIPLES) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_SUBRING_GENERATED_CLOSED] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
        CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`x:real`; `y:real`] (CONJUNCT1 add)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
        X_GEN_TAC `x:real` THEN STRIP_TAC THEN
        CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `(f:real^2^2->B)(ring_mat2 (&1) (&0) (--x) (&1)) IN
          group_carrier H`
        ASSUME_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`--x:real`; `x:real`] (CONJUNCT1 add)) THEN
        ANTS_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_ADD_LINV; GROUP_MUL_RID]];
      DISCH_THEN(MP_TAC o SPEC `&M:real`) THEN
      ASM_REWRITE_TAC[REAL_SUBRING_GENERATED_CLOSED] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* multiplication by q^-2 *)
  SUBGOAL_THEN
   `!y. y IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
        (f:real^2^2->B)(ring_mat2 (&1) (&0) y (&1)) = group_id H
        ==> f(ring_mat2 (&1) (&0) (inv(&q) pow 2 * y) (&1)) = group_id H`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:real^2^2->B)(ring_mat2 (&q) (&0) (&0) (inv(&q))) IN group_carrier H`
    ASSUME_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
    SL2_INTEGER_INV_STEP_THEN hom
     [`&q:real`; `&0:real`; `&0:real`; `inv(&q:real)`;
      `&1:real`; `&0:real`; `y:real`; `&1:real`;
      `&q:real`; `&0:real`; `inv(&q:real) * y`; `inv(&q:real)`] []
     (fun e1 ->
    SL2_INTEGER_INV_STEP_THEN hom
     [`&1:real`; `&0:real`; `inv(&q:real) pow 2 * y`; `&1:real`;
      `&q:real`; `&0:real`; `&0:real`; `inv(&q:real)`;
      `&q:real`; `&0:real`; `inv(&q:real) * y`; `inv(&q:real)`]
     [`(&q:real) * inv(&q) = &1`]
     (fun e2 ->
    MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(f:real^2^2->B)(ring_mat2 (&q) (&0) (&0) (inv(&q)))` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
    REWRITE_TAC[e2] THEN REWRITE_TAC[SYM e1] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID]));
    ALL_TAC] THEN
  (* multiplication by powers of q^-2 *)
  SUBGOAL_THEN
   `!n y. y IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
          (f:real^2^2->B)(ring_mat2 (&1) (&0) y (&1)) = group_id H
          ==> f(ring_mat2 (&1) (&0) ((inv(&q) pow 2) pow n * y) (&1)) =
              group_id H`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[real_pow; REAL_MUL_LID] THEN SIMP_TAC[] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the lower matrices *)
  SUBGOAL_THEN
   `!y. y IN ideal_generated (subring_generated real_ring {inv(&q:real)})
                             {&M:real}
        ==> (f:real^2^2->B)(ring_mat2 (&1) (&0) y (&1)) = group_id H`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN
    REWRITE_TAC[IN_INTEGER_INV_SUBRING_IDEAL; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `r:real` THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP INTEGER_INV_SUBRING_CARRIER th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `n:num`] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `&M * real_of_int a / &q pow n =
      (inv(&q) pow 2) pow n * (real_of_int(a * &q pow n) * &M)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_POW; REAL_POW_2; REAL_POW_MUL;
                  int_mul_th; int_pow_th; int_of_num_th] THEN
      SUBGOAL_THEN `inv(&q:real) pow n * &q pow n = &1` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_MUL] THEN
        SUBGOAL_THEN `inv(&q:real) * &q = &1` SUBST1_TAC THENL
         [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
          REWRITE_TAC[REAL_POW_ONE]];
        CONV_TAC REAL_RING];
      FIRST_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the upper matrices, by the Weyl element *)
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 (&1) (&0) (--y) (&1)) = group_id H`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 (&0) (-- &1) (&1) (&0)) IN group_carrier H`
  ASSUME_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
  SL2_INTEGER_INV_STEP_THEN hom
   [`&0:real`; `-- &1:real`; `&1:real`; `&0:real`;
    `&1:real`; `&0:real`; `--y:real`; `&1:real`;
    `y:real`; `-- &1:real`; `&1:real`; `&0:real`] []
   (fun e1 ->
  SL2_INTEGER_INV_STEP_THEN hom
   [`&1:real`; `y:real`; `&0:real`; `&1:real`;
    `&0:real`; `-- &1:real`; `&1:real`; `&0:real`;
    `y:real`; `-- &1:real`; `&1:real`; `&0:real`] []
   (fun e2 ->
  MATCH_MP_TAC GROUP_LID_UNIQUE THEN
  EXISTS_TAC `(f:real^2^2->B)(ring_mat2 (&0) (-- &1) (&1) (&0))` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
  REWRITE_TAC[e2] THEN REWRITE_TAC[SYM e1] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID])))))));;

(* ------------------------------------------------------------------------- *)
(* Whitehead's identity: for all u, v the matrix                             *)
(*   [u, 1 - u v; u v - 1, v (2 - u v)] =                                    *)
(*   [1 0; v - 1, 1] [1 1; 0 1] [1 0; u - 1, 1] [1 -v; 0 1]                  *)
(* lies in SL_2, and f kills it when u and v are congruent to 1 modulo M.    *)
(* For u v = 1 it is the diagonal matrix [u 0; 0 v].                         *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_KERNEL_WHITEHEAD = prove
 (`!q M (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> (!u v. u IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)}) /\
                   v IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)}) /\
                   u - &1 IN
                   ideal_generated
                    (subring_generated real_ring {inv(&q:real)}) {&M:real} /\
                   v - &1 IN
                   ideal_generated
                    (subring_generated real_ring {inv(&q:real)}) {&M:real}
                   ==> ring_mat2 u (&1 - u * v) (u * v - &1)
                                 (v * (&2 - u * v)) IN
                       group_carrier(special_linear_group
                        (subring_generated real_ring {inv(&q:real)})) /\
                       f(ring_mat2 u (&1 - u * v) (u * v - &1)
                                   (v * (&2 - u * v))) = group_id H) /\
            (!u v. u IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)}) /\
                   v IN ring_carrier
                         (subring_generated real_ring {inv(&q:real)}) /\
                   u * v = &1 /\
                   u - &1 IN
                   ideal_generated
                    (subring_generated real_ring {inv(&q:real)}) {&M:real}
                   ==> f(ring_mat2 u (&0) (&0) v) = group_id H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_ADD (fun add ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_ELEMENTARY (fun ker ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `u - &1:real` (CONJUNCT1 ker)) THEN
    MP_TAC(SPEC `v - &1:real` (CONJUNCT1 ker)) THEN
    MP_TAC(SPEC `&1 + --v:real` (CONJUNCT2 ker)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `&1 + --v = --(v - &1)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; INTEGER_INV_SUBRING_TAC];
      REPEAT DISCH_TAC] THEN
    MP_TAC(SPECL [`&1:real`; `--v:real`] (CONJUNCT2 add)) THEN
    ANTS_TAC THENL [INTEGER_INV_SUBRING_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(f:real^2^2->B)(ring_mat2 (&1) (&1) (&0) (&1)) IN group_carrier H /\
      (f:real^2^2->B)(ring_mat2 (&1) (--v) (&0) (&1)) IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
    SL2_INTEGER_INV_STEP_THEN hom
     [`&1:real`; `&0:real`; `u - &1:real`; `&1:real`;
      `&1:real`; `--v:real`; `&0:real`; `&1:real`;
      `&1:real`; `--v:real`; `u - &1:real`; `&1 - u * v + v:real`] []
     (fun e1 ->
    SL2_INTEGER_INV_STEP_THEN hom
     [`&1:real`; `&1:real`; `&0:real`; `&1:real`;
      `&1:real`; `--v:real`; `u - &1:real`; `&1 - u * v + v:real`;
      `u:real`; `&1 - u * v:real`; `u - &1:real`; `&1 - u * v + v:real`] []
     (fun e2 ->
    SL2_INTEGER_INV_STEP_THEN hom
     [`&1:real`; `&0:real`; `v - &1:real`; `&1:real`;
      `u:real`; `&1 - u * v:real`; `u - &1:real`; `&1 - u * v + v:real`;
      `u:real`; `&1 - u * v:real`; `u * v - &1:real`;
      `v * (&2 - u * v):real`] []
     (fun e3 ->
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SYM e3; SYM e2; SYM e1] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL; GROUP_ID])));
    ALL_TAC] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 u (&0) (&0) v:real^2^2 =
    ring_mat2 u (&1 - u * v) (u * v - &1) (v * (&2 - u * v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MAT2_EQ] THEN UNDISCH_TAC `u * v = &1` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real`; `v:real`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `v - &1 = --(v * (u - &1))` SUBST1_TAC THENL
   [UNDISCH_TAC `u * v = &1` THEN CONV_TAC REAL_RING;
    INTEGER_INV_SUBRING_TAC]))))));;

(* ------------------------------------------------------------------------- *)
(* The value of f does not change when a matrix is multiplied on the right   *)
(* by [1 y; 0 1] or by [1 0; y 1], or on the left by [1 0; y 1], with y in   *)
(* M Z[1/q]. Hence the FIRST-ROW LEMMA: two elements of the principal        *)
(* congruence subgroup of level M with the same first row have the same      *)
(* image (they differ by the left factor [1 0; c' e - e' c, 1]).             *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_KERNEL_INVARIANT = prove
 (`!q M (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !a b c e y.
              ring_mat2 a b c e IN
              group_carrier(special_linear_group
               (subring_generated real_ring {inv(&q:real)})) /\
              y IN ideal_generated
                    (subring_generated real_ring {inv(&q:real)}) {&M:real}
              ==> (ring_mat2 a (b + a * y) c (e + c * y) IN
                   group_carrier(special_linear_group
                    (subring_generated real_ring {inv(&q:real)})) /\
                   f(ring_mat2 a (b + a * y) c (e + c * y)) =
                   f(ring_mat2 a b c e)) /\
                  (ring_mat2 (a + b * y) b (c + e * y) e IN
                   group_carrier(special_linear_group
                    (subring_generated real_ring {inv(&q:real)})) /\
                   f(ring_mat2 (a + b * y) b (c + e * y) e) =
                   f(ring_mat2 a b c e)) /\
                  (ring_mat2 a b (c + y * a) (e + y * b) IN
                   group_carrier(special_linear_group
                    (subring_generated real_ring {inv(&q:real)})) /\
                   f(ring_mat2 a b (c + y * a) (e + y * b)) =
                   f(ring_mat2 a b c e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_ELEMENTARY (fun ker ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `y:real` (CONJUNCT1 ker)) THEN
  MP_TAC(SPEC `y:real` (CONJUNCT2 ker)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(f:real^2^2->B)(ring_mat2 a b c e) IN group_carrier H`
  ASSUME_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SL2_INTEGER_INV_STEP_THEN hom
     [`a:real`; `b:real`; `c:real`; `e:real`;
      `&1:real`; `y:real`; `&0:real`; `&1:real`;
      `a:real`; `b + a * y:real`; `c:real`; `e + c * y:real`] []
     (fun e1 -> FIRST_ASSUM ACCEPT_TAC);
    SL2_INTEGER_INV_STEP_THEN hom
     [`a:real`; `b:real`; `c:real`; `e:real`;
      `&1:real`; `y:real`; `&0:real`; `&1:real`;
      `a:real`; `b + a * y:real`; `c:real`; `e + c * y:real`] []
     (fun e1 -> REWRITE_TAC[SYM e1] THEN ASM_SIMP_TAC[GROUP_MUL_RID]);
    SL2_INTEGER_INV_STEP_THEN hom
     [`a:real`; `b:real`; `c:real`; `e:real`;
      `&1:real`; `&0:real`; `y:real`; `&1:real`;
      `a + b * y:real`; `b:real`; `c + e * y:real`; `e:real`] []
     (fun e1 -> FIRST_ASSUM ACCEPT_TAC);
    SL2_INTEGER_INV_STEP_THEN hom
     [`a:real`; `b:real`; `c:real`; `e:real`;
      `&1:real`; `&0:real`; `y:real`; `&1:real`;
      `a + b * y:real`; `b:real`; `c + e * y:real`; `e:real`] []
     (fun e1 -> REWRITE_TAC[SYM e1] THEN ASM_SIMP_TAC[GROUP_MUL_RID]);
    SL2_INTEGER_INV_STEP_THEN hom
     [`&1:real`; `&0:real`; `y:real`; `&1:real`;
      `a:real`; `b:real`; `c:real`; `e:real`;
      `a:real`; `b:real`; `c + y * a:real`; `e + y * b:real`] []
     (fun e1 -> FIRST_ASSUM ACCEPT_TAC);
    SL2_INTEGER_INV_STEP_THEN hom
     [`&1:real`; `&0:real`; `y:real`; `&1:real`;
      `a:real`; `b:real`; `c:real`; `e:real`;
      `a:real`; `b:real`; `c + y * a:real`; `e + y * b:real`] []
     (fun e1 -> REWRITE_TAC[SYM e1] THEN ASM_SIMP_TAC[GROUP_MUL_LID])])))));;

let SL2_INTEGER_INV_FIRST_ROW = prove
 (`!q M (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !a b c e c' e'.
              ring_mat2 a b c e IN
              ring_principal_congruence_subgroup
               (subring_generated real_ring {inv(&q:real)})
               (ideal_generated (subring_generated real_ring {inv(&q:real)})
                                {&M:real}) /\
              ring_mat2 a b c' e' IN
              ring_principal_congruence_subgroup
               (subring_generated real_ring {inv(&q:real)})
               (ideal_generated (subring_generated real_ring {inv(&q:real)})
                                {&M:real})
              ==> f(ring_mat2 a b c' e') = f(ring_mat2 a b c e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_INVARIANT (fun inv ->
  REPEAT GEN_TAC THEN SL2_INTEGER_INV_CONGRUENCE_TAC THEN
  STRIP_TAC THEN SL2_INTEGER_INV_ENTRIES_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `e:real`;
                `c' * e - e' * c:real`] inv) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; INTEGER_INV_SUBRING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:real) + (c' * e - e' * c) * a = c' /\ e + (c' * e - e' * c) * b = e'`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MAP_EVERY UNDISCH_TAC
     [`a * e - b * c = &1`; `a * e' - b * c' = &1`] THEN
    CONV_TAC REAL_RING;
    SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* If M divides M' and M' divides a power of M, every element x of the       *)
(* principal congruence subgroup of level M has the same image under f as    *)
(* an element z of level M'. For x = [a b; c d] and s an inverse of a        *)
(* modulo M': z = W [1 0; -c s, 1] x [1, -b s; 0 1] with W Whitehead's       *)
(* matrix for (s,a), which is diagonal modulo M'.                            *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_LEVEL_DESCENT = prove
 (`!q M M' k (H:B group) f.
        prime q /\ M divides M' /\ M' divides M EXP k /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !x. x IN ring_principal_congruence_subgroup
                      (subring_generated real_ring {inv(&q:real)})
                      (ideal_generated
                        (subring_generated real_ring {inv(&q:real)})
                        {&M:real})
                ==> ?z. z IN ring_principal_congruence_subgroup
                              (subring_generated real_ring {inv(&q:real)})
                              (ideal_generated
                                (subring_generated real_ring {inv(&q:real)})
                                {&M':real}) /\
                        f z = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_WHITEHEAD (fun kw ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_INVARIANT (fun inv ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`; `d:real`] THEN
  SL2_INTEGER_INV_CONGRUENCE_TAC THEN STRIP_TAC THEN
  SL2_INTEGER_INV_ENTRIES_TAC THEN
  SUBGOAL_THEN `(f:real^2^2->B)(ring_mat2 a b c d) IN group_carrier H`
  ASSUME_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
  (* s, an inverse of a modulo M' *)
  MP_TAC(SPECL [`q:num`; `a:real`; `k:num`]
        INTEGER_INV_SUBRING_GEOMETRIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `&1 - a * s IN
      ideal_generated (subring_generated real_ring {inv(&q:real)})
                      {&M':real}`
    ASSUME_TAC THENL
     [REWRITE_TAC[th] THEN
      MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_MONO THEN
      EXISTS_TAC `M EXP k` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_POW THEN
      SUBGOAL_THEN `&1 - a = --(a - &1)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; INTEGER_INV_SUBRING_TAC];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `&1 - a * s IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_MONO THEN
    EXISTS_TAC `M':num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s - &1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [INTEGER_INV_SUBRING_DECOMP_TAC []
     `--(s * (a - &1)) - (&1 - a * s)`;
    ALL_TAC] THEN
  (* first step: x [1, -b s; 0 1] has entry 12 in M' Z[1/q] *)
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `d:real`; `--(b * s):real`]
        inv) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; INTEGER_INV_SUBRING_TAC];
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  ABBREV_TAC `b1:real = b + a * --(b * s)` THEN
  ABBREV_TAC `d1:real = d + c * --(b * s)` THEN
  SUBGOAL_THEN
   `b1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M':real}`
  ASSUME_TAC THENL
   [EXPAND_TAC "b1" THEN
    INTEGER_INV_SUBRING_DECOMP_TAC [] `b * (&1 - a * s)`;
    ALL_TAC] THEN
  SL2_INTEGER_INV_ENTRIES_TAC THEN
  (* second step: [1 0; -c s, 1] times this has entry 21 in M' Z[1/q] *)
  MP_TAC(SPECL [`a:real`; `b1:real`; `c:real`; `d1:real`; `--(c * s):real`]
        inv) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; INTEGER_INV_SUBRING_TAC];
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  ABBREV_TAC `c2:real = c + --(c * s) * a` THEN
  ABBREV_TAC `d2:real = d1 + --(c * s) * b1` THEN
  SUBGOAL_THEN
   `c2 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M':real}`
  ASSUME_TAC THENL
   [EXPAND_TAC "c2" THEN
    INTEGER_INV_SUBRING_DECOMP_TAC [] `c * (&1 - a * s)`;
    ALL_TAC] THEN
  SL2_INTEGER_INV_ENTRIES_TAC THEN
  (* third step: Whitehead's matrix for (s,a) *)
  MP_TAC(SPECL [`s:real`; `a:real`] (CONJUNCT1 kw)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
  SL2_INTEGER_INV_STEP_THEN hom
   [`s:real`; `&1 - s * a:real`; `s * a - &1:real`;
    `a * (&2 - s * a):real`;
    `a:real`; `b1:real`; `c2:real`; `d2:real`;
    `s * a + (&1 - s * a) * c2:real`;
    `s * b1 + (&1 - s * a) * d2:real`;
    `(s * a - &1) * a + (a * (&2 - s * a)) * c2:real`;
    `(s * a - &1) * b1 + (a * (&2 - s * a)) * d2:real`] []
   (fun e1 ->
  EXISTS_TAC
   `ring_mat2 (s * a + (&1 - s * a) * c2)
              (s * b1 + (&1 - s * a) * d2)
              ((s * a - &1) * a + (a * (&2 - s * a)) * c2)
              ((s * a - &1) * b1 + (a * (&2 - s * a)) * d2):real^2^2` THEN
  CONJ_TAC THENL
   [SL2_INTEGER_INV_CONGRUENCE_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [INTEGER_INV_SUBRING_DECOMP_TAC []
       `--(&1 - a * s) + (&1 - a * s) * c2`;
      INTEGER_INV_SUBRING_DECOMP_TAC []
       `s * b1 + (&1 - a * s) * d2`;
      INTEGER_INV_SUBRING_DECOMP_TAC []
       `--(&1 - a * s) * a + (a * (&2 - s * a)) * c2`;
      INTEGER_INV_SUBRING_DECOMP_TAC [`a * d2 - b1 * c2 = &1`]
       `--(&1 - a * s) * b1 + (&1 - a * s) +
        (&2 - s * a) * (b1 * c2)`];
    REWRITE_TAC[SYM e1] THEN ASM_SIMP_TAC[GROUP_MUL_LID]])))))));;

(* ------------------------------------------------------------------------- *)
(* The image of [q^t 0; 0 q^-t] is the t-th power of the image of            *)
(* [q 0; 0 1/q].                                                             *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_HOMOMORPHISM_DIAGONAL_POW = prove
 (`!q (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B)
        ==> !t. f(ring_mat2 (&q pow t) (&0) (&0) (inv(&q) pow t)) =
                group_pow H (f(ring_mat2 (&q) (&0) (&0) (inv(&q)))) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(&q:real) * inv(&q) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[real_pow; group_pow];
    POP_ASSUM(fun ih ->
      SUBGOAL_THEN `(&q:real) pow t * inv(&q) pow t = &1` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM REAL_POW_MUL; REAL_POW_ONE]; ALL_TAC] THEN
      REWRITE_TAC[real_pow; group_pow; SYM ih] THEN
      SL2_INTEGER_INV_STEP_THEN hom
       [`&q:real`; `&0:real`; `&0:real`; `inv(&q:real)`;
        `(&q:real) pow t`; `&0:real`; `&0:real`; `inv(&q:real) pow t`;
        `&q * (&q:real) pow t`; `&0:real`; `&0:real`;
        `inv(&q:real) * inv(&q) pow t`] []
       (fun e1 -> REWRITE_TAC[e1]))]))));;

(* ------------------------------------------------------------------------- *)
(* MENNICKE'S LEMMA 2.1. The key fact: let x = [a b; c e] lie in the         *)
(* principal congruence subgroup of level M, let u v = 1 and                 *)
(* (u^2 - 1) b = a y with y in Z[1/q]. Then the images of [u 0; 0 v] and of  *)
(* x commute. Indeed y lies in M Z[1/q], the conjugate [a, u^2 b; v^2 c, e]  *)
(* of x has the first row (a, b + a y) of x [1 y; 0 1], and the first-row    *)
(* lemma applies.                                                            *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_DIAGONAL_KEY = prove
 (`!q M (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !a b c e u v y.
              ring_mat2 a b c e IN
              ring_principal_congruence_subgroup
               (subring_generated real_ring {inv(&q:real)})
               (ideal_generated (subring_generated real_ring {inv(&q:real)})
                                {&M:real}) /\
              u IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
              v IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
              u * v = &1 /\
              y IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
              (u pow 2 - &1) * b = a * y
              ==> group_mul H (f(ring_mat2 u (&0) (&0) v))
                              (f(ring_mat2 a b c e)) =
                  group_mul H (f(ring_mat2 a b c e))
                              (f(ring_mat2 u (&0) (&0) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_INVARIANT (fun inv ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_FIRST_ROW (fun fr ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  REPEAT GEN_TAC THEN SL2_INTEGER_INV_CONGRUENCE_TAC THEN
  STRIP_TAC THEN SL2_INTEGER_INV_ENTRIES_TAC THEN
  SUBGOAL_THEN
   `y IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [INTEGER_INV_SUBRING_DECOMP_TAC [`(u pow 2 - &1) * b = a * y`]
     `(u pow 2 - &1) * b - (a - &1) * y`;
    ALL_TAC] THEN
  (* x [1 y; 0 1] *)
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `e:real`; `y:real`] inv) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `(b:real) + a * y = u pow 2 * b` SUBST1_TAC THENL
   [UNDISCH_TAC `(u pow 2 - &1) * b = a * y` THEN CONV_TAC REAL_RING;
    STRIP_TAC] THEN
  (* the conjugate of x *)
  SUBGOAL_THEN
   `ring_mat2 a (u pow 2 * b) (v pow 2 * c) e IN
    group_carrier(special_linear_group
     (subring_generated real_ring {inv(&q:real)}))`
  ASSUME_TAC THENL
   [SL2_INTEGER_INV_MAT2_TAC [`a * e - b * c = &1`; `u * v = &1`];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`a:real`; `u pow 2 * b:real`; `c:real`; `e + c * y:real`;
    `v pow 2 * c:real`; `e:real`] fr) THEN
  ANTS_TAC THENL
   [SL2_INTEGER_INV_CONGRUENCE_TAC THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE INTEGER_INV_SUBRING_TAC ORELSE
     INTEGER_INV_SUBRING_DECOMP_TAC [] `(e - &1) + c * y`);
    DISCH_TAC] THEN
  SL2_INTEGER_INV_STEP_THEN hom
   [`u:real`; `&0:real`; `&0:real`; `v:real`;
    `a:real`; `b:real`; `c:real`; `e:real`;
    `u * a:real`; `u * b:real`; `v * c:real`; `v * e:real`] []
   (fun e1 ->
  SL2_INTEGER_INV_STEP_THEN hom
   [`a:real`; `u pow 2 * b:real`; `v pow 2 * c:real`; `e:real`;
    `u:real`; `&0:real`; `&0:real`; `v:real`;
    `u * a:real`; `u * b:real`; `v * c:real`; `v * e:real`]
   [`u * v = &1`]
   (fun e2 ->
  REWRITE_TAC[e1] THEN REWRITE_TAC[SYM e2] THEN
  ASM_REWRITE_TAC[]))))))));;

(* ------------------------------------------------------------------------- *)
(* One prime: let the first row of x be (a ua, b ub) with integers a, b and  *)
(* units ua, ub, and let the integer a + M b x' divide q^(2 t) - 1. Then the *)
(* images of [q^t 0; 0 q^-t] and of x commute: x [1 0; M x' ua / ub, 1] has  *)
(* the same image as x and the first row ((a + M b x') ua, b ub), to which   *)
(* the key fact applies.                                                     *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_DIAGONAL_STEP = prove
 (`!q M (H:B group) f.
        prime q /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !(a:int) b c e ua va ub vb x w t.
              ring_mat2 (real_of_int a * ua) (real_of_int b * ub) c e IN
              ring_principal_congruence_subgroup
               (subring_generated real_ring {inv(&q:real)})
               (ideal_generated (subring_generated real_ring {inv(&q:real)})
                                {&M:real}) /\
              ua IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
              va IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
              ua * va = &1 /\
              ub IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
              vb IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
              ub * vb = &1 /\
              (a + (&M * b) * x) * w = &q pow (2 * t) - &1
              ==> group_mul H
                   (f(ring_mat2 (&q pow t) (&0) (&0) (inv(&q) pow t)))
                   (f(ring_mat2 (real_of_int a * ua) (real_of_int b * ub)
                                c e)) =
                  group_mul H
                   (f(ring_mat2 (real_of_int a * ua) (real_of_int b * ub)
                                c e))
                   (f(ring_mat2 (&q pow t) (&0) (&0) (inv(&q) pow t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_INVARIANT (fun inv ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_DIAGONAL_KEY (fun key ->
  REPEAT GEN_TAC THEN SL2_INTEGER_INV_CONGRUENCE_TAC THEN
  STRIP_TAC THEN SL2_INTEGER_INV_ENTRIES_TAC THEN
  UNDISCH_TAC `(a + (&M * b) * x) * w:int = &q pow (2 * t) - &1` THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_mul_th; int_add_th; int_sub_th; int_pow_th;
              int_of_num_th] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&q:real) pow (2 * t) = (&q pow t) pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&q:real) pow t * inv(&q) pow t = &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SUBGOAL_THEN `(&q:real) * inv(&q) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
      REWRITE_TAC[REAL_POW_ONE]];
    ALL_TAC] THEN
  ABBREV_TAC `y0:real = &M * real_of_int x * ua * vb` THEN
  SUBGOAL_THEN
   `y0 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`real_of_int a * ua`; `real_of_int b * ub`; `c:real`; `e:real`;
    `y0:real`] inv) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `real_of_int a * ua + (real_of_int b * ub) * y0 =
    (real_of_int a + (&M * real_of_int b) * real_of_int x) * ua`
  SUBST1_TAC THENL
   [EXPAND_TAC "y0" THEN UNDISCH_TAC `ub * vb = &1` THEN
    CONV_TAC REAL_RING;
    STRIP_TAC] THEN
  MP_TAC(SPECL
   [`(real_of_int a + (&M * real_of_int b) * real_of_int x) * ua`;
    `real_of_int b * ub`; `c + e * y0:real`; `e:real`;
    `(&q:real) pow t`; `inv(&q:real) pow t`;
    `real_of_int w * real_of_int b * ub * va`] key) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SL2_INTEGER_INV_CONGRUENCE_TAC THEN
      REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE INTEGER_INV_SUBRING_TAC ORELSE
       INTEGER_INV_SUBRING_DECOMP_TAC
        [`ub * vb = &1`; `&M * real_of_int x * ua * vb = y0`]
        `(real_of_int a * ua - &1) + (real_of_int b * ub) * y0`);
      INTEGER_INV_SUBRING_TAC;
      INTEGER_INV_SUBRING_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      INTEGER_INV_SUBRING_TAC;
      MAP_EVERY UNDISCH_TAC
       [`(real_of_int a + (&M * real_of_int b) * real_of_int x) *
         real_of_int w = &q pow (2 * t) - &1`;
        `(&q:real) pow (2 * t) = (&q pow t) pow 2`;
        `ua * va = &1`] THEN
      CONV_TAC REAL_RING];
    ASM_REWRITE_TAC[]])));;

(* ------------------------------------------------------------------------- *)
(* MENNICKE'S LEMMA 2.1: the image of [q 0; 0 1/q] commutes with the image   *)
(* of the principal congruence subgroup of level M. For x with first row     *)
(* (a ua, b ub), b <> 0, the integers a and M b are coprime; Dirichlet's     *)
(* theorem gives two primes of the form +-(a + M b x') such that, by the     *)
(* previous lemma, the t1-th and the t2-th power of the image of             *)
(* [q 0; 0 1/q] commute with the image of x, where t1 divides t2 + 1; hence  *)
(* so does the image itself.                                                 *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_DIAGONAL_CENTRAL = prove
 (`!q M (H:B group) f.
        prime q /\ ~(M = 0) /\ coprime(M,q) /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !x. x IN ring_principal_congruence_subgroup
                      (subring_generated real_ring {inv(&q:real)})
                      (ideal_generated
                        (subring_generated real_ring {inv(&q:real)})
                        {&M:real})
                ==> group_mul H (f(ring_mat2 (&q) (&0) (&0) (inv(&q))))
                                (f x) =
                    group_mul H (f x)
                                (f(ring_mat2 (&q) (&0) (&0) (inv(&q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(&q:real) * inv(&q) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `M = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`q:num`; `H:B group`; `f:real^2^2->B`]
          SL2_INTEGER_INV_HOMOMORPHISM_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:real^2^2` THEN
    REWRITE_TAC[ring_principal_congruence_subgroup; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:real^2^2->B)(ring_mat2 (&q) (&0) (&0) (inv(&q))) = group_id H /\
      f x = group_id H`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
       [SL2_INTEGER_INV_MEMBER_TAC; ASM_REWRITE_TAC[]];
      REFL_TAC];
    ALL_TAC] THEN
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_DIAGONAL_KEY (fun key ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_DIAGONAL_STEP (fun step ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_HOMOMORPHISM_DIAGONAL_POW (fun dpow ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`; `e:real`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    SL2_INTEGER_INV_CONGRUENCE_RULE) THEN
  SL2_INTEGER_INV_ENTRIES_TAC THEN
  ASM_CASES_TAC `b = &0` THENL
   [MP_TAC(SPECL
     [`a:real`; `b:real`; `c:real`; `e:real`;
      `&q:real`; `inv(&q:real)`; `&0:real`] key) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; INTEGER_INV_SUBRING_TAC;
        INTEGER_INV_SUBRING_TAC; FIRST_ASSUM ACCEPT_TAC;
        INTEGER_INV_SUBRING_TAC;
        UNDISCH_TAC `b = &0` THEN CONV_TAC REAL_RING];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `M:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the first row as (ai ua, bi ub) *)
  MP_TAC(SPECL [`q:num`; `a:real`] INTEGER_INV_SUBRING_COPRIME_PART) THEN
  MP_TAC(SPECL [`q:num`; `b:real`] INTEGER_INV_SUBRING_COPRIME_PART) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`bi:int`; `ub:real`; `vb:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`ai:int`; `ua:real`; `va:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(ai:int,bi)` ASSUME_TAC THENL
   [MATCH_MP_TAC SL2_INTEGER_INV_FIRST_ROW_COPRIME THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `ua:real`; `ub:real`; `c:real`; `e:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(ai:int,&M)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGER_INV_SUBRING_CONG_1_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `ua:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bi:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `real_of_int(&0) * ub = b` THEN
    REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the two primes *)
  MP_TAC(SPECL [`q:num`; `ai:int`; `&M * bi:int`] MENNICKE_PRIME_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; INT_COPRIME_RMUL] THEN NO_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`t1:num`; `t2:num`; `x1:int`; `x2:int`; `w1:int`; `w2:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`ai:int`; `bi:int`; `c:real`; `e:real`; `ua:real`; `va:real`;
    `ub:real`; `vb:real`; `x2:int`; `w2:int`; `t2:num`] step) THEN
  MP_TAC(SPECL
   [`ai:int`; `bi:int`; `c:real`; `e:real`; `ua:real`; `va:real`;
    `ub:real`; `vb:real`; `x1:int`; `w1:int`; `t1:num`] step) THEN
  ASM_REWRITE_TAC[dpow] THEN DISCH_TAC THEN DISCH_TAC THEN
  (* the group argument *)
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 (&q) (&0) (&0) (inv(&q))) IN group_carrier H /\
    (f:real^2^2->B)(ring_mat2 a b c e) IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_COMMUTES_MUL_RCANCEL THEN
  EXISTS_TAC
   `group_pow H ((f:real^2^2->B)(ring_mat2 (&q) (&0) (&0) (inv(&q)))) t2` THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 group_pow)] THEN
  UNDISCH_TAC `t1 divides t2 + 1` THEN
  REWRITE_TAC[divides; GSYM ADD1; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_MUL] THEN MATCH_MP_TAC GROUP_COMMUTES_POW THEN
  ASM_SIMP_TAC[GROUP_POW])))))));;

(* ------------------------------------------------------------------------- *)
(* The same for all powers [q^t 0; 0 q^-t].                                  *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_DIAGONAL_POW_CENTRAL = prove
 (`!q M (H:B group) f.
        prime q /\ ~(M = 0) /\ coprime(M,q) /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !x t. x IN ring_principal_congruence_subgroup
                        (subring_generated real_ring {inv(&q:real)})
                        (ideal_generated
                          (subring_generated real_ring {inv(&q:real)})
                          {&M:real})
                  ==> group_mul H
                       (f(ring_mat2 (&q pow t) (&0) (&0) (inv(&q) pow t)))
                       (f x) =
                      group_mul H (f x)
                       (f(ring_mat2 (&q pow t) (&0) (&0) (inv(&q) pow t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(&q:real) * inv(&q) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_DIAGONAL_CENTRAL (fun dc ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_HOMOMORPHISM_DIAGONAL_POW (fun dpow ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  REPEAT STRIP_TAC THEN REWRITE_TAC[dpow] THEN
  MATCH_MP_TAC GROUP_COMMUTES_POW THEN REPEAT CONJ_TAC THENL
   [SL2_INTEGER_INV_IMAGE_TAC;
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC SL2_INTEGER_INV_CONGRUENCE_SUBSET THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC dc THEN ASM_REWRITE_TAC[]]))))));;

(* ------------------------------------------------------------------------- *)
(* MENNICKE'S LEMMA 2.2 for an ADMISSIBLE level M: q^(2 s0) - 1 = M c0 with  *)
(* c0 prime to M. Then the image of [1 0; 1 1] commutes with the image of    *)
(* the principal congruence subgroup of level M. For x with first row        *)
(* (a, b), a = ai ua, b = M b1 ub: Dirichlet's theorem gives a prime         *)
(* l = b1 + y ai with (l - 1)/2 prime to M, and then s and t0 prime to M     *)
(* with q^(2 s) - 1 = M l t0. Replace x by x' = x [1, M y ub/ua; 0 1], with  *)
(* first row (a, b'), b' = M l ub. For tu = ai t0 ua/ub the conjugate        *)
(* w = [1 0; -tu, 1] x' [1 0; tu, 1] has first row (a q^(2 s), b'), and      *)
(* [q^-s 0; 0 q^s] w [q^-s 0; 0 q^s] has the first row of x'; by the         *)
(* first-row lemma, Lemma 2.1 and Whitehead's identity for q^(-2 s), w and   *)
(* x' have the same image: the image of [1 0; tu, 1] commutes with that of   *)
(* x. Finally 1 = k tu + (1 - k tu) with an integer k and 1 - k tu in        *)
(* M Z[1/q].                                                                 *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_LOWER_CENTRAL_ADMISSIBLE = prove
 (`!q M s0 (c0:int) (H:B group) f.
        prime q /\ ~(M = 0) /\ coprime(M,q) /\
        &q pow (2 * s0) - &1 = &M * c0 /\ coprime(c0,&M) /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !x. x IN ring_principal_congruence_subgroup
                      (subring_generated real_ring {inv(&q:real)})
                      (ideal_generated
                        (subring_generated real_ring {inv(&q:real)})
                        {&M:real})
                ==> group_mul H (f(ring_mat2 (&1) (&0) (&1) (&1))) (f x) =
                    group_mul H (f x) (f(ring_mat2 (&1) (&0) (&1) (&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `M = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`q:num`; `H:B group`; `f:real^2^2->B`]
          SL2_INTEGER_INV_HOMOMORPHISM_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:real^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:real^2^2->B)(ring_mat2 (&1) (&0) (&1) (&1)) = group_id H /\
      f x = group_id H`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
       [SL2_INTEGER_INV_MEMBER_TAC;
        MATCH_MP_TAC SL2_INTEGER_INV_CONGRUENCE_SUBSET THEN
        EXISTS_TAC `1` THEN ASM_REWRITE_TAC[]];
      REFL_TAC];
    ALL_TAC] THEN
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_ADD (fun add ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_ELEMENTARY (fun ker ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_WHITEHEAD (fun kw ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_KERNEL_INVARIANT (fun inv ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_FIRST_ROW (fun fr ->
  SL2_INTEGER_INV_TOOL_THEN [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_DIAGONAL_POW_CENTRAL (fun dpc ->
  SL2_INTEGER_INV_HOM_THEN SL2_INTEGER_INV_HOMOMORPHISM_MUL
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hom ->
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`; `e:real`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    SL2_INTEGER_INV_CONGRUENCE_RULE) THEN
  SL2_INTEGER_INV_ENTRIES_TAC THEN
  (* the case b = 0: [1 0; -1 1] x [1 0; 1 1] has the first row of x *)
  ASM_CASES_TAC `b = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 a (&0) (c + e - a) e IN
      group_carrier(special_linear_group
       (subring_generated real_ring {inv(&q:real)}))`
    ASSUME_TAC THENL
     [SL2_INTEGER_INV_MAT2_TAC [`a * e - &0 * c = &1`]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`a:real`; `&0:real`; `c:real`; `e:real`; `c + e - a:real`; `e:real`]
     fr) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SL2_INTEGER_INV_CONGRUENCE_TAC THEN
      REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE INTEGER_INV_SUBRING_TAC ORELSE
       INTEGER_INV_SUBRING_DECOMP_TAC [] `c + (e - &1) - (a - &1)`);
      DISCH_TAC] THEN
    SL2_INTEGER_INV_STEP_THEN hom
     [`a:real`; `&0:real`; `c:real`; `e:real`;
      `&1:real`; `&0:real`; `&1:real`; `&1:real`;
      `a:real`; `&0:real`; `c + e:real`; `e:real`] []
     (fun e1 ->
    SL2_INTEGER_INV_STEP_THEN hom
     [`&1:real`; `&0:real`; `&1:real`; `&1:real`;
      `a:real`; `&0:real`; `c + e - a:real`; `e:real`;
      `a:real`; `&0:real`; `c + e:real`; `e:real`] []
     (fun e2 ->
    REWRITE_TAC[e1] THEN REWRITE_TAC[SYM e2] THEN ASM_REWRITE_TAC[]));
    ALL_TAC] THEN
  (* the first row as (ai ua, M b1 ub) *)
  SUBGOAL_THEN `~(a = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `M:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `a:real`] INTEGER_INV_SUBRING_COPRIME_PART) THEN
  MP_TAC(SPECL [`q:num`; `b:real`] INTEGER_INV_SUBRING_COPRIME_PART) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`bi:int`; `ub:real`; `vb:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`ai:int`; `ua:real`; `va:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(ai:int,bi)` ASSUME_TAC THENL
   [MATCH_MP_TAC SL2_INTEGER_INV_FIRST_ROW_COPRIME THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `ua:real`; `ub:real`; `c:real`; `e:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(ai:int,&M)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGER_INV_SUBRING_CONG_1_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `ua:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&M:int) divides bi` MP_TAC THENL
   [MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_UNIT_MULTIPLE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `ub:real`; `vb:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b1:int` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `coprime(ai:int,b1) /\ ~(ai = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `coprime(ai:int,&M * b1)` THEN CONV_TAC INTEGER_RULE;
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `real_of_int(&0) * ua = a` THEN
      REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `real_of_int(&M * b1) * ub = b` THEN
  REWRITE_TAC[int_mul_th; int_of_num_th] THEN DISCH_TAC THEN
  (* the prime l and the exponent s *)
  MP_TAC(SPECL [`q:num`; `M:num`; `ai:int`; `b1:int`]
        MENNICKE_PRIME_HALF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `y:int`; `h:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`; `l:num`; `h:num`; `s0:num`; `c0:int`]
        MENNICKE_EXPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:num`; `t0:int`] THEN STRIP_TAC THEN
  UNDISCH_TAC `&l:int = b1 + y * ai` THEN
  DISCH_THEN(MP_TAC o SYM o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN DISCH_TAC THEN
  UNDISCH_TAC `(&q:int) pow (2 * s) - &1 = &M * &l * t0` THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_sub_th; int_pow_th; int_mul_th; int_of_num_th] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&q:real) pow (2 * s) = (&q pow s) pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&q:real) pow s * inv(&q) pow s = &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SUBGOAL_THEN `(&q:real) * inv(&q) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
      REWRITE_TAC[REAL_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&q:real) pow s IN
    ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
    inv(&q:real) pow s IN
    ring_carrier(subring_generated real_ring {inv(&q:real)})`
  STRIP_ASSUME_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  ABBREV_TAC `us:real = &q pow s` THEN
  ABBREV_TAC `vs:real = inv(&q) pow s` THEN
  (* x' = x [1 y1; 0 1] with first row (a, bp) *)
  ABBREV_TAC `y1:real = &M * real_of_int y * ub * va` THEN
  ABBREV_TAC `bp:real = &M * &l * ub` THEN
  SUBGOAL_THEN
   `y1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)})
                    {&M:real} /\
    bp IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["y1"; "bp"] THEN INTEGER_INV_SUBRING_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `e:real`; `y1:real`] inv) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `(b:real) + a * y1 = bp` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`real_of_int ai * ua = a`; `(&M * real_of_int b1) * ub = b`;
      `real_of_int b1 + real_of_int y * real_of_int ai = &l`;
      `ua * va = &1`; `&M * real_of_int y * ub * va = y1`;
      `&M * &l * ub = bp`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `ep:real = e + c * y1` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun exx ->
  SL2_INTEGER_INV_ENTRIES_TAC THEN
  SUBGOAL_THEN
   `ep - &1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [INTEGER_INV_SUBRING_DECOMP_TAC [`(e:real) + c * y1 = ep`]
     `(e - &1) + c * y1`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 a bp c ep IN
    ring_principal_congruence_subgroup
     (subring_generated real_ring {inv(&q:real)})
     (ideal_generated (subring_generated real_ring {inv(&q:real)})
                      {&M:real})`
  ASSUME_TAC THENL
   [SL2_INTEGER_INV_CONGRUENCE_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* tu, and a + bp tu = a q^(2 s) *)
  ABBREV_TAC `tu:real = real_of_int ai * real_of_int t0 * ua * vb` THEN
  SUBGOAL_THEN
   `tu IN ring_carrier(subring_generated real_ring {inv(&q:real)})`
  ASSUME_TAC THENL
   [EXPAND_TAC "tu" THEN INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `us pow 2 - &1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [INTEGER_INV_SUBRING_DECOMP_TAC
     [`(&q:real) pow (2 * s) - &1 = &M * &l * real_of_int t0`;
      `(&q:real) pow (2 * s) = us pow 2`]
     `&M * (&l * real_of_int t0)`;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:real) + bp * tu = a * us pow 2` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`real_of_int ai * ua = a`; `&M * &l * ub = bp`;
      `real_of_int ai * real_of_int t0 * ua * vb = tu`; `ub * vb = &1`;
      `(&q:real) pow (2 * s) - &1 = &M * &l * real_of_int t0`;
      `(&q:real) pow (2 * s) = us pow 2`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* x' [1 0; tu 1] = [1 0; tu 1] w *)
  SL2_INTEGER_INV_STEP_THEN hom
   [`a:real`; `bp:real`; `c:real`; `ep:real`;
    `&1:real`; `&0:real`; `tu:real`; `&1:real`;
    `(a:real) * us pow 2`; `bp:real`; `c + ep * tu:real`; `ep:real`]
   [`(a:real) + bp * tu = a * us pow 2`]
   (fun e3 ->
  ABBREV_TAC `cy:real = c + ep * tu - tu * (a * us pow 2)` THEN
  ABBREV_TAC `ey:real = ep - tu * bp` THEN
  SUBGOAL_THEN
   `cy IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
    ey IN ring_carrier(subring_generated real_ring {inv(&q:real)})`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cy"; "ey"] THEN INTEGER_INV_SUBRING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a * us pow 2) bp cy ey IN
    group_carrier(special_linear_group
     (subring_generated real_ring {inv(&q:real)}))`
  ASSUME_TAC THENL
   [SL2_INTEGER_INV_MAT2_TAC
     [`a * ep - bp * c = &1`; `(a:real) + bp * tu = a * us pow 2`;
      `(c:real) + ep * tu - tu * (a * us pow 2) = cy`;
      `(ep:real) - tu * bp = ey`];
    ALL_TAC] THEN
  SL2_INTEGER_INV_STEP_THEN hom
   [`&1:real`; `&0:real`; `tu:real`; `&1:real`;
    `(a:real) * us pow 2`; `bp:real`; `cy:real`; `ey:real`;
    `(a:real) * us pow 2`; `bp:real`; `c + ep * tu:real`; `ep:real`]
   [`(c:real) + ep * tu - tu * (a * us pow 2) = cy`;
    `(ep:real) - tu * bp = ey`]
   (fun e4 ->
  (* w lies in the congruence subgroup *)
  SUBGOAL_THEN
   `cy IN
    ideal_generated (subring_generated real_ring {inv(&q:real)})
                    {&M:real} /\
    ey - &1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)})
                    {&M:real} /\
    a * us pow 2 - &1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [INTEGER_INV_SUBRING_DECOMP_TAC
       [`(c:real) + ep * tu - tu * (a * us pow 2) = cy`;
        `(a:real) + bp * tu = a * us pow 2`]
       `c + tu * ((ep - &1) - (a - &1) - bp * tu)`;
      INTEGER_INV_SUBRING_DECOMP_TAC [`(ep:real) - tu * bp = ey`]
       `(ep - &1) - tu * bp`;
      INTEGER_INV_SUBRING_DECOMP_TAC [`(a:real) + bp * tu = a * us pow 2`]
       `(a - &1) + bp * tu`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a * us pow 2) bp cy ey IN
    ring_principal_congruence_subgroup
     (subring_generated real_ring {inv(&q:real)})
     (ideal_generated (subring_generated real_ring {inv(&q:real)})
                      {&M:real})`
  ASSUME_TAC THENL
   [SL2_INTEGER_INV_CONGRUENCE_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* v = [vs 0; 0 us] w [vs 0; 0 us] has the first row of x' *)
  SL2_INTEGER_INV_STEP_THEN hom
   [`vs:real`; `&0:real`; `&0:real`; `us:real`;
    `(a:real) * us pow 2`; `bp:real`; `cy:real`; `ey:real`;
    `vs * (a * us pow 2):real`; `vs * bp:real`; `us * cy:real`;
    `us * ey:real`] []
   (fun e5 ->
  SL2_INTEGER_INV_STEP_THEN hom
   [`vs * (a * us pow 2):real`; `vs * bp:real`; `us * cy:real`;
    `us * ey:real`;
    `vs:real`; `&0:real`; `&0:real`; `us:real`;
    `a:real`; `bp:real`; `cy:real`; `us pow 2 * ey:real`]
   [`us * vs = &1`]
   (fun e6 ->
  SL2_INTEGER_INV_STEP_THEN hom
   [`us:real`; `&0:real`; `&0:real`; `vs:real`;
    `vs:real`; `&0:real`; `&0:real`; `us:real`;
    `&1:real`; `&0:real`; `&0:real`; `&1:real`]
   [`us * vs = &1`]
   (fun e7 ->
  SL2_INTEGER_INV_STEP_THEN hom
   [`vs:real`; `&0:real`; `&0:real`; `us:real`;
    `vs:real`; `&0:real`; `&0:real`; `us:real`;
    `(vs:real) pow 2`; `&0:real`; `&0:real`; `(us:real) pow 2`] []
   (fun e9 ->
  (* the images in H that occur below *)
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 us (&0) (&0) vs) IN group_carrier H /\
    (f:real^2^2->B)(ring_mat2 vs (&0) (&0) us) IN group_carrier H /\
    (f:real^2^2->B)(ring_mat2 (a * us pow 2) bp cy ey) IN group_carrier H /\
    (f:real^2^2->B)(ring_mat2 a b c e) IN group_carrier H /\
    (f:real^2^2->B)(ring_mat2 (&1) (&0) tu (&1)) IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
  (* Lemma 2.1 for w, and its consequence for [vs 0; 0 us] *)
  MP_TAC(SPECL
   [`ring_mat2 (a * us pow 2) bp cy ey:real^2^2`; `s:num`] dpc) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul H ((f:real^2^2->B)(ring_mat2 vs (&0) (&0) us))
                (f(ring_mat2 (a * us pow 2) bp cy ey)) =
    group_mul H (f(ring_mat2 (a * us pow 2) bp cy ey))
                (f(ring_mat2 vs (&0) (&0) us))`
  (LABEL_TAC "comm") THENL
   [SUBGOAL_THEN
     `(f:real^2^2->B)(ring_mat2 vs (&0) (&0) us) =
      group_inv H (f(ring_mat2 us (&0) (&0) vs))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
      ASM_REWRITE_TAC[e7];
      MATCH_MP_TAC GROUP_COMMUTES_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul H ((f:real^2^2->B)(ring_mat2 vs (&0) (&0) us))
                (f(ring_mat2 vs (&0) (&0) us)) = group_id H`
  (LABEL_TAC "sq") THENL
   [REWRITE_TAC[e9] THEN MATCH_MP_TAC(CONJUNCT2 kw) THEN
    REPEAT CONJ_TAC THENL
     [INTEGER_INV_SUBRING_TAC; INTEGER_INV_SUBRING_TAC;
      UNDISCH_TAC `us * vs = &1` THEN CONV_TAC REAL_RING;
      INTEGER_INV_SUBRING_DECOMP_TAC [`us * vs = &1`]
       `--(vs pow 2 * (us pow 2 - &1))`];
    ALL_TAC] THEN
  (* the first-row lemma for v and x' *)
  MP_TAC(SPECL
   [`a:real`; `bp:real`; `c:real`; `ep:real`; `cy:real`;
    `us pow 2 * ey:real`] fr) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SL2_INTEGER_INV_CONGRUENCE_TAC THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     INTEGER_INV_SUBRING_DECOMP_TAC []
      `us pow 2 * (ey - &1) + (us pow 2 - &1)`);
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 (a * us pow 2) bp cy ey) =
    f(ring_mat2 a bp c ep)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(f:real^2^2->B)(ring_mat2 a bp cy (us pow 2 * ey))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[SYM e6] THEN REWRITE_TAC[SYM e5] THEN
    USE_THEN "comm" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RID];
    ALL_TAC] THEN
  (* the image of [1 0; tu 1] commutes with the image of x *)
  SUBGOAL_THEN
   `group_mul H ((f:real^2^2->B)(ring_mat2 (&1) (&0) tu (&1)))
                (f(ring_mat2 a b c e)) =
    group_mul H (f(ring_mat2 a b c e))
                (f(ring_mat2 (&1) (&0) tu (&1)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SYM exx] THEN REWRITE_TAC[e3] THEN
    REWRITE_TAC[SYM e4] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the parameters t with [1 0; t 1] commuting with x form a group *)
  MP_TAC(ISPEC
   `\t:real. t IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
             group_mul H ((f:real^2^2->B)(ring_mat2 (&1) (&0) t (&1)))
                         (f(ring_mat2 a b c e)) =
             group_mul H (f(ring_mat2 a b c e))
                         (f(ring_mat2 (&1) (&0) t (&1)))`
   REAL_ADDITIVE_INT_MULTIPLES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [INTEGER_INV_SUBRING_TAC;
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
      MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`x:real`; `y:real`] (CONJUNCT1 add)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC GROUP_COMMUTES_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN SL2_INTEGER_INV_IMAGE_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      CONJ_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:real^2^2->B)(ring_mat2 (&1) (&0) (--x) (&1)) IN group_carrier H /\
        (f:real^2^2->B)(ring_mat2 (&1) (&0) x (&1)) IN group_carrier H`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:real^2^2->B)(ring_mat2 (&1) (&0) (--x) (&1)) =
        group_inv H (f(ring_mat2 (&1) (&0) x (&1)))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`--x:real`; `x:real`] (CONJUNCT1 add)) THEN
        ANTS_TAC THENL
         [INTEGER_INV_SUBRING_TAC; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[REAL_ADD_LINV];
        MATCH_MP_TAC GROUP_COMMUTES_INV THEN ASM_REWRITE_TAC[]]];
    DISCH_TAC] THEN
  (* an integer k with k tu congruent to 1 modulo M *)
  MP_TAC(SPECL
   [`q:num`; `M:num`; `ai * t0:int`; `ua * vb:real`; `va * ub:real`]
   INTEGER_INV_SUBRING_INVERSE_MOD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_COPRIME_LMUL] THEN REPEAT CONJ_TAC THENL
     [INTEGER_INV_SUBRING_TAC; INTEGER_INV_SUBRING_TAC;
      MAP_EVERY UNDISCH_TAC [`ua * va = &1`; `ub * vb = &1`] THEN
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  REWRITE_TAC[int_mul_th] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN
   `real_of_int k * tu - &1 IN
    ideal_generated (subring_generated real_ring {inv(&q:real)}) {&M:real}`
  ASSUME_TAC THENL
   [INTEGER_INV_SUBRING_DECOMP_TAC
     [`real_of_int ai * real_of_int t0 * ua * vb = tu`]
     `real_of_int k * ((real_of_int ai * real_of_int t0) * (ua * vb)) - &1`;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`tu:real`; `k:int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `--(real_of_int k * tu - &1)` (CONJUNCT1 ker)) THEN
  ANTS_TAC THENL [INTEGER_INV_SUBRING_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 (&1) (&0) (real_of_int k * tu) (&1)) IN
    group_carrier H`
  ASSUME_TAC THENL [SL2_INTEGER_INV_IMAGE_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 (&1) (&0) (&1) (&1)) =
    f(ring_mat2 (&1) (&0) (real_of_int k * tu) (&1))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL
     [`real_of_int k * tu`; `--(real_of_int k * tu - &1)`]
     (CONJUNCT1 add)) THEN
    ANTS_TAC THENL [INTEGER_INV_SUBRING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `real_of_int k * tu + --(real_of_int k * tu - &1) = &1`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    FIRST_ASSUM ACCEPT_TAC]))))))))))))))))));;

(* ------------------------------------------------------------------------- *)
(* For an admissible level M the images of ALL elements of SL_2(Z[1/q])      *)
(* commute with the image of the principal congruence subgroup of level M:   *)
(* the elements with this property form a normal subgroup (the congruence    *)
(* subgroup is normal), which contains [1 0; 1 1] by the previous lemma and  *)
(* is therefore everything.                                                  *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_INV_CENTRAL_ADMISSIBLE = prove
 (`!q M s0 (c0:int) (H:B group) f.
        prime q /\ ~(M = 0) /\ coprime(M,q) /\
        &q pow (2 * s0) - &1 = &M * c0 /\ coprime(c0,&M) /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !z x. z IN group_carrier(special_linear_group
                        (subring_generated real_ring {inv(&q:real)})) /\
                  x IN ring_principal_congruence_subgroup
                        (subring_generated real_ring {inv(&q:real)})
                        (ideal_generated
                          (subring_generated real_ring {inv(&q:real)})
                          {&M:real})
                  ==> group_mul H (f z) (f x) = group_mul H (f x) (f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `M:num`; `s0:num`; `c0:int`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_LOWER_CENTRAL_ADMISSIBLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (&1) (&0) (&1) (&1) IN
    group_carrier(special_linear_group
     (subring_generated real_ring {inv(&q:real)}))`
  ASSUME_TAC THENL [SL2_INTEGER_INV_MEMBER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^2^2.
        x IN ring_principal_congruence_subgroup
              (subring_generated real_ring {inv(&q:real)})
              (ideal_generated (subring_generated real_ring {inv(&q:real)})
                               {&M:real})
        ==> x IN group_carrier(special_linear_group
                   (subring_generated real_ring {inv(&q:real)}))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SL2_INTEGER_INV_CONGRUENCE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated real_ring {inv(&q:real)}`;
    `ideal_generated (subring_generated real_ring {inv(&q:real)})
                     {&M:real}`]
   (INST_TYPE [`:real`,`:A`; `:2`,`:N`]
     RING_PRINCIPAL_CONGRUENCE_SUBGROUP)) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; NORMAL_SUBGROUP_CONJUGATION;
              SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `G0 = special_linear_group
          (subring_generated real_ring {inv(&q:real)}):(real^2^2)group` THEN
  ABBREV_TAC
   `gm = ring_principal_congruence_subgroup
          (subring_generated real_ring {inv(&q:real)})
          (ideal_generated (subring_generated real_ring {inv(&q:real)})
                           {&M:real}):real^2^2->bool` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!x. x IN gm ==> (f:real^2^2->B) x IN group_carrier H`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x:real^2^2.
        y IN group_carrier G0 /\ x IN gm
        ==> group_mul G0 (group_inv G0 y) (group_mul G0 x y) IN gm`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_inv G0 (y:real^2^2)` o check
     (fun th -> is_forall(concl th) &&
                is_imp(snd(dest_forall(concl th))) &&
                is_forall(rand(snd(dest_forall(concl th)))))) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  ABBREV_TAC
   `cz = {z:real^2^2 | z IN group_carrier G0 /\
                       !x. x IN gm
                           ==> group_mul H ((f:real^2^2->B) z) (f x) =
                               group_mul H (f x) (f z)}` THEN
  SUBGOAL_THEN
   `!z:real^2^2.
        z IN cz <=>
        z IN group_carrier G0 /\
        !x. x IN gm
            ==> group_mul H ((f:real^2^2->B) z) (f x) =
                group_mul H (f x) (f z)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cz" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `cz = group_carrier(G0:(real^2^2)group)` MP_TAC THENL
   [MP_TAC(SPECL [`q:num`; `cz:real^2^2->bool`]
          SPECIAL_LINEAR_GROUP_2_INTEGER_INV_NORMAL_CLOSURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    TRY(CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]) THEN
    REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; subgroup_of; SUBSET;
                FORALL_IN_IMAGE; group_conjugation] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[GROUP_ID] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
      X_GEN_TAC `z:real^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `x:real^2^2` THEN
      DISCH_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_INV THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`z:real^2^2`; `w:real^2^2`] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `x:real^2^2` THEN
      DISCH_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_MUL THEN ASM_SIMP_TAC[];
      X_GEN_TAC `y:real^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `z:real^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN X_GEN_TAC `x:real^2^2` THEN
      DISCH_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_CONJUGATE THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `group_mul G0 (group_inv G0 y) (group_mul G0 x (y:real^2^2))` o
       check (fun th -> is_forall(concl th) &&
                        free_in `z:real^2^2` (concl th))) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    REWRITE_TAC[EXTENSION] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE THEOREM for every level M prime to q, in the form for homomorphisms:  *)
(* if f kills [1 0; M 1] then the image of the principal congruence subgroup *)
(* of level M is central in the image of SL_2(Z[1/q]). Pass to an admissible *)
(* multiple M' of M with the same prime divisors: f kills [1 0; M' 1], every *)
(* element of level M has the image of an element of level M', and the       *)
(* previous lemma applies at the level M'.                                   *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRAL_HOMOMORPHISM = prove
 (`!q M (H:B group) f.
        prime q /\ ~(M = 0) /\ coprime(M,q) /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> !z x. z IN group_carrier(special_linear_group
                        (subring_generated real_ring {inv(&q:real)})) /\
                  x IN ring_principal_congruence_subgroup
                        (subring_generated real_ring {inv(&q:real)})
                        (ideal_generated
                          (subring_generated real_ring {inv(&q:real)})
                          {&M:real})
                  ==> group_mul H (f z) (f x) = group_mul H (f x) (f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`] MENNICKE_ADMISSIBLE_MULTIPLE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`M':num`; `k:num`; `s0:num`; `c0:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:real^2^2->B)(ring_mat2 (&1) (&0) (&M') (&1)) = group_id H`
  ASSUME_TAC THENL
   [SL2_INTEGER_INV_TOOL_THEN
     [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
     SL2_INTEGER_INV_KERNEL_ELEMENTARY (fun ker ->
      MATCH_MP_TAC(CONJUNCT1 ker) THEN
      MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_MONO THEN
      EXISTS_TAC `M':num` THEN
      ASM_REWRITE_TAC[] THEN INTEGER_INV_SUBRING_TAC);
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `M:num`; `M':num`; `k:num`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_LEVEL_DESCENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`q:num`; `M':num`; `s0:num`; `c0:int`; `H:B group`; `f:real^2^2->B`]
   SL2_INTEGER_INV_CENTRAL_ADMISSIBLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In the notions of the library: the image of the principal congruence      *)
(* subgroup of level M lies in the centralizer of the image of SL_2(Z[1/q]). *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRALIZER = prove
 (`!q M (H:B group) f.
        prime q /\ ~(M = 0) /\ coprime(M,q) /\
        group_homomorphism
         (special_linear_group (subring_generated real_ring {inv(&q:real)}),
          H) (f:real^2^2->B) /\
        f(ring_mat2 (&1) (&0) (&M) (&1)) = group_id H
        ==> IMAGE f (ring_principal_congruence_subgroup
                      (subring_generated real_ring {inv(&q:real)})
                      (ideal_generated
                        (subring_generated real_ring {inv(&q:real)})
                        {&M:real})) SUBSET
            group_centralizer H
             (IMAGE f (group_carrier(special_linear_group
                        (subring_generated real_ring {inv(&q:real)}))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `M:num`; `H:B group`; `f:real^2^2->B`]
        SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_centralizer; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC SL2_INTEGER_INV_CONGRUENCE_SUBSET THEN
      EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The same for normal subgroups: if a normal subgroup s of SL_2(Z[1/q])     *)
(* contains [1 0; M 1] then every commutator of an element of the group with *)
(* an element of the principal congruence subgroup of level M lies in s      *)
(* (apply the theorem for homomorphisms to the map onto the quotient by s).  *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRAL = prove
 (`!q M s g x.
        prime q /\ ~(M = 0) /\ coprime(M,q) /\
        s normal_subgroup_of
        (special_linear_group (subring_generated real_ring {inv(&q:real)})) /\
        (ring_mat2 (&1) (&0) (&M) (&1):real^2^2) IN s /\
        g IN group_carrier(special_linear_group
              (subring_generated real_ring {inv(&q:real)})) /\
        x IN (ring_principal_congruence_subgroup
               (subring_generated real_ring {inv(&q:real)})
               (ideal_generated (subring_generated real_ring {inv(&q:real)})
                                {&M:real}):real^2^2->bool)
        ==> group_mul
             (special_linear_group
               (subring_generated real_ring {inv(&q:real)}))
             (group_mul
               (special_linear_group
                 (subring_generated real_ring {inv(&q:real)})) g x)
             (group_mul
               (special_linear_group
                 (subring_generated real_ring {inv(&q:real)}))
               (group_inv
                 (special_linear_group
                   (subring_generated real_ring {inv(&q:real)})) g)
               (group_inv
                 (special_linear_group
                   (subring_generated real_ring {inv(&q:real)})) x))
            IN s`,
  MAP_EVERY X_GEN_TAC
   [`q:num`; `M:num`; `s:real^2^2->bool`; `y:real^2^2`; `x:real^2^2`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `G0 = special_linear_group
          (subring_generated real_ring {inv(&q:real)}):(real^2^2)group` THEN
  SUBGOAL_THEN `(x:real^2^2) IN group_carrier G0` ASSUME_TAC THENL
   [EXPAND_TAC "G0" THEN MATCH_MP_TAC SL2_INTEGER_INV_CONGRUENCE_SUBSET THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G0:(real^2^2)group`; `s:real^2^2->bool`]
        GROUP_HOMOMORPHISM_RIGHT_COSET) THEN
  MP_TAC(ISPECL [`G0:(real^2^2)group`; `s:real^2^2->bool`]
        GROUP_KERNEL_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ker = REWRITE_RULE[group_kernel; IN_ELIM_THM]
               (GEN_REWRITE_RULE I [EXTENSION] th) in
    DISCH_TAC THEN
    UNDISCH_TAC `ring_mat2 (&1) (&0) (&M) (&1) IN (s:real^2^2->bool)` THEN
    REWRITE_TAC[GSYM ker] THEN STRIP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  ASM_SIMP_TAC[GROUP_COMMUTATOR_EQ_ID_ALT] THEN
  MP_TAC(ISPECL
   [`q:num`; `M:num`; `quotient_group G0 (s:real^2^2->bool)`;
    `right_coset G0 (s:real^2^2->bool)`]
   SPECIAL_LINEAR_GROUP_2_INTEGER_INV_CENTRAL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := sl2_centrality_saved_interface;;
type_invention_error := sl2_centrality_saved_tie;;
