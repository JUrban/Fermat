(* ========================================================================= *)
(* The level N q over a level N of the H^1 carriers: the preimage of a       *)
(* subgroup of units, the images of the two degeneracy conjugations, and the *)
(* indices of the lower and of the upper group at a prime q not dividing N.  *)
(*                                                                           *)
(*  cohcarrier_pre_h N q H                                                   *)
(*      the units u of Z/(N q) with u mod N in H: a subgroup for N nonzero   *)
(*      (COHCARRIER_PRE_H_SUBGROUP), the preimage of H under the reduction   *)
(*      of units (COHCARRIER_UNIT_GROUP_REDUCTION), in the level relation    *)
(*      with H for the degrees 1 and q (COHCARRIER_LEVEL_LE_PRE_H)           *)
(*  COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL                                      *)
(*      Gamma_H(N) n Gamma_0(N q) is the group of level N q of the preimage  *)
(*  COHCARRIER_IOTA_DEG_RANGE_PRE_H_1, COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q     *)
(*      the images of that group under conj_lower 1 and conj_lower q are the *)
(*      lower group Gamma_H(N) n Gamma_0(q N) and, for q nonzero, the upper  *)
(*      group Gamma_H(N) n Gamma^0(q)                                        *)
(*  COHCARRIER_GAMMA_H_LEFT_COSET_EQ, COHCARRIER_INV_MUL_MAT2                *)
(*      x and y in Gamma_H(N) have one left coset of h when x^-1 y is in h;  *)
(*      the entries of x^-1 y                                                *)
(*  COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME,                                    *)
(*  COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME                                     *)
(*      for a prime q not dividing N the lower and the upper group have      *)
(*      index q + 1 in Gamma_H(N)                                            *)
(*  COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_COMAP                              *)
(*      the four indices q + 1, q + 1, 1 and 1 of the two images, in         *)
(*      Gamma_H(N) and in the upper and the lower group                      *)
(*                                                                           *)
(* The definition and the theorems are those of FLT/cohindex.ml, with        *)
(* the same names, statements and proofs, where they stand beside the orbits *)
(* of torsion points; here they need the file of the lower and upper groups  *)
(* only.                                                                     *)
(* ========================================================================= *)

let cohcarrier_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohlower.ml";;
type_invention_error := cohcarrier_base_saved_tie;;

let cohcarrier_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The preimage level. cohcarrier_pre_h N q H: the units u of Z/Nq with      *)
(* u mod N in H, a subgroup for N nonzero (COHCARRIER_PRE_H_SUBGROUP), as    *)
(* the preimage of H under the reduction (COHCARRIER_UNIT_GROUP_REDUCTION).  *)
(* The level relations for d = 1 and d = q hold (COHCARRIER_LEVEL_LE_PRE_H). *)
(* COHCARRIER_UNIT_OF_LOWER_ENTRY: for a d - b c = 1 with n dividing c, d is *)
(* a unit mod n.                                                             *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_pre_h = new_definition
 `cohcarrier_pre_h N q (H:int->bool) =
        {u | u IN group_carrier(unit_group(integer_mod_ring (N * q))) /\
             u rem &N IN H}`;;

let COHCARRIER_UNIT_GROUP_REDUCTION = prove
 (`!L q. ~(q = 0) /\ q divides L
         ==> group_homomorphism
              (unit_group(integer_mod_ring L),unit_group(integer_mod_ring q))
              (\u. u rem &q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM;
              INTEGER_MOD_RING_UNIT] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM; INT_REM_POS;
               INT_OF_NUM_EQ; INT_COPRIME_LREM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:int` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`u:int`; `&q:int`] INT_DIVISION) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_ABS_NUM];
      UNDISCH_TAC `coprime(u:int,&L)` THEN
      UNDISCH_TAC `(q:num) divides L` THEN
      REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE];
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(q:num) divides L` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL; INT_MUL_REM]]);;

let COHCARRIER_PRE_H_SUBGROUP = prove
 (`!N q (H:int->bool).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N)
        ==> cohcarrier_pre_h N q H subgroup_of
            unit_group(integer_mod_ring (N * q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_pre_h] THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring (N * q))`;
                 `unit_group(integer_mod_ring N)`; `\u:int. u rem &N`;
                 `H:int->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_UNIT_GROUP_REDUCTION THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE);;

let COHCARRIER_LEVEL_LE_PRE_H = prove
 (`!N q (H:int->bool).
        ~(N = 0)
        ==> cohcarrier_level_le N (N * q) H (cohcarrier_pre_h N q H) 1 /\
            cohcarrier_level_le N (N * q) H (cohcarrier_pre_h N q H) q`,
  SIMP_TAC[cohcarrier_level_le; cohcarrier_pre_h; IN_ELIM_THM; DIV_MULT] THEN
  REPEAT STRIP_TAC THEN CONV_TAC NUMBER_RULE);;

let COHCARRIER_UNIT_OF_LOWER_ENTRY = prove
 (`!n a b c d.
        a * d - b * c = &1 /\ &n divides c
        ==> d rem &n IN group_carrier(unit_group(integer_mod_ring n))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` COHCARRIER_GAMMA0_UNITS) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mat2 a b c (d:int)` o CONJUNCT1) THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                  INTEGER_MOD_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The images of the degeneracy conjugations. Gamma_H(N) n Gamma_0(Nq) is    *)
(* the level-Nq group of the preimage (COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL); *)
(* as conj_lower 1 is the identity (COHCARRIER_CONJ_LOWER_1), its image      *)
(* under conj_lower 1 is the lower group Gamma_H(N) n Gamma_0(qN)            *)
(* (COHCARRIER_IOTA_DEG_RANGE_PRE_H_1). For q nonzero, its image under       *)
(* conj_lower q is the upper group Gamma_H(N) n Gamma^0(q)                   *)
(* (COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q): conj_upper q is the inverse on it.   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CONJ_LOWER_1 = prove
 (`cohcarrier_conj_lower 1 = I`,
  REWRITE_TAC[FUN_EQ_THM; I_THM; FORALL_RING_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2; INT_MUL_RID; INT_DIV_1]);;

let COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL = prove
 (`!N q (H:int->bool).
        cohcarrier_gamma_h N H INTER congruence_subgroup_0 (N * q) =
        cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_INTER; IN_COHCARRIER_GAMMA_H_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; cohcarrier_pre_h;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
  ASM_CASES_TAC `a * d - b * c:int = &1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(&N * &q:int) divides c` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&N:int) divides c` ASSUME_TAC THENL
   [UNDISCH_TAC `(&N * &q:int) divides c` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N * q:num`; `a:int`; `b:int`; `c:int`; `d:int`]
    COHCARRIER_UNIT_OF_LOWER_ENTRY) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[]);;

let COHCARRIER_IOTA_DEG_RANGE_PRE_H_1 = prove
 (`!N q (H:int->bool).
        IMAGE (cohcarrier_conj_lower 1)
              (cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)) =
        cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; IMAGE_I;
              GSYM COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q = prove
 (`!N q (H:int->bool).
        ~(q = 0)
        ==> IMAGE (cohcarrier_conj_lower q)
              (cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)) =
            cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_RING_MAT2;
                COHCARRIER_CONJ_LOWER_MAT2; IN_INTER;
                IN_COHCARRIER_GAMMA_H_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
                cohcarrier_pre_h; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides] o
      check (fun th -> concl th = `(&N * &q:int) divides c`)) THEN
    SUBGOAL_THEN `((&N * &q) * t) div &q = &N * t:int` SUBST1_TAC THENL
     [SUBGOAL_THEN `(&N * &q) * t = &q * (&N * t):int` SUBST1_TAC THENL
       [INT_ARITH_TAC; ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a * d - b * (&N * &q) * t:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_INTER;
                IN_COHCARRIER_GAMMA_H_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
                IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    EXISTS_TAC `cohcarrier_conj_upper q (ring_mat2 a b c d)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_UPPER THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides] o
      check (fun th -> concl th = `(&q:int) divides b`)) THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
                 INT_DIV_MUL; INT_OF_NUM_EQ; cohcarrier_pre_h;
                 IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `a * d - s * c * &q:int = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `a * d - (&q * s) * c:int = &1` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N * q:num`; `a:int`; `s:int`; `c * &q:int`; `d:int`]
      COHCARRIER_UNIT_OF_LOWER_ENTRY) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(&N:int) divides c` THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The indices. CARD_LEFT_COSETS_OF_REPRESENTATIVES: n + 1 elements of G     *)
(* with distinct left cosets of h meeting every coset give n + 1 cosets. For *)
(* x = [a, b; c, d] and y = [a', b'; c', d'] in Gamma_H(N), x^-1 y is        *)
(* [d a' - b c', d b' - b d'; a c' - c a', a d' - c b']                      *)
(* (COHCARRIER_INV_MUL_MAT2), so for q prime not dividing N, x and y have    *)
(* the same left coset of the lower group when q divides a c' - c a', and of *)
(* the upper group when q divides d b' - b d'. With N A + q B = 1, the       *)
(* representatives [1, 0; j N, 1] (j < q) and [q B, -A; N, 1] give           *)
(* [Gamma_H(N) : lower group] = q + 1                                        *)
(* (COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME), and [1, j; 0, 1] (j < q) and      *)
(* [1, -1; N A, q B] give [Gamma_H(N) : upper group] = q + 1                 *)
(* (COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME), with left cosets. A subgroup is   *)
(* one coset of itself (CARD_LEFT_COSETS_SELF), and                          *)
(* COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_COMAP gives the four indices q + 1, *)
(* q + 1, 1 and 1 of the images of the degeneracy conjugations.              *)
(* ------------------------------------------------------------------------- *)

let CARD_LEFT_COSETS_OF_REPRESENTATIVES = prove
 (`!G h (rho:num->A) n.
        h subgroup_of G /\
        (!j. j <= n ==> rho j IN group_carrier G) /\
        (!j k. j <= n /\ k <= n /\
               left_coset G (rho j) h = left_coset G (rho k) h
               ==> j = k) /\
        (!y. y IN group_carrier G
             ==> ?j. j <= n /\ left_coset G y h = left_coset G (rho j) h)
        ==> CARD {left_coset G x h |x| x IN group_carrier G} = n + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{left_coset G x h |x| x IN group_carrier G} =
    IMAGE (\j. left_coset G ((rho:num->A) j) h) {j | j <= n}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `X:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(rho:num->A) j` THEN ASM_SIMP_TAC[]];
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM; CARD_NUMSEG_LE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let COHCARRIER_GAMMA_H_LEFT_COSET_EQ = prove
 (`!N (H:int->bool) h x y.
        H subgroup_of unit_group(integer_mod_ring N) /\
        h subgroup_of subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N H) /\
        x IN cohcarrier_gamma_h N H /\ y IN cohcarrier_gamma_h N H
        ==> (left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h N H)) x h =
             left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h N H)) y h <=>
             group_mul (special_linear_group integer_ring)
              (group_inv (special_linear_group integer_ring) x) y IN h)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o lhand o snd) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED]);;

let COHCARRIER_INV_MUL_MAT2 = prove
 (`!a b c d a' b' c' d'.
        a * d - b * c = &1
        ==> group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring)
               (ring_mat2 a b c d)) (ring_mat2 a' b' c' d') =
            ring_mat2 (d * a' + --b * c') (d * b' + --b * d')
                      (--c * a' + a * c') (--c * b' + a * d')`,
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let COHCARRIER_GAMMA_H_ONE_REM_IN = prove
 (`!N (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring N) ==> &1 rem &N IN H`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[subgroup_of]) THEN
  REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING]);;

let COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME = prove
 (`!N (H:int->bool) q.
        prime q /\ ~(q divides N) /\
        H subgroup_of unit_group(integer_mod_ring N)
        ==> CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (cohcarrier_gamma_h N H INTER
                     congruence_subgroup_0 (q * N)) |x|
                  x IN cohcarrier_gamma_h N H} = q + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(q:num,N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&q,&N:int) /\ int_prime(&q) /\ ~((&q:int) divides &N)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime; GSYM num_divides; INT_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `?A B. &N * A + &q * B = &1:int` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&q,&N:int)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b c d a' b' c' d'.
      ring_mat2 a b c d IN cohcarrier_gamma_h N H /\
      ring_mat2 a' b' c' d' IN cohcarrier_gamma_h N H
      ==> (left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H)) (ring_mat2 a b c d)
            (cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)) =
           left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H)) (ring_mat2 a' b' c' d')
            (cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)) <=>
           (&q:int) divides (--c * a' + a * c'))`
  (LABEL_TAC "crit") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COHCARRIER_GAMMA_H_LEFT_COSET_EQ o
      lhand o snd) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h N (H:int->bool)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `H:int->bool`; `q:num`;
                  `group_mul (special_linear_group integer_ring)
                    (group_inv (special_linear_group integer_ring)
                      (ring_mat2 a b c d)) (ring_mat2 a' b' c' d')`]
      COHCARRIER_GAMMA_H_LOWER_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma_h N (H:int->bool)` THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_INV_MUL_MAT2; RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. ring_mat2 (&1) (&0) (t * &N) (&1) IN
         cohcarrier_gamma_h N (H:int->bool)) /\
    ring_mat2 (&q * B) (--A) (&N) (&1) IN cohcarrier_gamma_h N H`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
    REPEAT STRIP_TAC THEN TRY(CONV_TAC INTEGER_RULE) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h N H)) =
    cohcarrier_gamma_h N (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h N (H:int->bool))`;
    `cohcarrier_gamma_h N (H:int->bool) INTER congruence_subgroup_0 (q * N)`;
    `\j. if j < q then ring_mat2 (&1) (&0) (&j * &N) (&1)
         else ring_mat2 (&q * B) (--A) (&N) (&1:int)`;
    `q:num`] CARD_LEFT_COSETS_OF_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
    ASM_CASES_TAC `j < q:num` THEN ASM_CASES_TAC `k < q:num` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        is_comb(lhs(concl th)) &&
        can (find_term ((=) `left_coset:(int^2^2)group->int^2^2->
              (int^2^2->bool)->int^2^2->bool`)) (concl th))) THEN
      USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&k:int == &j) (mod &q)` MP_TAC THENL
       [REWRITE_TAC[int_congruent] THEN
        MAP_EVERY UNDISCH_TAC
         [`coprime(&q,&N:int)`;
          `(&q:int) divides --(&j * &N) * &1 + &1 * &k * &N`] THEN
        CONV_TAC INTEGER_RULE;
        DISCH_TAC] THEN
      SUBGOAL_THEN `&k:int = &j` MP_TAC THENL
       [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&q:int` THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC [`j < q:num`; `k < q:num`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
        REWRITE_TAC[INT_OF_NUM_EQ] THEN ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `left_coset:(int^2^2)group->int^2^2->
              (int^2^2->bool)->int^2^2->bool`)) (concl th))) THEN
      USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
      UNDISCH_TAC `~((&q:int) divides &N)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `left_coset:(int^2^2)group->int^2^2->
              (int^2^2->bool)->int^2^2->bool`)) (concl th))) THEN
      USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
      UNDISCH_TAC `~((&q:int) divides &N)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(&q:int) divides a` THENL
   [EXISTS_TAC `q:num` THEN REWRITE_TAC[LE_REFL; LT_REFL] THEN
    USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
    UNDISCH_TAC `(&q:int) divides a` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&q:int,a * &N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_COPRIME_RMUL; INT_PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?j0. (&q:int) divides --c * &1 + a * j0 * &N`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&q:int,a * &N)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(j0 rem &q)` THEN
  SUBGOAL_THEN `&(num_of_int(j0 rem &q)) = j0 rem &q` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC[INT_REM_POS; INT_OF_NUM_EQ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `num_of_int(j0 rem &q) < q` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`j0:int`; `&q:int`] INT_LT_REM) THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LT_IMP_LE] THEN
  USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_REWRITE_TAC[INT_REM_DIV] THEN
  UNDISCH_TAC `(&q:int) divides --c * &1 + a * j0 * &N` THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME = prove
 (`!N (H:int->bool) q.
        prime q /\ ~(q divides N) /\
        H subgroup_of unit_group(integer_mod_ring N)
        ==> CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (cohcarrier_gamma_h N H INTER
                     cohcarrier_gamma0_upper q) |x|
                  x IN cohcarrier_gamma_h N H} = q + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(q:num,N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `coprime(&q,&N:int) /\ int_prime(&q) /\ ~((&q:int) divides &N) /\
    ~((&q:int) divides &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime; GSYM num_divides; INT_PRIME] THEN
    REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?A B. &N * A + &q * B = &1:int` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&q,&N:int)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b c d a' b' c' d'.
      ring_mat2 a b c d IN cohcarrier_gamma_h N H /\
      ring_mat2 a' b' c' d' IN cohcarrier_gamma_h N H
      ==> (left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H)) (ring_mat2 a b c d)
            (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q) =
           left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H)) (ring_mat2 a' b' c' d')
            (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q) <=>
           (&q:int) divides (d * b' + --b * d'))`
  (LABEL_TAC "crit") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COHCARRIER_GAMMA_H_LEFT_COSET_EQ o
      lhand o snd) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h N (H:int->bool)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h N (H:int->bool)` THEN
    UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma_h N (H:int->bool)` THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_INV_MUL_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
                 IN_COHCARRIER_GAMMA0_UPPER_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. ring_mat2 (&1) t (&0) (&1) IN cohcarrier_gamma_h N (H:int->bool)) /\
    ring_mat2 (&1) (--(&1)) (&N * A) (&q * B) IN cohcarrier_gamma_h N H`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
    SUBGOAL_THEN `(&q * B) rem &N = &1 rem &N` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `&N * A + &q * B = &1:int` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    TRY(CONV_TAC INTEGER_RULE) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h N H)) =
    cohcarrier_gamma_h N (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h N (H:int->bool))`;
    `cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper q`;
    `\j. if j < q then ring_mat2 (&1) (&j) (&0) (&1)
         else ring_mat2 (&1) (--(&1)) (&N * A) (&q * B:int)`;
    `q:num`] CARD_LEFT_COSETS_OF_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
    ASM_CASES_TAC `j < q:num` THEN ASM_CASES_TAC `k < q:num` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `left_coset:(int^2^2)group->int^2^2->
              (int^2^2->bool)->int^2^2->bool`)) (concl th))) THEN
      USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&k:int == &j) (mod &q)` MP_TAC THENL
       [REWRITE_TAC[int_congruent] THEN
        POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
        DISCH_TAC] THEN
      SUBGOAL_THEN `&k:int = &j` MP_TAC THENL
       [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&q:int` THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC [`j < q:num`; `k < q:num`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
        REWRITE_TAC[INT_OF_NUM_EQ] THEN ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `left_coset:(int^2^2)group->int^2^2->
              (int^2^2->bool)->int^2^2->bool`)) (concl th))) THEN
      USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
      UNDISCH_TAC `~((&q:int) divides &1)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `left_coset:(int^2^2)group->int^2^2->
              (int^2^2->bool)->int^2^2->bool`)) (concl th))) THEN
      USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
      UNDISCH_TAC `~((&q:int) divides &1)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(&q:int) divides d` THENL
   [EXISTS_TAC `q:num` THEN REWRITE_TAC[LE_REFL; LT_REFL] THEN
    USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
    UNDISCH_TAC `(&q:int) divides d` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&q:int,d)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?j0. (&q:int) divides d * j0 + --b * &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&q:int,d)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(j0 rem &q)` THEN
  SUBGOAL_THEN `&(num_of_int(j0 rem &q)) = j0 rem &q` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC[INT_REM_POS; INT_OF_NUM_EQ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `num_of_int(j0 rem &q) < q` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`j0:int`; `&q:int`] INT_LT_REM) THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LT_IMP_LE] THEN
  USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_REWRITE_TAC[INT_REM_DIV] THEN
  UNDISCH_TAC `(&q:int) divides d * j0 + --b * &1` THEN
  CONV_TAC INTEGER_RULE);;

let CARD_LEFT_COSETS_SELF = prove
 (`!G h:A->bool. h subgroup_of G ==> CARD {left_coset G x h |x| x IN h} = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{left_coset G x h |x| x IN h} = {h:A->bool}` SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `X:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`]
        LEFT_COSET_EQ_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:A` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[subgroup_of] th]) THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `group_id G:A`]
        LEFT_COSET_EQ_SUBGROUP) THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[subgroup_of] th])];
    REWRITE_TAC[CARD_SING]]);;

let COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_COMAP = prove
 (`!N q (H:int->bool).
        prime q /\ ~(q divides N) /\
        H subgroup_of unit_group(integer_mod_ring N)
        ==> CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (IMAGE (cohcarrier_conj_lower 1)
                       (cohcarrier_gamma_h (N * q)
                          (cohcarrier_pre_h N q H))) |x|
                  x IN cohcarrier_gamma_h N H} = q + 1 /\
            CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (IMAGE (cohcarrier_conj_lower q)
                       (cohcarrier_gamma_h (N * q)
                          (cohcarrier_pre_h N q H))) |x|
                  x IN cohcarrier_gamma_h N H} = q + 1 /\
            CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (IMAGE (cohcarrier_conj_lower q)
                       (cohcarrier_gamma_h (N * q)
                          (cohcarrier_pre_h N q H))) |x|
                  x IN cohcarrier_gamma_h N H INTER
                       cohcarrier_gamma0_upper q} = 1 /\
            CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (IMAGE (cohcarrier_conj_lower 1)
                       (cohcarrier_gamma_h (N * q)
                          (cohcarrier_pre_h N q H))) |x|
                  x IN cohcarrier_gamma_h N H INTER
                       congruence_subgroup_0 (q * N)} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_1;
               COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q; PRIME_IMP_NZ;
               COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME;
               COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME] THEN
  CONJ_TAC THEN MATCH_MP_TAC CARD_LEFT_COSETS_SELF THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF]);;

the_interface := cohcarrier_base_saved_interface;;
type_invention_error := cohcarrier_base_saved_tie;;
