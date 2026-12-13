(* ========================================================================= *)
(* The modular group SL_2(Z).                                                *)
(*                                                                           *)
(* The modular group SL_2(Z): the generators S and T                         *)
(* (SL2_INTEGER_GENERATED_BY_S_T), reduction mod n onto SL_2(Z/nZ), the      *)
(* congruence subgroups as preimages, SL_N(Z/mnZ) = SL_N(Z/mZ) x SL_N(Z/nZ)  *)
(* for coprime m, n, the order of SL_2(Z/nZ), and the indices of Gamma(n),   *)
(* Gamma_1(n) and Gamma_0(n) in SL_2(Z) and PSL_2(Z)                         *)
(* (INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP, INDEX_CONGRUENCE_SUBGROUP_1,        *)
(* INDEX_CONGRUENCE_SUBGROUP_0).                                             *)
(* ========================================================================= *)

needs "Library/matrix_groups.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/integer.ml";;
needs "Library/primitive.ml";;

(* ------------------------------------------------------------------------- *)
(* The modular group SL_2(Z): generators, reduction mod n, and indices.      *)
(*                                                                           *)
(* The standard generators S = [0,-1;1,0] and T = [1,1;0,1] generate         *)
(* SL_2(Z), by the Euclidean algorithm on the lower left entry. Reduction    *)
(* mod n maps SL_2(Z) onto SL_2(Z/nZ), so the quotient of SL_2(Z) by the     *)
(* principal congruence subgroup Gamma(n) is isomorphic to SL_2(Z/nZ), and   *)
(* Gamma_0(n), Gamma_1(n) are the preimages of the upper triangular and      *)
(* unipotent subgroups. By the Chinese remainder theorem SL_N(Z/mnZ) is      *)
(* isomorphic to SL_N(Z/mZ) x SL_N(Z/nZ) for coprime m and n, and counting   *)
(* the completions of unimodular rows gives the order of SL_2(Z/nZ) as       *)
(* n^3 * prod (1 - 1/p^2) over the primes p dividing n. So for n > 0 the     *)
(* indices of Gamma(n), Gamma_1(n) and Gamma_0(n) in SL_2(Z) are             *)
(* n^3 * prod (1 - 1/p^2), n^2 * prod (1 - 1/p^2) and n * prod (1 + 1/p).    *)
(* In PSL_2(Z) = SL_2(Z)/{I,-I} the image of Gamma_0(n), which contains -I,  *)
(* has the same index, while for n > 2 the images of Gamma(n) and Gamma_1(n) *)
(* have half the index.                                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The standard generators S and T of SL_2(Z), and generation of SL_2(Z) by  *)
(* them, by the Euclidean algorithm on the lower left entry.                 *)
(* ------------------------------------------------------------------------- *)

let sl2_s = new_definition
 `sl2_s = ring_mat2 (&0) (-- &1) (&1) (&0):int^2^2`;;

let sl2_t = new_definition
 `sl2_t = ring_mat2 (&1) (&1) (&0) (&1):int^2^2`;;

let SL2_S_T = prove
 (`sl2_s IN group_carrier(special_linear_group integer_ring) /\
   sl2_t IN group_carrier(special_linear_group integer_ring)`,
  REWRITE_TAC[sl2_s; sl2_t; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV);;

let SL2_INTEGER_GENERATED_BY_S_T = prove
 (`group_carrier(subgroup_generated (special_linear_group integer_ring)
                                    {sl2_s,sl2_t}) =
   group_carrier(special_linear_group integer_ring)`,
  ABBREV_TAC
   `h = group_carrier(subgroup_generated (special_linear_group integer_ring)
                                        {sl2_s,sl2_t})` THEN
  SUBGOAL_THEN `(h:int^2^2->bool) subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `sl2_s IN (h:int^2^2->bool) /\ sl2_t IN h` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SL2_S_T; INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_mat2 (&1) (&n) (&0) (&1) IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT1 SPECIAL_LINEAR_GROUP_INTEGER_MAT2)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) (&(SUC n)) (&0) (&1):int^2^2 =
      group_mul (special_linear_group integer_ring) sl2_t
                (ring_mat2 (&1) (&n) (&0) (&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ;
                  GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. ring_mat2 (&1) b (&0) (&1) IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_INT_CASES] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) (-- &n) (&0) (&1):int^2^2 =
      group_inv (special_linear_group integer_ring)
                (ring_mat2 (&1) (&n) (&0) (&1))`
    SUBST1_TAC THENL
     [SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
               INT_ARITH `!x:int. &1 * &1 - x * &0 = &1`] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) sl2_s =
    ring_mat2 (&0) (&1) (-- &1) (&0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[sl2_s] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
             INT_ARITH `(&0:int) * &0 - -- &1 * &1 = &1`] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n a b c d:int. a * d - b * c = &1 /\ abs c < &n
                    ==> ring_mat2 a b c d IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[INT_ARITH `!c:int. ~(abs c < &0)`]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `c:int = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `(a:int) * d = &1` MP_TAC THENL
       [UNDISCH_TAC `(a:int) * d - b * &0 = &1` THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[INT_MUL_EQ_1] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mat2 (-- &1) (b:int) (&0) (-- &1) =
        group_mul (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring) sl2_s sl2_s)
         (ring_mat2 (&1) (--b) (&0) (&1))`
      SUBST1_TAC THENL
       [REWRITE_TAC[sl2_s; SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[]];
      MP_TAC(SPECL [`a:int`; `c:int`] INT_DIVISION) THEN ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `q = (a:int) div c` THEN ABBREV_TAC `s = (a:int) rem c` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mat2 (--c) (--d) s (b - q * d) IN (h:int^2^2->bool)`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
         [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
          FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
           [th]) o check (fun th -> lhs(concl th) = `a:int`)) THEN
          CONV_TAC INT_RING;
          MAP_EVERY UNDISCH_TAC
           [`abs(c:int) < &(SUC n)`; `&0 <= (s:int)`; `(s:int) < abs c`] THEN
          REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mat2 a b c (d:int) =
        group_mul (special_linear_group integer_ring)
         (ring_mat2 (&1) q (&0) (&1))
         (group_mul (special_linear_group integer_ring)
           (group_inv (special_linear_group integer_ring) sl2_s)
           (ring_mat2 (--c) (--d) s (b - q * d)))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
        CONV_TAC INT_RING;
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC(num_of_int(abs c))` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

let SUBGROUP_GENERATED_SL2_S_T = prove
 (`subgroup_generated (special_linear_group integer_ring) {sl2_s,sl2_t} =
   special_linear_group integer_ring`,
  REWRITE_TAC[GROUPS_EQ; SL2_INTEGER_GENERATED_BY_S_T] THEN
  REWRITE_TAC[SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Reduction mod n maps SL_2(Z) onto SL_2(Z/nZ), so SL_2(Z)/Gamma(n) is      *)
(* isomorphic to SL_2(Z/nZ).                                                 *)
(* ------------------------------------------------------------------------- *)

let INT_COPRIME_ADD_MUL_EXISTS = prove
 (`!c d n:int.
        ~(c = &0) /\ coprime(c,gcd(d,n)) ==> ?t. coprime(c,d + t * n)`,
  MATCH_MP_TAC INT_PRIME_FACTOR_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&0:int` THEN INTEGER_TAC;
    REPEAT STRIP_TAC THEN EXISTS_TAC `&0:int` THEN INTEGER_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `m:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:int`; `n:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(p * m:int,gcd(d,n))` THEN INTEGER_TAC;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  ASM_CASES_TAC `(p:int) divides d + t * n` THENL
   [EXISTS_TAC `t + m:int`;
    EXISTS_TAC `t:int` THEN
    ASM_SIMP_TAC[INT_COPRIME_LMUL; INT_PRIME_COPRIME_EQ]] THEN
  REWRITE_TAC[INT_COPRIME_LMUL] THEN CONJ_TAC THENL
   [ALL_TAC; UNDISCH_TAC `coprime(m:int,d + t * n)` THEN INTEGER_TAC] THEN
  SUBGOAL_THEN `coprime(p:int,m) /\ coprime(p,n)` MP_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ] THEN CONJ_TAC THEN DISCH_TAC THENL
     [ASM_MESON_TAC[INT_COPRIME_PRIME];
      ASM_MESON_TAC[INT_COPRIME_PRIME;
        INTEGER_RULE `!p d t n:int. p divides d + t * n /\ p divides n
                                    ==> p divides gcd(d,n)`;
        INTEGER_RULE `!p m:int. p divides p * m`]];
    UNDISCH_TAC `(p:int) divides d + t * n` THEN INTEGER_TAC]);;

let INT_DET2_LIFT = prove
 (`!n a b c d:int.
        (a * d - b * c == &1) (mod n)
        ==> ?a' b' c' d'. (a' == a) (mod n) /\ (b' == b) (mod n) /\
                          (c' == c) (mod n) /\ (d' == d) (mod n) /\
                          a' * d' - b' * c' = &1`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_CONG_MOD_0]) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c':int. ~(c' = &0) /\ (c' == c) (mod n)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `c:int = &0` THENL
     [EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC;
      EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[INT_CONG_REFL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c':int`; `d:int`; `n:int`] INT_COPRIME_ADD_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a * d - b * c:int == &1) (mod n)`; `(c':int == c) (mod n)`] THEN
    INTEGER_TAC;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  SUBGOAL_THEN
   `?a' b':int. (a' == a) (mod n) /\ (b' == b) (mod n) /\
               a' * (d + t * n) - b' * c' = &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a * d - b * c:int == &1) (mod n)`; `(c':int == c) (mod n)`;
      `coprime(c':int,d + t * n)`] THEN
    INTEGER_TAC;
    MAP_EVERY EXISTS_TAC [`a':int`; `b':int`; `c':int`; `d + t * n:int`] THEN
    ASM_REWRITE_TAC[] THEN INTEGER_TAC]);;

let IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN
        group_carrier(special_linear_group(integer_mod_ring n)) <=>
        a IN ring_carrier(integer_mod_ring n) /\
        b IN ring_carrier(integer_mod_ring n) /\
        c IN ring_carrier(integer_mod_ring n) /\
        d IN ring_carrier(integer_mod_ring n) /\
        (a * d - b * c == &1) (mod &n)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ]);;

let GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD = prove
 (`!n. group_epimorphism (special_linear_group integer_ring:(int^2^2)group,
                          special_linear_group (integer_mod_ring n))
                         (ring_matrix_map (ring_of_int (integer_mod_ring n)))`,
  GEN_TAC THEN REWRITE_TAC[GROUP_EPIMORPHISM_ALT] THEN
  SIMP_TAC[GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP;
           RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  REWRITE_TAC[SUBSET; group_image; IN_IMAGE; FORALL_RING_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DET2_LIFT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
  STRIP_TAC THEN EXISTS_TAC `ring_mat2 a' b' c' d':int^2^2` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MATRIX_MAP_MAT2;
                  INTEGER_MOD_RING_OF_INT; RING_MAT2_EQ]);;

let ISOMORPHIC_GROUP_QUOTIENT_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. quotient_group (special_linear_group integer_ring)
                      (principal_congruence_subgroup n) isomorphic_group
       (special_linear_group (integer_mod_ring n):(int^2^2)group)`,
  GEN_TAC THEN REWRITE_TAC[principal_congruence_subgroup] THEN
  MATCH_MP_TAC FIRST_GROUP_EPIMORPHISM_THEOREM THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD]);;

(* ------------------------------------------------------------------------- *)
(* Indices of the congruence subgroups. Gamma_0(n) and Gamma_1(n) are the    *)
(* preimages of the upper triangular and unipotent subgroups of SL_2(Z/nZ),  *)
(* so their indices are those of these subgroups; for a prime p, the indices *)
(* of Gamma(p), Gamma_1(p) and Gamma_0(p) are p * (p^2 - 1), p^2 - 1, p + 1. *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_PREIMAGE = prove
 (`!n. congruence_subgroup_0 n =
       {x | x IN group_carrier(special_linear_group integer_ring) /\
            ring_matrix_map (ring_of_int (integer_mod_ring n)) x IN
            {m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
                 ring_matrix_upper (integer_mod_ring n) m}}`,
  GEN_TAC THEN REWRITE_TAC[EXTENSION; FORALL_RING_MAT2; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MATRIX_MAP_MAT2;
              RING_MATRIX_UPPER_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2;
              INTEGER_MOD_RING_CARRIER_REM; INTEGER_MOD_RING_OF_INT;
              INTEGER_MOD_RING_CLAUSES; INT_REM_EQ_0] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  MESON_TAC[]);;

let CONGRUENCE_SUBGROUP_1_PREIMAGE = prove
 (`!n. congruence_subgroup_1 n =
       {x | x IN group_carrier(special_linear_group integer_ring) /\
            ring_matrix_map (ring_of_int (integer_mod_ring n)) x IN
            {m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
                 ring_matrix_upper (integer_mod_ring n) m /\
                 !i. 1 <= i /\ i <= dimindex(:2)
                     ==> m$i$i = ring_1(integer_mod_ring n)}}`,
  GEN_TAC THEN REWRITE_TAC[EXTENSION; FORALL_RING_MAT2; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MATRIX_MAP_MAT2;
              RING_MATRIX_UPPER_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2;
              INTEGER_MOD_RING_CARRIER_REM; INTEGER_MOD_RING_OF_INT;
              INTEGER_MOD_RING_CLAUSES; INT_REM_EQ_0; DIMINDEX_2; FORALL_1_2;
              RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  MESON_TAC[]);;

let INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. group_cosets (special_linear_group integer_ring)
        (principal_congruence_subgroup n) =_c
       group_carrier(special_linear_group(integer_mod_ring n):(int^2^2)group)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `principal_congruence_subgroup n`]
                QUOTIENT_GROUP_CARRIER) THEN
  REWRITE_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
  REWRITE_TAC[ISOMORPHIC_GROUP_QUOTIENT_PRINCIPAL_CONGRUENCE_SUBGROUP]);;

let INDEX_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. group_cosets (special_linear_group integer_ring)
        (congruence_subgroup_0 n) =_c
       group_cosets (special_linear_group(integer_mod_ring n):
                           (int^2^2)group)
        {m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
               ring_matrix_upper (integer_mod_ring n) m}`,
  GEN_TAC THEN REWRITE_TAC[CONGRUENCE_SUBGROUP_0_PREIMAGE] THEN
  MATCH_MP_TAC CARD_EQ_GROUP_COSETS_PREIMAGE THEN
  REWRITE_TAC[ETA_AX; GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
              SPECIAL_UPPER_TRIANGULAR_SUBGROUP]);;

let INDEX_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. group_cosets (special_linear_group integer_ring)
        (congruence_subgroup_1 n) =_c
       group_cosets (special_linear_group(integer_mod_ring n):
                           (int^2^2)group)
        {m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
               ring_matrix_upper (integer_mod_ring n) m /\
               !i. 1 <= i /\ i <= dimindex(:2)
                   ==> m$i$i = ring_1(integer_mod_ring n)}`,
  GEN_TAC THEN REWRITE_TAC[CONGRUENCE_SUBGROUP_1_PREIMAGE] THEN
  MATCH_MP_TAC CARD_EQ_GROUP_COSETS_PREIMAGE THEN
  REWRITE_TAC[ETA_AX; GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
              SPECIAL_UNIPOTENT_SUBGROUP]);;

let INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRIME = prove
 (`!p. prime p
       ==> group_cosets (special_linear_group integer_ring)
            (principal_congruence_subgroup p)
           HAS_SIZE p * (p EXP 2 - 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG
   (SPEC `p:num` INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP)] THEN
  MP_TAC(ISPEC `integer_mod_ring p` HAS_SIZE_SPECIAL_LINEAR_GROUP_2) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

let INDEX_CONGRUENCE_SUBGROUP_0_PRIME = prove
 (`!p. prime p
       ==> group_cosets (special_linear_group integer_ring)
            (congruence_subgroup_0 p)
           HAS_SIZE p + 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG
   (SPEC `p:num` INDEX_CONGRUENCE_SUBGROUP_0)] THEN
  MATCH_MP_TAC HAS_SIZE_GROUP_COSETS THEN EXISTS_TAC `(p - 1) * p:num` THEN
  REWRITE_TAC[SPECIAL_UPPER_TRIANGULAR_SUBGROUP] THEN
  SUBGOAL_THEN `(p + 1) * (p - 1) * p = p * (p EXP 2 - 1)` SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    SIMP_TAC[ARITH_RULE `2 <= p ==> 1 <= p`; GSYM INT_OF_NUM_EQ;
             GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUB;
             GSYM INT_OF_NUM_POW; LE_1; EXP_EQ_0;
             ARITH_RULE `2 <= p ==> ~(p = 0)`] THEN
    DISCH_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(ISPEC `integer_mod_ring p` HAS_SIZE_SPECIAL_LINEAR_GROUP_2) THEN
  MP_TAC(ISPEC `integer_mod_ring p` HAS_SIZE_SPECIAL_UPPER_TRIANGULAR_2) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

let INDEX_CONGRUENCE_SUBGROUP_1_PRIME = prove
 (`!p. prime p
       ==> group_cosets (special_linear_group integer_ring)
            (congruence_subgroup_1 p)
           HAS_SIZE p EXP 2 - 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG
   (SPEC `p:num` INDEX_CONGRUENCE_SUBGROUP_1)] THEN
  MATCH_MP_TAC HAS_SIZE_GROUP_COSETS THEN EXISTS_TAC `p:num` THEN
  REWRITE_TAC[SPECIAL_UNIPOTENT_SUBGROUP] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  MP_TAC(ISPEC `integer_mod_ring p` HAS_SIZE_SPECIAL_LINEAR_GROUP_2) THEN
  MP_TAC(ISPEC `integer_mod_ring p` HAS_SIZE_SPECIAL_UNIPOTENT_2) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for SL_N: for coprime m and n, reduction    *)
(* mod m and mod n is an isomorphism from SL_N(Z/mnZ) onto the product of    *)
(* SL_N(Z/mZ) and SL_N(Z/nZ), so the order of SL_N(Z/nZ) is multiplicative.  *)
(* ------------------------------------------------------------------------- *)

let INT_REM_EQ_CONG = prove
 (`!a b n:int. a rem n = a /\ (b == a) (mod n) ==> b rem n = a`,
  MESON_TAC[INT_REM_EQ]);;

let GROUP_ISOMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL = prove
 (`!m n. coprime(m,n)
         ==> group_isomorphism
              (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group,
               prod_group (special_linear_group(integer_mod_ring m))
                          (special_linear_group(integer_mod_ring n)))
              (\x. ring_matrix_map (ring_of_int(integer_mod_ring m)) x,
                   ring_matrix_map (ring_of_int(integer_mod_ring n)) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring(m * n),integer_mod_ring m)
                     (ring_of_int(integer_mod_ring m)) /\
    ring_homomorphism(integer_mod_ring(m * n),integer_mod_ring n)
                     (ring_of_int(integer_mod_ring n))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                INTEGER_MOD_RING_CHAR] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group,
      special_linear_group(integer_mod_ring m))
     (ring_matrix_map(ring_of_int(integer_mod_ring m))) /\
    group_homomorphism
     (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group,
      special_linear_group(integer_mod_ring n))
     (ring_matrix_map(ring_of_int(integer_mod_ring n)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE] th)) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM_PAIRED; PROD_GROUP;
                  ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_CROSS; FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`y:int^N^N`; `z:int^N^N`] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:int^N^N` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `!u v:int. ?t. (t == u) (mod &m) /\ (t == v) (mod &n)`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC INT_CHINESE_REMAINDER_USUAL THEN
      ASM_REWRITE_TAC[GSYM num_coprime];
      REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `crt:int->int->int` THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `(!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
             ==> (y:int^N^N)$i$j rem &m = y$i$j /\
                 (z:int^N^N)$i$j rem &n = z$i$j) /\
      ring_matrix_det (integer_mod_ring m) y = ring_1(integer_mod_ring m) /\
      ring_matrix_det (integer_mod_ring n) z = ring_1(integer_mod_ring n)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(y:int^N^N) IN
         group_carrier(special_linear_group(integer_mod_ring m))`;
        `(z:int^N^N) IN
         group_carrier(special_linear_group(integer_mod_ring n))`] THEN
      REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                  INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `x:int^N^N =
      lambda i j. crt ((y:int^N^N)$i$j) ((z:int^N^N)$i$j) rem &(m * n)` THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> (x:int^N^N)$i$j =
                crt ((y:int^N^N)$i$j) ((z:int^N^N)$i$j) rem &(m * n)`
    ASSUME_TAC THENL [EXPAND_TAC "x" THEN SIMP_TAC[LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (ring_of_int(integer_mod_ring m)) (x:int^N^N) = y /\
      ring_matrix_map (ring_of_int(integer_mod_ring n)) (x:int^N^N) = z`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[CART_EQ] THEN CONJ_TAC THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; INTEGER_MOD_RING_OF_INT;
                   GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
      MATCH_MP_TAC INT_REM_EQ_CONG THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `x:int^N^N` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix (integer_mod_ring(m * n)) (x:int^N^N)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix] THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING_CARRIER_REM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`integer_mod_ring(m * n)`; `integer_mod_ring m`;
                   `ring_of_int(integer_mod_ring m)`; `x:int^N^N`]
                  RING_MATRIX_DET_MAP) THEN
    MP_TAC(ISPECL [`integer_mod_ring(m * n)`; `integer_mod_ring n`;
                   `ring_of_int(integer_mod_ring n)`; `x:int^N^N`]
                  RING_MATRIX_DET_MAP) THEN
    MP_TAC(ISPECL [`integer_mod_ring(m * n)`; `x:int^N^N`]
                  RING_MATRIX_DET) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_matrix_det (integer_mod_ring(m * n)) (x:int^N^N)`,
             `d:int`) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_OF_INT;
                INTEGER_MOD_RING_CARRIER_REM_EQ; INT_REM_EQ] THEN
    X_GEN_TAC `d:int` THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b x y:int. coprime(a,b) /\ (y == x) (mod a) /\ (y == x) (mod b)
                    ==> (x == y) (mod (a * b))`) THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    MAP_EVERY X_GEN_TAC [`x:int^N^N`; `y:int^N^N`] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; PAIR_EQ;
                INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    STRIP_TAC THEN REWRITE_TAC[CART_EQ] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:int^N^N. w$i$j`) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:int^N^N. w$i$j`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
    REWRITE_TAC[INT_REM_EQ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `((x:int^N^N)$i$j == (y:int^N^N)$i$j) (mod (&m * &n))`
    MP_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b x y:int. coprime(a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
                      ==> (x == y) (mod (a * b))`) THEN
      ASM_REWRITE_TAC[GSYM num_coprime];
      REWRITE_TAC[INT_OF_NUM_MUL; GSYM INT_REM_EQ] THEN ASM_SIMP_TAC[]]]);;

let ISOMORPHIC_GROUP_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL = prove
 (`!m n. coprime(m,n)
         ==> (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group)
             isomorphic_group
             prod_group
              (special_linear_group(integer_mod_ring m):(int^N^N)group)
              (special_linear_group(integer_mod_ring n):(int^N^N)group)`,
  REWRITE_TAC[isomorphic_group] THEN
  MESON_TAC[GROUP_ISOMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL = prove
 (`!m n a b.
        coprime(m,n) /\
        group_carrier(special_linear_group(integer_mod_ring m):(int^N^N)group)
        HAS_SIZE a /\
        group_carrier(special_linear_group(integer_mod_ring n):(int^N^N)group)
        HAS_SIZE b
        ==> group_carrier(special_linear_group(integer_mod_ring(m * n)):
                          (int^N^N)group)
            HAS_SIZE (a * b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ o
    MATCH_MP ISOMORPHIC_GROUP_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th]) THEN
  ASM_SIMP_TAC[PROD_GROUP; HAS_SIZE_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* The order of SL_2(Z/nZ). A unimodular first row has exactly n completions *)
(* to a matrix of determinant 1, so the order is n times the number of       *)
(* unimodular rows. For n = p^k this gives p^(3k-2) * (p^2 - 1), and then by *)
(* multiplicativity the order is n^3 * prod_(p|n) (1 - 1/p^2) for all n > 0. *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MOD_DET2_LINE = prove
 (`!n a b.
        ~(n = 0) /\ coprime(gcd(a,b),&n)
        ==> {(c,d) | c IN ring_carrier(integer_mod_ring n) /\
                     d IN ring_carrier(integer_mod_ring n) /\
                     (a * d - b * c == &1) (mod &n)}
            HAS_SIZE n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?c0 d0:int. (a * d0 - b * c0 == &1) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(gcd(a:int,b),&n)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:int`,`:A`] BIJECTIONS_HAS_SIZE) THEN
  EXISTS_TAC `ring_carrier(integer_mod_ring n)` THEN
  EXISTS_TAC `\t:int. (c0 + t * a) rem &n,(d0 + t * b) rem &n` THEN
  EXISTS_TAC `\p:int#int. (d0 * (FST p - c0) - c0 * (SND p - d0)) rem &n` THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FST; SND; INT_REM_REM;
              INTEGER_MOD_RING_CARRIER_REM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:int` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC INT_REM_EQ_CONG THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `(a:int * d0 - b * c0 == &1) (mod &n)` THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN STRIP_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_REM_EQ_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:int * d0 - b * c0 == &1) (mod &n)`;
      `(a:int * d - b * c == &1) (mod &n)`] THEN
    CONV_TAC INTEGER_RULE]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_ROWS = prove
 (`!n k. ~(n = 0) /\
         {(a,b) | a IN ring_carrier(integer_mod_ring n) /\
                  b IN ring_carrier(integer_mod_ring n) /\
                  coprime(gcd(a,b),&n)} HAS_SIZE k
         ==> group_carrier(special_linear_group(integer_mod_ring n):
                           (int^2^2)group) HAS_SIZE (k * n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_SIZE_MAT2_DEPENDENT THEN
  EXISTS_TAC `\a b. a IN ring_carrier(integer_mod_ring n) /\
                    b IN ring_carrier(integer_mod_ring n) /\
                    coprime(gcd(a,b),&n)` THEN
  EXISTS_TAC `\a b c d. c IN ring_carrier(integer_mod_ring n) /\
                        d IN ring_carrier(integer_mod_ring n) /\
                        (a * d - b * c == &1) (mod &n)` THEN
  ASM_SIMP_TAC[INTEGER_MOD_DET2_LINE] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(a:int * d - b * c == &1) (mod &n)` THEN CONV_TAC INTEGER_RULE);;

let HAS_SIZE_INTEGER_MOD_RING_MULTIPLES = prove
 (`!p j. ~(p = 0) /\ ~(j = 0)
         ==> {x | x IN ring_carrier(integer_mod_ring(p * j)) /\ &p divides x}
             HAS_SIZE j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0:int < &p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(integer_mod_ring(p * j)) /\ &p divides x} =
    IMAGE (\y. &p * y) (ring_carrier(integer_mod_ring j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE;
                    IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ; MULT_EQ_0] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:int` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `y:int` SUBST_ALL_TAC o
                    REWRITE_RULE[int_divides]) THEN
      EXISTS_TAC `y:int` THEN REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`&0:int <= &p * y`; `&p:int * y < &p * &j`] THEN
      ASM_SIMP_TAC[INT_LE_MUL_EQ; INT_LT_LMUL_EQ];
      X_GEN_TAC `y:int` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[INT_LE_MUL_EQ; INT_LT_LMUL_EQ] THEN CONV_TAC INTEGER_RULE];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING] THEN
    ASM_SIMP_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]]);;

let HAS_SIZE_UNIMODULAR_ROWS_PRIMEPOW = prove
 (`!p k. prime p /\ ~(k = 0)
         ==> {(a,b) | a IN ring_carrier(integer_mod_ring(p EXP k)) /\
                      b IN ring_carrier(integer_mod_ring(p EXP k)) /\
                      coprime(gcd(a,b),&(p EXP k))}
             HAS_SIZE (p EXP (2 * k) - p EXP (2 * k - 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b:int. coprime(gcd(a,b),&(p EXP k)) <=>
              ~(&p divides a /\ &p divides b)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_POW; INT_COPRIME_PRIMEPOW; INT_PRIME] THEN
    REWRITE_TAC[INTEGER_RULE
     `(d:int) divides gcd(a,b) <=> d divides a /\ d divides b`];
    ALL_TAC] THEN
  ABBREV_TAC `s = ring_carrier(integer_mod_ring(p EXP k))` THEN
  SUBGOAL_THEN `(s:int->bool) HAS_SIZE p EXP k /\
                {x | x IN s /\ &p divides x} HAS_SIZE p EXP (k - 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
                   EXP_EQ_0; PRIME_IMP_NZ];
      SUBGOAL_THEN `p EXP k = p * p EXP (k - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN
        UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC;
        MATCH_MP_TAC HAS_SIZE_INTEGER_MOD_RING_MULTIPLES THEN
        ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{(a,b) | a IN s /\ b IN s /\ ~(&p divides a /\ &p divides b)} =
    {(a,b) | a IN s /\ b IN s} DIFF
    {(a,b) | a IN {x | x IN s /\ &p divides x} /\
             b IN {x | x IN s /\ &p divides x}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_DIFF;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p EXP (2 * k) - p EXP (2 * k - 2) =
    p EXP k * p EXP k - p EXP (k - 1) * p EXP (k - 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN BINOP_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC;
    MATCH_MP_TAC HAS_SIZE_DIFF THEN ASM_SIMP_TAC[HAS_SIZE_PRODUCT] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    SIMP_TAC[]]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRIMEPOW = prove
 (`!p k. prime p /\ ~(k = 0)
         ==> group_carrier(special_linear_group(integer_mod_ring(p EXP k)):
                           (int^2^2)group)
             HAS_SIZE p EXP (3 * k - 2) * (p EXP 2 - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `p EXP (3 * k - 2) * (p EXP 2 - 1) =
    (p EXP (2 * k) - p EXP (2 * k - 2)) * p EXP k`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `k:num` num_CASES) THEN
    ASM_REWRITE_TAC[ADD1] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE
     `3 * (j + 1) - 2 = (2 * j + j) + 1 /\ 2 * (j + 1) = 2 * j + 2 /\
      2 * (j + 1) - 2 = 2 * j`] THEN
    SUBGOAL_THEN `1 <= p EXP 2 /\ p EXP (2 * j) <= p EXP (2 * j + 2)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `1 <= p EXP 2` ASSUME_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0;
                     PRIME_IMP_NZ; ARITH];
        ASM_REWRITE_TAC[EXP_ADD] THEN
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x:num = x * 1`] THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_SUB;
                 GSYM INT_OF_NUM_POW] THEN
    REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING;
    MATCH_MP_TAC HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_ROWS THEN
    ASM_SIMP_TAC[HAS_SIZE_UNIMODULAR_ROWS_PRIMEPOW; EXP_EQ_0; PRIME_IMP_NZ]]);;

let MULTIPLICATIVE_PRIME_DIVISORS_PRODUCT = prove
 (`!(f:num->real) e h.
        f 1 = &1 /\
        (!m n. coprime(m,n) /\ ~(m = 0) /\ ~(n = 0)
               ==> f(m * n) = f m * f n) /\
        (!p k. prime p /\ ~(k = 0) ==> f(p EXP k) = &p pow (e * k) * h p)
        ==> !n. ~(n = 0)
                ==> f n = &n pow e * product {p | prime p /\ p divides n} h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. 1 < n ==> f n = &n pow e * product {p | prime p /\ p divides n} h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(a = 0) /\ ~(b = 0)` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`1 < a`; `1 < b`] THEN ARITH_TAC;
        ASM_SIMP_TAC[]] THEN
      SUBGOAL_THEN
       `{p | prime p /\ p divides a * b} =
        {p | prime p /\ p divides a} UNION {p | prime p /\ p divides b}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
        MESON_TAC[PRIME_DIVPROD_EQ];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_UNION o
        rand o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS] THEN
        REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                    NOT_IN_EMPTY] THEN
        ASM_MESON_TAC[COPRIME_PRIME];
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_POW_MUL; REAL_MUL_AC]];
      MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `{q | prime q /\ q divides p EXP k} = {p}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
        ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME; DIVIDES_REFL;
                      DIVIDES_REXP];
        REWRITE_TAC[PRODUCT_SING; GSYM REAL_OF_NUM_POW; REAL_POW_POW] THEN
        REWRITE_TAC[MULT_SYM]]];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 1` THENL
     [ASM_REWRITE_TAC[REAL_POW_ONE; DIVIDES_ONE] THEN
      SUBGOAL_THEN `{p | prime p /\ p = 1} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        MESON_TAC[PRIME_1];
        REWRITE_TAC[PRODUCT_CLAUSES] THEN REAL_ARITH_TAC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`~(n = 0)`; `~(n = 1)`] THEN ARITH_TAC]]);;

let CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_carrier(special_linear_group(integer_mod_ring n):
                                (int^2^2)group)) /\
           &(CARD(group_carrier(special_linear_group(integer_mod_ring n):
                                (int^2^2)group))) =
           &n pow 3 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> FINITE(group_carrier(special_linear_group(integer_mod_ring n):
                                 (int^2^2)group))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`n:num`;
                   `CARD {(a,b) | a IN ring_carrier(integer_mod_ring n) /\
                                  b IN ring_carrier(integer_mod_ring n) /\
                                  coprime(gcd(a,b),&n)}`]
                  HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_ROWS) THEN
    ASM_SIMP_TAC[HAS_SIZE] THEN
    DISCH_THEN(MATCH_MP_TAC o
      MATCH_MP (TAUT `(a ==> b /\ c) ==> a ==> b`)) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{(a,b) | a IN ring_carrier(integer_mod_ring n) /\
                         b IN ring_carrier(integer_mod_ring n)}` THEN
    ASM_SIMP_TAC[FINITE_PRODUCT; FINITE_INTEGER_MOD_RING] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MULTIPLICATIVE_PRIME_DIVISORS_PRODUCT THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`1`; `1`]
      HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_ROWS) THEN
    ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `ring_carrier(integer_mod_ring 1) = {&0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTEGER_MOD_RING_CARRIER; IN_SING] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{(a,b) | a IN {&0:int} /\ b IN {&0} /\ coprime(gcd(a,b),&1)} =
        {(&0,&0)}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING;
                    PAIR_EQ; INT_COPRIME_1];
        REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]];
      SIMP_TAC[HAS_SIZE; MULT_CLAUSES]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC HAS_SIZE_CARD THEN
    MATCH_MP_TAC HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL THEN
    ASM_SIMP_TAC[HAS_SIZE];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `k:num`]
           HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRIMEPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_SIZE_CARD) THEN
    MP_TAC(SPEC `k:num` num_CASES) THEN
    ASM_REWRITE_TAC[ADD1] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE
     `3 * (j + 1) - 2 = 3 * j + 1 /\ 3 * (j + 1) = 3 * j + 3`] THEN
    SUBGOAL_THEN `1 <= p EXP 2 /\ ~(&p:real = &0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0; PRIME_IMP_NZ;
                   REAL_OF_NUM_EQ; ARITH];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUB;
                 GSYM REAL_OF_NUM_POW; REAL_POW_ADD] THEN
    UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The indices of Gamma(n), Gamma_1(n) and Gamma_0(n) in SL_2(Z) for n > 0,  *)
(* as products over the primes p dividing n: n^3 * prod (1 - 1/p^2),         *)
(* n^2 * prod (1 - 1/p^2) and n * prod (1 + 1/p). On the way: Euler's phi    *)
(* function counts the units of Z/nZ, and phi(n) = n * prod (1 - 1/p).       *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_INTEGER_MOD_RING_UNITS = prove
 (`!n. ~(n = 0) ==> {x | ring_unit(integer_mod_ring n) x} HAS_SIZE phi n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:A`] BIJECTIONS_HAS_SIZE) THEN
  MAP_EVERY EXISTS_TAC
   [`{m | 0 < m /\ m <= n /\ coprime(m,n)}`;
    `\m. &m rem &n`;
    `\x. if x = &0 then n else num_of_int x`] THEN
  REWRITE_TAC[IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!x y n:int. (x == y) (mod n) /\ coprime(y,n) ==> coprime(x,n)`) THEN
      EXISTS_TAC `&m:int` THEN
      ASM_REWRITE_TAC[GSYM num_coprime; GSYM INT_REM_EQ; INT_REM_REM];
      ASM_CASES_TAC `m:num = n` THENL
       [ASM_REWRITE_TAC[INT_REM_EQ_0; INT_DIVIDES_REFL];
        SUBGOAL_THEN `&m rem &n = &m` SUBST1_TAC THENL
         [REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_NUM; INT_POS; INT_OF_NUM_LT;
                      INT_OF_NUM_EQ] THEN
          MAP_EVERY UNDISCH_TAC [`m:num <= n`; `~(m:num = n)`] THEN ARITH_TAC;
          ASM_SIMP_TAC[INT_OF_NUM_EQ; NUM_OF_INT_OF_NUM;
                       ARITH_RULE `0 < m ==> ~(m = 0)`]]]];
    X_GEN_TAC `x:int` THEN STRIP_TAC THEN ASM_CASES_TAC `x:int = &0` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `n = 1` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `coprime(x:int,&n)` THEN
        ASM_REWRITE_TAC[INT_COPRIME_0; GSYM num_divides; DIVIDES_ONE];
        REWRITE_TAC[ARITH; INT_REM_EQ_0; INT_DIVIDES_REFL] THEN
        CONV_TAC NUMBER_RULE];
      ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE; num_coprime;
                   INT_OF_NUM_OF_INT] THEN
      REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_NUM] THEN
      MAP_EVERY UNDISCH_TAC [`&0:int <= x`; `x:int < &n`; `~(x:int = &0)`] THEN
      INT_ARITH_TAC];
    REWRITE_TAC[HAS_SIZE; phi] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `0..n` THEN REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[LE_0]]);;

let PHI_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> &(phi n) =
           &n * product {p | prime p /\ p divides n} (\p. &1 - inv(&p))`,
  MP_TAC(ISPECL [`\n. (&(phi n):real)`; `1`; `\p. (&1 - inv(&p)):real`]
                MULTIPLICATIVE_PRIME_DIVISORS_PRODUCT) THEN
  REWRITE_TAC[REAL_POW_1; MULT_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[PHI_1; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
  SIMP_TAC[PHI_MULTIPLICATIVE] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PHI_PRIMEPOW] THEN
  MP_TAC(SPEC `k:num` num_CASES) THEN ASM_REWRITE_TAC[ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN REWRITE_TAC[ADD_SUB] THEN
  SUBGOAL_THEN `p EXP j <= p EXP (j + 1) /\ ~(&p:real = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; PRIME_IMP_NZ] THEN
    REWRITE_TAC[EXP_ADD; EXP_1] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x:num = x * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_SIMP_TAC[LE_1; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM REAL_OF_NUM_POW; REAL_POW_ADD] THEN
  UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD);;

let INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> FINITE (group_cosets (special_linear_group integer_ring)
                    (principal_congruence_subgroup n)) /\
           &(CARD (group_cosets (special_linear_group integer_ring)
                    (principal_congruence_subgroup n))) =
           &n pow 3 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `CARD(group_carrier(special_linear_group(integer_mod_ring n):
                                  (int^2^2)group))`
         (MATCH_MP CARD_HAS_SIZE_CONG
                   (SPEC `n:num` INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP))) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let INDEX_CONGRUENCE_SUBGROUP_1_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> FINITE (group_cosets (special_linear_group integer_ring)
                    (congruence_subgroup_1 n)) /\
           &(CARD (group_cosets (special_linear_group integer_ring)
                    (congruence_subgroup_1 n))) =
           &n pow 2 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` INDEX_CONGRUENCE_SUBGROUP_1) THEN
  ABBREV_TAC `G = special_linear_group(integer_mod_ring n):(int^2^2)group` THEN
  ABBREV_TAC
   `U = {m:int^2^2 | m IN group_carrier G /\
                     ring_matrix_upper (integer_mod_ring n) m /\
                     !i. 1 <= i /\ i <= dimindex(:2)
                         ==> m$i$i = ring_1(integer_mod_ring n)}` THEN
  ABBREV_TAC
   `c = CARD (group_cosets (G:(int^2^2)group) U)` THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(G:(int^2^2)group)) /\
    &(CARD(group_carrier G)) =
    &n pow 3 * product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:int^2^2->bool) subgroup_of G /\ U HAS_SIZE n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "G"] THEN
    REWRITE_TAC[SPECIAL_UNIPOTENT_SUBGROUP] THEN
    MP_TAC(ISPEC `integer_mod_ring n` HAS_SIZE_SPECIAL_UNIPOTENT_2) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (group_cosets (G:(int^2^2)group) U) /\
    CARD (group_cosets (G:(int^2^2)group) U) = c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_GROUP_COSETS];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:num` o MATCH_MP CARD_HAS_SIZE_CONG) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:(int^2^2)group`; `U:int^2^2->bool`]
                (GSYM LAGRANGE_THEOREM_GROUP_COSETS)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_SIZE_CARD) THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_num`) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(&n:real = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
           `q:real`) THEN
  SPEC_TAC(`&n:real`,`x:real`) THEN SPEC_TAC(`&c:real`,`y:real`) THEN
  CONV_TAC REAL_RING);;

let INDEX_CONGRUENCE_SUBGROUP_0_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> FINITE (group_cosets (special_linear_group integer_ring)
                    (congruence_subgroup_0 n)) /\
           &(CARD (group_cosets (special_linear_group integer_ring)
                    (congruence_subgroup_0 n))) =
           &n * product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` INDEX_CONGRUENCE_SUBGROUP_0) THEN
  ABBREV_TAC `G = special_linear_group(integer_mod_ring n):(int^2^2)group` THEN
  ABBREV_TAC
   `B = {m:int^2^2 | m IN group_carrier G /\
                     ring_matrix_upper (integer_mod_ring n) m}` THEN
  ABBREV_TAC
   `c = CARD (group_cosets (G:(int^2^2)group) B)` THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(G:(int^2^2)group)) /\
    &(CARD(group_carrier G)) =
    &n pow 3 * product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:int^2^2->bool) subgroup_of G /\ B HAS_SIZE phi n * n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "G"] THEN
    REWRITE_TAC[SPECIAL_UPPER_TRIANGULAR_SUBGROUP] THEN
    SUBGOAL_THEN `CARD {x | ring_unit(integer_mod_ring n) x} = phi n`
     (SUBST1_TAC o SYM)
    THENL
     [MATCH_MP_TAC HAS_SIZE_CARD THEN
      ASM_SIMP_TAC[HAS_SIZE_INTEGER_MOD_RING_UNITS];
      ALL_TAC] THEN
    MP_TAC(ISPEC `integer_mod_ring n`
           HAS_SIZE_SPECIAL_UPPER_TRIANGULAR_2_UNITS) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (group_cosets (G:(int^2^2)group) B) /\
    CARD (group_cosets (G:(int^2^2)group) B) = c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_GROUP_COSETS];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:num` o MATCH_MP CARD_HAS_SIZE_CONG) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:(int^2^2)group`; `B:int^2^2->bool`]
                (GSYM LAGRANGE_THEOREM_GROUP_COSETS)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_SIZE_CARD) THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_num`) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[PHI_PRODUCT] THEN
  SUBGOAL_THEN
   `product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2)) =
    product {p | prime p /\ p divides n} (\p. &1 - inv(&p)) *
    product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_SPECIAL_DIVISORS] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[REAL_POW_2; REAL_INV_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(product {p | prime p /\ p divides n} (\p. &1 - inv(&p)) = &0) /\
    ~(&n:real = &0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_EQ_0; FINITE_SPECIAL_DIVISORS; REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[NOT_EXISTS_THM; IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `&1 - inv(&q) = &0` THEN
    REWRITE_TAC[REAL_SUB_0; GSYM REAL_OF_NUM_LE] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[REAL_INV_EQ_1] THEN
    REAL_ARITH_TAC;
    SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 - inv(&p))`,
             `q1:real`) THEN
    SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`,
             `q2:real`) THEN
    SPEC_TAC(`&n:real`,`x:real`) THEN SPEC_TAC(`&c:real`,`y:real`) THEN
    CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* Indices in PSL_2(Z) of subgroups containing -I, such as Gamma_0(n).       *)
(* ------------------------------------------------------------------------- *)

let INDEX_PSL2_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. group_cosets (projective_special_linear_group integer_ring)
        (IMAGE (right_coset (special_linear_group integer_ring)
                  {ring_matrix_scalar integer_ring c:int^2^2 | c |
                   c IN ring_carrier integer_ring /\
                   ring_pow integer_ring c (dimindex(:2)) =
                   ring_1 integer_ring})
                (congruence_subgroup_0 n)) =_c
       group_cosets (special_linear_group integer_ring)
        (congruence_subgroup_0 n)`,
  GEN_TAC THEN REWRITE_TAC[projective_special_linear_group] THEN
  MATCH_MP_TAC CARD_EQ_GROUP_COSETS_QUOTIENT_GROUP THEN
  REWRITE_TAC[SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP;
              CONGRUENCE_SUBGROUP_0] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
   (ISPEC `integer_ring` SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `c:int` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN DISCH_THEN(K ALL_TAC) THEN
  SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[INTEGER_RING; INT_DIVIDES_0]);;

let INDEX_PSL2_CONGRUENCE_SUBGROUP_0_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> FINITE
            (group_cosets (projective_special_linear_group integer_ring)
              (IMAGE (right_coset (special_linear_group integer_ring)
                       {ring_matrix_scalar integer_ring c:int^2^2 | c |
                        c IN ring_carrier integer_ring /\
                        ring_pow integer_ring c (dimindex(:2)) =
                        ring_1 integer_ring})
                     (congruence_subgroup_0 n))) /\
           &(CARD
            (group_cosets (projective_special_linear_group integer_ring)
              (IMAGE (right_coset (special_linear_group integer_ring)
                       {ring_matrix_scalar integer_ring c:int^2^2 | c |
                        c IN ring_carrier integer_ring /\
                        ring_pow integer_ring c (dimindex(:2)) =
                        ring_1 integer_ring})
                     (congruence_subgroup_0 n)))) =
           &n * product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` INDEX_CONGRUENCE_SUBGROUP_0_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `CARD (group_cosets (special_linear_group integer_ring)
                      (congruence_subgroup_0 n))`
         (MATCH_MP CARD_HAS_SIZE_CONG
           (ONCE_REWRITE_RULE[CARD_EQ_SYM]
             (SPEC `n:num` INDEX_PSL2_CONGRUENCE_SUBGROUP_0)))) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Indices in PSL_2(Z) of the images of Gamma(n) and Gamma_1(n). For n > 2   *)
(* these subgroups do not contain -I, and the indices are half those in      *)
(* SL_2(Z): the preimage of the image of Gamma(n) is the preimage of {I,-I}  *)
(* in SL_2(Z/nZ), and that of Gamma_1(n) is the preimage of U{I,-I}.         *)
(* ------------------------------------------------------------------------- *)

let SCALAR_SUBGROUP_SPECIAL_LINEAR_GROUP_INTEGER = prove
 (`{ring_matrix_scalar integer_ring c:int^2^2 | c |
    c IN ring_carrier integer_ring /\
    ring_pow integer_ring c (dimindex(:2)) = ring_1 integer_ring} =
   {ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (--(&1)) (&0) (&0) (--(&1))}`,
  SUBGOAL_THEN
   `!c. ring_matrix_scalar integer_ring c:int^2^2 = ring_mat2 c (&0) (&0) c`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MATRIX_SCALAR_COMPONENT;
             RING_MAT2_COMPONENT; ARITH; INTEGER_RING];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY;
                INTEGER_RING; IN_UNIV; INTEGER_RING_POW; DIMINDEX_2] THEN
    REWRITE_TAC[INT_POW_2;
                INT_RING `c:int * c = &1 <=> c = &1 \/ c = --(&1)`] THEN
    MESON_TAC[]]);;

let NORMAL_SUBGROUP_SCALARS_SPECIAL_LINEAR_GROUP_INTEGER_MOD = prove
 (`!n. IMAGE (ring_matrix_map (ring_of_int (integer_mod_ring n)))
             {ring_mat2 (&1) (&0) (&0) (&1),
              ring_mat2 (--(&1)) (&0) (&0) (--(&1))}
       normal_subgroup_of special_linear_group(integer_mod_ring n)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM SCALAR_SUBGROUP_SPECIAL_LINEAR_GROUP_INTEGER] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_OF_EPIMORPHIC_IMAGE THEN
  EXISTS_TAC `special_linear_group integer_ring:(int^2^2)group` THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
              SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP]);;

let SCALARS_SPECIAL_LINEAR_GROUP_INTEGER_MOD = prove
 (`!n. 2 < n
       ==> IMAGE (ring_matrix_map (ring_of_int (integer_mod_ring n)))
             {ring_mat2 (&1) (&0) (&0) (&1),
              ring_mat2 (--(&1)) (&0) (&0) (--(&1))} =
           {group_id(special_linear_group(integer_mod_ring n):(int^2^2)group),
            ring_matrix_map (ring_of_int (integer_mod_ring n))
             (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))} /\
           ~(group_id(special_linear_group(integer_mod_ring n)) =
             ring_matrix_map (ring_of_int (integer_mod_ring n))
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))) /\
           ~(ring_matrix_map (ring_of_int (integer_mod_ring n))
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) IN
             {m | m IN group_carrier
                         (special_linear_group(integer_mod_ring n)) /\
                  ring_matrix_upper (integer_mod_ring n) m /\
                  !i. 1 <= i /\ i <= dimindex(:2)
                      ==> m$i$i = ring_1(integer_mod_ring n)})`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((--(&1):int == &1) (mod &n))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ_ALT] INT_CONG_IMP_EQ)) THEN
    UNDISCH_TAC `2 < (n:num)` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 SPECIAL_LINEAR_GROUP_INTEGER_MAT2)] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    MESON_TAC[GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
              group_epimorphism];
    DISCH_TAC THEN
    UNDISCH_TAC `~((--(&1):int == &1) (mod &n))` THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `--(&1):int`; `&0:int`; `&0:int`; `--(&1):int`]
           IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2) THEN
    REWRITE_TAC[principal_congruence_subgroup; group_kernel; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MP_TAC(SPECL [`n:num`; `--(&1):int`; `&0:int`; `&0:int`; `--(&1):int`]
           IN_CONGRUENCE_SUBGROUP_1_MAT2) THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_PREIMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[]]);;

let INDEX_PSL2_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. group_cosets (projective_special_linear_group integer_ring)
        (IMAGE (right_coset (special_linear_group integer_ring)
                  {ring_matrix_scalar integer_ring c:int^2^2 | c |
                   c IN ring_carrier integer_ring /\
                   ring_pow integer_ring c (dimindex(:2)) =
                   ring_1 integer_ring})
                (principal_congruence_subgroup n)) =_c
       group_cosets (special_linear_group(integer_mod_ring n):
                           (int^2^2)group)
        (IMAGE (ring_matrix_map (ring_of_int (integer_mod_ring n)))
                {ring_mat2 (&1) (&0) (&0) (&1),
                 ring_mat2 (--(&1)) (&0) (&0) (--(&1))})`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `projective_special_linear_group integer_ring:(int^2^2->bool)group`;
    `special_linear_group(integer_mod_ring n):(int^2^2)group`;
    `right_coset (special_linear_group integer_ring)
       {ring_matrix_scalar integer_ring c:int^2^2 | c |
        c IN ring_carrier integer_ring /\
        ring_pow integer_ring c (dimindex(:2)) = ring_1 integer_ring}`;
    `ring_matrix_map (ring_of_int (integer_mod_ring n)):int^2^2->int^2^2`;
    `{group_id(special_linear_group(integer_mod_ring n):(int^2^2)group)}`]
   CARD_EQ_GROUP_COSETS_IMAGE_PREIMAGE) THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_PROJECTIVE_SPECIAL_LINEAR_GROUP;
              GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
              TRIVIAL_SUBGROUP_OF] THEN
  REWRITE_TAC[projective_special_linear_group] THEN
  SIMP_TAC[GROUP_KERNEL_RIGHT_COSET;
           SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP] THEN
  REWRITE_TAC[SCALAR_SUBGROUP_SPECIAL_LINEAR_GROUP_INTEGER] THEN
  MP_TAC(SPEC `n:num`
    NORMAL_SUBGROUP_SCALARS_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[GROUP_SETMUL_LID] THEN
  REWRITE_TAC[principal_congruence_subgroup; group_kernel; IN_SING]);;

let INDEX_PSL2_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. group_cosets (projective_special_linear_group integer_ring)
        (IMAGE (right_coset (special_linear_group integer_ring)
                  {ring_matrix_scalar integer_ring c:int^2^2 | c |
                   c IN ring_carrier integer_ring /\
                   ring_pow integer_ring c (dimindex(:2)) =
                   ring_1 integer_ring})
                (congruence_subgroup_1 n)) =_c
       group_cosets (special_linear_group(integer_mod_ring n):
                           (int^2^2)group)
        (group_setmul (special_linear_group(integer_mod_ring n))
           {m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
                ring_matrix_upper (integer_mod_ring n) m /\
                !i. 1 <= i /\ i <= dimindex(:2)
                    ==> m$i$i = ring_1(integer_mod_ring n)}
           (IMAGE (ring_matrix_map (ring_of_int (integer_mod_ring n)))
                  {ring_mat2 (&1) (&0) (&0) (&1),
                   ring_mat2 (--(&1)) (&0) (&0) (--(&1))}))`,
  GEN_TAC THEN REWRITE_TAC[CONGRUENCE_SUBGROUP_1_PREIMAGE] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `projective_special_linear_group integer_ring:(int^2^2->bool)group`;
    `special_linear_group(integer_mod_ring n):(int^2^2)group`;
    `right_coset (special_linear_group integer_ring)
       {ring_matrix_scalar integer_ring c:int^2^2 | c |
        c IN ring_carrier integer_ring /\
        ring_pow integer_ring c (dimindex(:2)) = ring_1 integer_ring}`;
    `ring_matrix_map (ring_of_int (integer_mod_ring n)):int^2^2->int^2^2`;
    `{m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
          ring_matrix_upper (integer_mod_ring n) m /\
          !i. 1 <= i /\ i <= dimindex(:2)
              ==> m$i$i = ring_1(integer_mod_ring n)}:int^2^2->bool`]
   CARD_EQ_GROUP_COSETS_IMAGE_PREIMAGE) THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_PROJECTIVE_SPECIAL_LINEAR_GROUP;
              GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
              SPECIAL_UNIPOTENT_SUBGROUP] THEN
  REWRITE_TAC[projective_special_linear_group] THEN
  SIMP_TAC[GROUP_KERNEL_RIGHT_COSET;
           SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP] THEN
  REWRITE_TAC[SCALAR_SUBGROUP_SPECIAL_LINEAR_GROUP_INTEGER]);;

let INDEX_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRODUCT = prove
 (`!n h d.
        ~(n = 0) /\
        h subgroup_of special_linear_group(integer_mod_ring n) /\
        h HAS_SIZE d
        ==> FINITE (group_cosets (special_linear_group
                                (integer_mod_ring n):(int^2^2)group)
                     h) /\
            &(CARD (group_cosets (special_linear_group
                                (integer_mod_ring n):(int^2^2)group)
                     h)) * &d =
            &n pow 3 *
            product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_COSETS];
    MP_TAC(ISPECL [`special_linear_group(integer_mod_ring n):(int^2^2)group`;
                   `h:int^2^2->bool`] (GSYM LAGRANGE_THEOREM_GROUP_COSETS)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_SIZE_CARD) THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_num`) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL]]);;

let INDEX_PSL2_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT = prove
 (`!n. 2 < n
       ==> FINITE
            (group_cosets (projective_special_linear_group integer_ring)
              (IMAGE (right_coset (special_linear_group integer_ring)
                       {ring_matrix_scalar integer_ring c:int^2^2 | c |
                        c IN ring_carrier integer_ring /\
                        ring_pow integer_ring c (dimindex(:2)) =
                        ring_1 integer_ring})
                     (principal_congruence_subgroup n))) /\
           &(CARD
            (group_cosets (projective_special_linear_group integer_ring)
              (IMAGE (right_coset (special_linear_group integer_ring)
                       {ring_matrix_scalar integer_ring c:int^2^2 | c |
                        c IN ring_carrier integer_ring /\
                        ring_pow integer_ring c (dimindex(:2)) =
                        ring_1 integer_ring})
                     (principal_congruence_subgroup n)))) =
           &n pow 3 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2)) /
           &2`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` INDEX_PSL2_PRINCIPAL_CONGRUENCE_SUBGROUP) THEN
  MP_TAC(SPEC `n:num` SCALARS_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  MP_TAC(SPEC `n:num`
    NORMAL_SUBGROUP_SCALARS_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = IMAGE (ring_matrix_map (ring_of_int (integer_mod_ring n)))
              {ring_mat2 (&1) (&0) (&0) (&1),
               ring_mat2 (--(&1)) (&0) (&0) (--(&1))}:int^2^2->bool` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Seq") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(S:int^2^2->bool) HAS_SIZE 2` ASSUME_TAC THENL
   [REMOVE_THEN "Seq" SUBST1_TAC THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES;
                 IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REMOVE_THEN "Seq" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`n:num`; `S:int^2^2->bool`; `2`]
         INDEX_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `2 < (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `c = CARD (group_cosets (special_linear_group
                     (integer_mod_ring n):(int^2^2)group)
               S)` THEN
  STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `c:num` o MATCH_MP CARD_HAS_SIZE_CONG) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `&c * &2 =
    &n pow 3 *
    product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))` THEN
  SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
           `q:real`) THEN
  SPEC_TAC(`&n:real`,`x:real`) THEN SPEC_TAC(`&c:real`,`y:real`) THEN
  CONV_TAC REAL_FIELD);;

let INDEX_PSL2_CONGRUENCE_SUBGROUP_1_PRODUCT = prove
 (`!n. 2 < n
       ==> FINITE
            (group_cosets (projective_special_linear_group integer_ring)
              (IMAGE (right_coset (special_linear_group integer_ring)
                       {ring_matrix_scalar integer_ring c:int^2^2 | c |
                        c IN ring_carrier integer_ring /\
                        ring_pow integer_ring c (dimindex(:2)) =
                        ring_1 integer_ring})
                     (congruence_subgroup_1 n))) /\
           &(CARD
            (group_cosets (projective_special_linear_group integer_ring)
              (IMAGE (right_coset (special_linear_group integer_ring)
                       {ring_matrix_scalar integer_ring c:int^2^2 | c |
                        c IN ring_carrier integer_ring /\
                        ring_pow integer_ring c (dimindex(:2)) =
                        ring_1 integer_ring})
                     (congruence_subgroup_1 n)))) =
           &n pow 2 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2)) /
           &2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 < (n:num)` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` INDEX_PSL2_CONGRUENCE_SUBGROUP_1) THEN
  MP_TAC(SPEC `n:num` SCALARS_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  MP_TAC(SPEC `n:num`
    NORMAL_SUBGROUP_SCALARS_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `K = special_linear_group(integer_mod_ring n):(int^2^2)group` THEN
  ABBREV_TAC
   `U = {m:int^2^2 | m IN group_carrier K /\
                     ring_matrix_upper (integer_mod_ring n) m /\
                     !i. 1 <= i /\ i <= dimindex(:2)
                         ==> m$i$i = ring_1(integer_mod_ring n)}` THEN
  ABBREV_TAC
   `S = IMAGE (ring_matrix_map (ring_of_int (integer_mod_ring n)))
              {ring_mat2 (&1) (&0) (&0) (&1),
               ring_mat2 (--(&1)) (&0) (&0) (--(&1))}:int^2^2->bool` THEN
  ABBREV_TAC
   `v = ring_matrix_map (ring_of_int (integer_mod_ring n))
         (ring_mat2 (--(&1)) (&0) (&0) (--(&1))):int^2^2` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Seq") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(U:int^2^2->bool) subgroup_of K /\ U HAS_SIZE n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "K"] THEN
    REWRITE_TAC[SPECIAL_UNIPOTENT_SUBGROUP] THEN
    MP_TAC(ISPEC `integer_mod_ring n` HAS_SIZE_SPECIAL_UNIPOTENT_2) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:int^2^2->bool) HAS_SIZE 2` ASSUME_TAC THENL
   [USE_THEN "Seq" SUBST1_TAC THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES;
                 IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:int^2^2->bool) INTER S = {group_id K}` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_id K IN (U:int^2^2->bool)` MP_TAC THENL
     [UNDISCH_TAC `(U:int^2^2->bool) subgroup_of K` THEN SIMP_TAC[subgroup_of];
      REMOVE_THEN "Seq" SUBST1_TAC THEN ASM SET_TAC[]];
    REMOVE_THEN "Seq" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`n:num`; `group_setmul K U (S:int^2^2->bool)`; `2 * n`]
         INDEX_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_RIGHT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:(int^2^2)group`; `U:int^2^2->bool`; `S:int^2^2->bool`]
           CARD_GROUP_SETMUL_MUL) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_GROUP_SETMUL; CARD_SING] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `c = CARD (group_cosets K (group_setmul K U (S:int^2^2->bool)))` THEN
  STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `c:num` o MATCH_MP CARD_HAS_SIZE_CONG) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `&c * &(2 * n) =
    &n pow 3 *
    product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))` THEN
  SUBGOAL_THEN `~(&n:real = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
           `q:real`) THEN
  SPEC_TAC(`&n:real`,`x:real`) THEN SPEC_TAC(`&c:real`,`y:real`) THEN
  CONV_TAC REAL_FIELD);;
