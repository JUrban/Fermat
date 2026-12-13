(* ========================================================================= *)
(* Congruence subgroups of SL_N over a commutative ring, and SL_2(Z[1/q]).   *)
(*                                                                           *)
(* For a commutative ring r and an ideal j of r:                             *)
(*                                                                           *)
(*   ring_principal_congruence_subgroup r j   the matrices of SL_N(r) that   *)
(*        are congruent to the identity modulo j, entry by entry: the        *)
(*        kernel of SL_N(r) -> SL_N(r/j), a normal subgroup                  *)
(*        (RING_PRINCIPAL_CONGRUENCE_SUBGROUP), and more generally the       *)
(*        kernel of the map that a ring homomorphism with kernel j induces   *)
(*        on SL_N (GROUP_KERNEL_SPECIAL_LINEAR_GROUP_RING_MATRIX_MAP);       *)
(*   ring_congruence_subgroup_0 r j           the matrices of SL_2(r) whose  *)
(*        lower left entry lies in j, a subgroup                             *)
(*        (RING_CONGRUENCE_SUBGROUP_0).                                      *)
(*                                                                           *)
(* The congruence subgroups principal_congruence_subgroup n and              *)
(* congruence_subgroup_0 n of SL_2(Z) (Library/matrix_groups.ml) are the     *)
(* case r = integer_ring, j = (n) (RING_PRINCIPAL_CONGRUENCE_SUBGROUP_       *)
(* INTEGER, RING_CONGRUENCE_SUBGROUP_0_INTEGER).                             *)
(*                                                                           *)
(* The elementary matrices of SL_2(r), written with ring_mat2: the           *)
(* unipotent matrices [1 x; 0 1] and [1 0; x 1] and the diagonal matrices    *)
(* [u 0; 0 1/u], with their products, inverses and conjugates                *)
(* (RING_MAT2_UNIPOTENT_MUL, RING_MAT2_DIAGONAL_CONJUGATE_UNIPOTENT),        *)
(* Whitehead's identity for the diagonal matrices                            *)
(* (RING_MAT2_DIAGONAL_WHITEHEAD), and the comparison of two elements of     *)
(* SL_2(r) with the same first row (SPECIAL_LINEAR_GROUP_MAT2_FIRST_ROW).    *)
(* The proofs multiply the matrices out and leave the entries to RING_TAC.   *)
(*                                                                           *)
(* The ring Z[1/q] is subring_generated real_ring {inv(&q)}, a subring of    *)
(* the reals (no constant is introduced for it; the general facts on         *)
(* subrings of the reals are REAL_SUBRING_GENERATED_CLAUSES, _CLOSED, _UNIT  *)
(* and _INV). For q nonzero its elements are the a / q^n with a an integer   *)
(* (INTEGER_INV_SUBRING_CARRIER); for a prime q every nonzero element is     *)
(* a q^k or a / q^k with a prime to q (INTEGER_INV_SUBRING_PRIME_POWER_      *)
(* FACTOR) and the units are the q^k, the 1 / q^k and their negatives        *)
(* (INTEGER_INV_SUBRING_UNIT). For n prime to q an integer lies in the       *)
(* ideal n Z[1/q] iff n divides it (INTEGER_INV_SUBRING_IDEAL_INTEGER) and   *)
(* every element is congruent to an integer modulo n Z[1/q] (INTEGER_INV_    *)
(* SUBRING_IDEAL_LIFT). So there is a ring epimorphism from Z[1/q] onto      *)
(* integer_mod_ring n with kernel n Z[1/q] that reduces the integers modulo  *)
(* n (INTEGER_INV_SUBRING_REDUCTION): for any ring r and ideal j with these  *)
(* two properties the reduction of the integers modulo n factors through     *)
(* the epimorphism a |-> a + j from the integers onto r/j                    *)
(* (RING_EPIMORPHISM_ONTO_INTEGER_MOD_RING_EXISTS).                          *)
(*                                                                           *)
(* SL_2(Z[1/q]) is special_linear_group of that ring, on the type real^2^2,  *)
(* and SL_2(Z) goes into it by ring_matrix_map real_of_int. An integral      *)
(* matrix lies in a congruence subgroup of level prime to q over Z[1/q] iff  *)
(* it lies in the congruence subgroup of SL_2(Z) of that level               *)
(* (CONGRUENCE_SUBGROUP_0_INTEGER_INV_INTEGER,                               *)
(* PRINCIPAL_CONGRUENCE_SUBGROUP_INTEGER_INV_INTEGER); conjugation by        *)
(* [q 0; 0 1] takes Gamma_0(N) INTER Gamma(M) into the congruence subgroups  *)
(* of these levels over Z[1/q] (CONGRUENCE_SUBGROUP_0_INTEGER_INV_           *)
(* CONJUGATE); and for M prime to q reduction modulo M is an epimorphism     *)
(* from SL_2(Z[1/q]) onto SL_2(Z/M) whose kernel is the principal            *)
(* congruence subgroup of level M (SPECIAL_LINEAR_GROUP_2_INTEGER_INV_       *)
(* REDUCTION).                                                               *)
(* ========================================================================= *)

needs "Library/sl2z.ml";;

let congruence_subgroups_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The congruence subgroups of SL_N(r) and SL_2(r) for an ideal j of r.      *)
(* ------------------------------------------------------------------------- *)

let ring_principal_congruence_subgroup = new_definition
 `ring_principal_congruence_subgroup (r:A ring) (j:A->bool) =
        {m:A^N^N | m IN group_carrier(special_linear_group r) /\
                   !i k. 1 <= i /\ i <= dimindex(:N) /\
                         1 <= k /\ k <= dimindex(:N)
                         ==> ring_sub r (m$i$k)
                                        ((ring_matrix_1 r:A^N^N)$i$k) IN j}`;;

let ring_congruence_subgroup_0 = new_definition
 `ring_congruence_subgroup_0 (r:A ring) (j:A->bool) =
        {m:A^2^2 | m IN group_carrier(special_linear_group r) /\
                   m$2$1 IN j}`;;

let IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!(r:A ring) j (m:A^N^N).
        m IN ring_principal_congruence_subgroup r j <=>
        m IN group_carrier(special_linear_group r) /\
        !i k. 1 <= i /\ i <= dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N)
              ==> ring_sub r (m$i$k) ((ring_matrix_1 r:A^N^N)$i$k) IN j`,
  REWRITE_TAC[ring_principal_congruence_subgroup; IN_ELIM_THM]);;

let IN_RING_CONGRUENCE_SUBGROUP_0 = prove
 (`!(r:A ring) j (m:A^2^2).
        m IN ring_congruence_subgroup_0 r j <=>
        m IN group_carrier(special_linear_group r) /\ m$2$1 IN j`,
  REWRITE_TAC[ring_congruence_subgroup_0; IN_ELIM_THM]);;

let RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MONO = prove
 (`!(r:A ring) j j'.
        j SUBSET j'
        ==> (ring_principal_congruence_subgroup r j:A^N^N->bool) SUBSET
            ring_principal_congruence_subgroup r j'`,
  REWRITE_TAC[SUBSET; IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
  MESON_TAC[]);;

let RING_CONGRUENCE_SUBGROUP_0_MONO = prove
 (`!(r:A ring) j j'.
        j SUBSET j'
        ==> ring_congruence_subgroup_0 r j SUBSET
            ring_congruence_subgroup_0 r j'`,
  REWRITE_TAC[SUBSET; IN_RING_CONGRUENCE_SUBGROUP_0] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map that a ring homomorphism f induces on SL_N has the principal      *)
(* congruence subgroup of the kernel of f as its kernel. So the principal    *)
(* congruence subgroup of an ideal j is the kernel of SL_N(r) -> SL_N(r/j),  *)
(* and it is a normal subgroup of SL_N(r).                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_KERNEL_SPECIAL_LINEAR_GROUP_RING_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_kernel(special_linear_group r:(A^N^N)group,
                         special_linear_group r') (ring_matrix_map f) =
            ring_principal_congruence_subgroup r (ring_kernel(r,r') f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; group_kernel; IN_ELIM_THM;
              IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
  X_GEN_TAC `m:A^N^N` THEN
  ASM_CASES_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MATRIX_SPECIAL_LINEAR_GROUP) THEN
  MP_TAC(ISPEC `r:A ring` RING_MATRIX_1) THEN
  REWRITE_TAC[ring_matrix; SPECIAL_LINEAR_GROUP] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 th)]) THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN
  ASM_SIMP_TAC[IN_RING_KERNEL_SUB] THEN MESON_TAC[]);;

let RING_PRINCIPAL_CONGRUENCE_SUBGROUP_KERNEL = prove
 (`!(r:A ring) j.
        ring_ideal r j
        ==> (ring_principal_congruence_subgroup r j:A^N^N->bool) =
            group_kernel(special_linear_group r,
                         special_linear_group (quotient_ring r j))
                        (ring_matrix_map (ring_coset r j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_KERNEL_SPECIAL_LINEAR_GROUP_RING_MATRIX_MAP;
               RING_HOMOMORPHISM_RING_COSET; RING_KERNEL_RING_COSET]);;

let RING_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!(r:A ring) j. ring_ideal r j ==> (ring_principal_congruence_subgroup r
j:A^N^N->bool) normal_subgroup_of special_linear_group r`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRINCIPAL_CONGRUENCE_SUBGROUP_KERNEL] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]);;

let SUBGROUP_OF_RING_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!(r:A ring) j.
        ring_ideal r j
        ==> (ring_principal_congruence_subgroup r j:A^N^N->bool) subgroup_of
            special_linear_group r`,
  SIMP_TAC[RING_PRINCIPAL_CONGRUENCE_SUBGROUP;
           NORMAL_SUBGROUP_IMP_SUBGROUP]);;

let RING_PRINCIPAL_CONGRUENCE_SUBGROUP_CARRIER = prove
 (`!r:A ring.
        (ring_principal_congruence_subgroup r (ring_carrier r):A^N^N->bool) =
        group_carrier(special_linear_group r)`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
  X_GEN_TAC `m:A^N^N` THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> (p /\ q <=> p)`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MATRIX_SPECIAL_LINEAR_GROUP) THEN
  MP_TAC(ISPEC `r:A ring` RING_MATRIX_1) THEN
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices: the group operations of SL_2(r) on ring_mat2, membership  *)
(* in the congruence subgroups by entries, and Gamma_0(j) as a subgroup.     *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_MAT2 = prove
 (`(!r:A ring.
        group_id(special_linear_group r) =
        ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r)) /\
   (!(r:A ring) a b c d.
        ring_mat2 a b c d IN group_carrier(special_linear_group r)
        ==> group_inv(special_linear_group r) (ring_mat2 a b c d) =
            ring_mat2 d (ring_neg r b) (ring_neg r c) a) /\
   (!(r:A ring) a b c d a' b' c' d'.
        ring_mat2 a b c d IN group_carrier(special_linear_group r) /\
        ring_mat2 a' b' c' d' IN group_carrier(special_linear_group r)
        ==> group_mul(special_linear_group r)
              (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
            ring_mat2 (ring_add r (ring_mul r a a') (ring_mul r b c'))
                      (ring_add r (ring_mul r a b') (ring_mul r b d'))
                      (ring_add r (ring_mul r c a') (ring_mul r d c'))
                      (ring_add r (ring_mul r c b') (ring_mul r d d')))`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_INV_MAT2_DET_1]);;

let IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2 = prove
 (`!(r:A ring) j a b c d.
        ring_mat2 a b c d IN ring_principal_congruence_subgroup r j <=>
        ring_mat2 a b c d IN group_carrier(special_linear_group r) /\
        ring_sub r a (ring_1 r) IN j /\ b IN j /\ c IN j /\
        ring_sub r d (ring_1 r) IN j`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP; DIMINDEX_2] THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  ASM_CASES_TAC `(b:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO]);;

let IN_RING_CONGRUENCE_SUBGROUP_0_MAT2 = prove
 (`!(r:A ring) j a b c d.
        ring_mat2 a b c d IN ring_congruence_subgroup_0 r j <=>
        ring_mat2 a b c d IN group_carrier(special_linear_group r) /\
        c IN j`,
  REWRITE_TAC[IN_RING_CONGRUENCE_SUBGROUP_0; RING_MAT2_COMPONENT]);;

let RING_CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!(r:A ring) j.
        ring_principal_congruence_subgroup r j SUBSET
        ring_congruence_subgroup_0 r j`,
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
              IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_RING_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  SIMP_TAC[]);;

let RING_CONGRUENCE_SUBGROUP_0 = prove
 (`!(r:A ring) j. ring_ideal r j ==> ring_congruence_subgroup_0 r j subgroup_of
special_linear_group r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_RING_CONGRUENCE_SUBGROUP_0] THEN SIMP_TAC[];
    REWRITE_TAC[CONJUNCT1 SPECIAL_LINEAR_GROUP_MAT2;
                IN_RING_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN
    REWRITE_TAC[GSYM RING_MATRIX_1_MAT2; IN_SPECIAL_LINEAR_GROUP_1];
    REWRITE_TAC[FORALL_RING_MAT2; IN_RING_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_INV) THEN
    ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_MAT2;
                 IN_RING_CONGRUENCE_SUBGROUP_0_MAT2; IN_RING_IDEAL_NEG];
    REWRITE_TAC[FORALL_RING_MAT2; IN_RING_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:A`; `b:A`; `c:A`; `d:A`; `a':A`; `b':A`; `c':A`; `d':A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`special_linear_group (r:A ring):(A^2^2)group`;
      `ring_mat2 a b c d:A^2^2`; `ring_mat2 a' b' c' d':A^2^2`]
     GROUP_MUL) THEN
    ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_MAT2;
                 IN_RING_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL; MATCH_MP_TAC IN_RING_IDEAL_LMUL] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over the integers, with j = (n), these are the congruence subgroups       *)
(* Gamma_0(n) and Gamma(n) of SL_2(Z) of Library/matrix_groups.ml.           *)
(* ------------------------------------------------------------------------- *)

let RING_CONGRUENCE_SUBGROUP_0_INTEGER = prove
 (`!n. ring_congruence_subgroup_0 integer_ring
        (ideal_generated integer_ring {&n:int}) = congruence_subgroup_0 n`,
  GEN_TAC THEN
  REWRITE_TAC[ring_congruence_subgroup_0; congruence_subgroup_0] THEN
  SIMP_TAC[IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV; IN_ELIM_THM;
           INTEGER_RING_DIVIDES]);;

let RING_PRINCIPAL_CONGRUENCE_SUBGROUP_INTEGER = prove
 (`!n. (ring_principal_congruence_subgroup integer_ring
        (ideal_generated integer_ring {&n:int}):(int^2^2)->bool) =
       principal_congruence_subgroup n`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_RING_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              ring_principal_congruence_subgroup; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; DIMINDEX_2] THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2] THEN
  SIMP_TAC[IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV; IN_ELIM_THM;
           INTEGER_RING_DIVIDES; INTEGER_RING_SUB] THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_SUB_RZERO] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The elementary matrices of SL_2(r): the unipotent matrices [1 x; 0 1]     *)
(* and [1 0; x 1] for x in r, and the diagonal matrices [u 0; 0 1/u] for a   *)
(* unit u. Their products and inverses.                                      *)
(* ------------------------------------------------------------------------- *)

let IN_SPECIAL_LINEAR_GROUP_MAT2_UNIPOTENT = prove
 (`(!(r:A ring) x.
        ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r) IN
        group_carrier(special_linear_group r) <=> x IN ring_carrier r) /\
   (!(r:A ring) x.
        ring_mat2 (ring_1 r) (ring_0 r) x (ring_1 r) IN
        group_carrier(special_linear_group r) <=> x IN ring_carrier r)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER;
              IN_SPECIAL_LINEAR_GROUP_MAT2_LOWER; RING_UNIT_1; RING_INV_1]);;

let IN_SPECIAL_LINEAR_GROUP_MAT2_DIAGONAL = prove
 (`!(r:A ring) u.
        ring_mat2 u (ring_0 r) (ring_0 r) (ring_inv r u) IN
        group_carrier(special_linear_group r) <=> ring_unit r u`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER; RING_0]);;

let RING_MAT2_UNIPOTENT_MUL = prove
 (`(!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
              (ring_mat2 (ring_1 r) y (ring_0 r) (ring_1 r)) =
            ring_mat2 (ring_1 r) (ring_add r x y) (ring_0 r) (ring_1 r)) /\
   (!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_0 r) x (ring_1 r))
              (ring_mat2 (ring_1 r) (ring_0 r) y (ring_1 r)) =
            ring_mat2 (ring_1 r) (ring_0 r) (ring_add r x y) (ring_1 r))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MAT2_UNIPOTENT_INV = prove
 (`(!(r:A ring) x.
        x IN ring_carrier r
        ==> ring_matrix_inv r
              (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r)) =
            ring_mat2 (ring_1 r) (ring_neg r x) (ring_0 r) (ring_1 r)) /\
   (!(r:A ring) x.
        x IN ring_carrier r
        ==> ring_matrix_inv r
              (ring_mat2 (ring_1 r) (ring_0 r) x (ring_1 r)) =
            ring_mat2 (ring_1 r) (ring_0 r) (ring_neg r x) (ring_1 r))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_0; RING_1; RING_MUL_LID;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0]);;

let RING_MAT2_DIAGONAL_INV = prove
 (`!(r:A ring) u.
        ring_unit r u
        ==> ring_matrix_inv r
              (ring_mat2 u (ring_0 r) (ring_0 r) (ring_inv r u)) =
            ring_mat2 (ring_inv r u) (ring_0 r) (ring_0 r) u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_0; RING_1; RING_INV;
               RING_MUL_RINV; RING_MUL_LZERO; RING_SUB_RZERO; RING_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation of the unipotent matrices by a diagonal matrix, Whitehead's   *)
(* identity [u 0; 0 1/u] = [1 0; 1/u - 1 1] [1 1; 0 1] [1 0; u - 1 1]        *)
(* [1 -1/u; 0 1], the upper unipotent matrices as conjugates of the lower    *)
(* ones by the Weyl element [0 -1; 1 0], the products of a matrix with       *)
(* [1 0; u 1], and two elements of SL_2(r) with the same first row: they     *)
(* differ by a lower unipotent factor on the left. (For the products with    *)
(* [1 u; 0 1] and with diagonal matrices, the lower unipotent matrices as    *)
(* conjugates of the upper ones and the form [1 0; c/a 1] [a 0; 0 1/a]       *)
(* [1 b/a; 0 1] of an element with a unit entry a see RING_MATRIX_MUL_MAT2_  *)
(* UNIPOTENT, RING_MATRIX_MUL_MAT2_DIAGONAL, RING_MAT2_LOWER_UNIPOTENT_WEYL  *)
(* and SPECIAL_LINEAR_GROUP_MAT2_LDU in Library/matrix_groups.ml.)           *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_DIAGONAL_CONJUGATE_UNIPOTENT = prove
 (`(!(r:A ring) u x.
        ring_unit r u /\ x IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 u (ring_0 r) (ring_0 r) (ring_inv r u))
              (ring_matrix_mul r
                (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                (ring_mat2 (ring_inv r u) (ring_0 r) (ring_0 r) u)) =
            ring_mat2 (ring_1 r) (ring_mul r (ring_mul r u u) x)
                      (ring_0 r) (ring_1 r)) /\
   (!(r:A ring) u x.
        ring_unit r u /\ x IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_inv r u) (ring_0 r) (ring_0 r) u)
              (ring_matrix_mul r
                (ring_mat2 (ring_1 r) (ring_0 r) x (ring_1 r))
                (ring_mat2 u (ring_0 r) (ring_0 r) (ring_inv r u))) =
            ring_mat2 (ring_1 r) (ring_0 r)
                      (ring_mul r (ring_mul r u u) x) (ring_1 r)) /\
   (!(r:A ring) u x.
        ring_unit r u /\ x IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_inv r u) (ring_0 r) (ring_0 r) u)
              (ring_matrix_mul r
                (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                (ring_mat2 u (ring_0 r) (ring_0 r) (ring_inv r u))) =
            ring_mat2 (ring_1 r)
                      (ring_mul r (ring_mul r (ring_inv r u) (ring_inv r u)) x)
                      (ring_0 r) (ring_1 r)) /\
   (!(r:A ring) u x.
        ring_unit r u /\ x IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 u (ring_0 r) (ring_0 r) (ring_inv r u))
              (ring_matrix_mul r
                (ring_mat2 (ring_1 r) (ring_0 r) x (ring_1 r))
                (ring_mat2 (ring_inv r u) (ring_0 r) (ring_0 r) u)) =
            ring_mat2 (ring_1 r) (ring_0 r)
                      (ring_mul r (ring_mul r (ring_inv r u) (ring_inv r u)) x)
                      (ring_1 r))`,
  REPEAT CONJ_TAC THEN
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
   SUBGOAL_THEN
    `ring_inv r u IN ring_carrier r /\
     ring_mul r u (ring_inv r u):A = ring_1 r`
   MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
   SPEC_TAC(`ring_inv r u:A`,`e:A`) THEN GEN_TAC THEN STRIP_TAC THEN
   ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
                RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
                RING_ADD_LZERO; RING_ADD_RZERO] THEN
   REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
   RING_TAC THEN ASM_REWRITE_TAC[]));;

let RING_MAT2_DIAGONAL_WHITEHEAD = prove
 (`!(r:A ring) u.
        ring_unit r u
        ==> ring_mat2 u (ring_0 r) (ring_0 r) (ring_inv r u) =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_0 r)
                         (ring_sub r (ring_inv r u) (ring_1 r)) (ring_1 r))
              (ring_matrix_mul r
                (ring_mat2 (ring_1 r) (ring_1 r) (ring_0 r) (ring_1 r))
                (ring_matrix_mul r
                  (ring_mat2 (ring_1 r) (ring_0 r)
                             (ring_sub r u (ring_1 r)) (ring_1 r))
                  (ring_mat2 (ring_1 r) (ring_neg r (ring_inv r u))
                             (ring_0 r) (ring_1 r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_inv r u IN ring_carrier r /\
    ring_mul r u (ring_inv r u):A = ring_1 r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv r u:A`,`e:A`) THEN GEN_TAC THEN STRIP_TAC THEN
  ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 8)
   [RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_SUB;
    RING_MUL; RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO;
    RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MAT2_UPPER_UNIPOTENT_WEYL = prove
 (`!(r:A ring) x.
        x IN ring_carrier r
        ==> ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r) =
            ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_neg r (ring_1 r))
                         (ring_1 r) (ring_0 r))
              (ring_matrix_mul r
                 (ring_mat2 (ring_1 r) (ring_0 r) (ring_neg r x) (ring_1 r))
                 (ring_mat2 (ring_0 r) (ring_1 r)
                            (ring_neg r (ring_1 r)) (ring_0 r)))`,
  REPEAT STRIP_TAC THEN
  ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 8)
   [RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL; RING_ADD;
    RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
    RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_MUL_MAT2_LOWER_UNIPOTENT = prove
 (`(!r u a b c d:A.
        u IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 (ring_1 r) (ring_0 r) u (ring_1 r))
                              (ring_mat2 a b c d) =
            ring_mat2 a b (ring_add r (ring_mul r u a) c)
                          (ring_add r (ring_mul r u b) d)) /\
   (!r u a b c d:A.
        u IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a b c d)
                              (ring_mat2 (ring_1 r) (ring_0 r) u (ring_1 r)) =
            ring_mat2 (ring_add r a (ring_mul r b u)) b
                      (ring_add r c (ring_mul r d u)) d)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ; RING_MUL;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO]);;

let SPECIAL_LINEAR_GROUP_MAT2_FIRST_ROW = prove
 (`!(r:A ring) a b c d c' d'.
        ring_mat2 a b c d IN group_carrier(special_linear_group r) /\
        ring_mat2 a b c' d' IN group_carrier(special_linear_group r)
        ==> ring_mat2 a b c' d' =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_0 r)
                 (ring_sub r (ring_mul r c' d) (ring_mul r d' c)) (ring_1 r))
              (ring_mat2 a b c d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_LOWER_UNIPOTENT; RING_SUB; RING_MUL] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MAT2_UNIPOTENT_IN_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!(r:A ring) j x.
        ring_ideal r j /\ x IN j
        ==> ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r) IN
            ring_principal_congruence_subgroup r j /\
            ring_mat2 (ring_1 r) (ring_0 r) x (ring_1 r) IN
            ring_principal_congruence_subgroup r j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_SPECIAL_LINEAR_GROUP_MAT2_UNIPOTENT] THEN
  ASM_SIMP_TAC[RING_1; RING_SUB_REFL; IN_RING_IDEAL_0]);;

(* ------------------------------------------------------------------------- *)
(* Subrings of the reals: subring_generated real_ring s has the operations   *)
(* of the reals and contains the integers; its units are the nonzero         *)
(* elements whose inverses lie in it; real_of_int is a ring monomorphism     *)
(* from the integers into it, so ring_matrix_map real_of_int embeds SL_N(Z)  *)
(* in its SL_N.                                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_SUBRING_GENERATED_CLAUSES = prove
 (`(!s. ring_0 (subring_generated real_ring s) = &0) /\
   (!s. ring_1 (subring_generated real_ring s) = &1) /\
   (!s. ring_neg (subring_generated real_ring s) = ( -- )) /\
   (!s. ring_add (subring_generated real_ring s) = ( + )) /\
   (!s. ring_mul (subring_generated real_ring s) = ( * )) /\
   (!s. ring_sub (subring_generated real_ring s) = (-)) /\
   (!s. ring_pow (subring_generated real_ring s) = (pow)) /\
   (!s. ring_of_num (subring_generated real_ring s) = real_of_num) /\
   (!s. ring_of_int (subring_generated real_ring s) = real_of_int)`,
  REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              RING_OF_INT_SUBRING_GENERATED; REAL_RING_CLAUSES;
              REAL_RING_SUB; REAL_RING_POW; REAL_RING_OF_NUM;
              REAL_RING_OF_INT]);;

let REAL_SUBRING_GENERATED_CLOSED = prove
 (`!s. &0 IN ring_carrier(subring_generated real_ring s) /\
       &1 IN ring_carrier(subring_generated real_ring s) /\
       (!n. &n IN ring_carrier(subring_generated real_ring s)) /\
       (!a. real_of_int a IN ring_carrier(subring_generated real_ring s)) /\
       (!x. x IN ring_carrier(subring_generated real_ring s)
            ==> --x IN ring_carrier(subring_generated real_ring s)) /\
       (!x y. x IN ring_carrier(subring_generated real_ring s) /\
              y IN ring_carrier(subring_generated real_ring s)
              ==> x + y IN ring_carrier(subring_generated real_ring s)) /\
       (!x y. x IN ring_carrier(subring_generated real_ring s) /\
              y IN ring_carrier(subring_generated real_ring s)
              ==> x - y IN ring_carrier(subring_generated real_ring s)) /\
       (!x y. x IN ring_carrier(subring_generated real_ring s) /\
              y IN ring_carrier(subring_generated real_ring s)
              ==> x * y IN ring_carrier(subring_generated real_ring s)) /\
       (!x n. x IN ring_carrier(subring_generated real_ring s)
              ==> x pow n IN ring_carrier(subring_generated real_ring s))`,
  GEN_TAC THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPEC `subring_generated real_ring (s:real->bool)` th))
   [RING_0; RING_1; RING_OF_NUM; RING_OF_INT; RING_NEG; RING_ADD; RING_SUB;
    RING_MUL; RING_POW] THEN
  REWRITE_TAC[REAL_SUBRING_GENERATED_CLAUSES] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let REAL_SUBRING_GENERATED_UNIT = prove
 (`!s x. ring_unit (subring_generated real_ring s) x <=>
         ~(x = &0) /\
         x IN ring_carrier(subring_generated real_ring s) /\
         inv x IN ring_carrier(subring_generated real_ring s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_unit; REAL_SUBRING_GENERATED_CLAUSES] THEN
  ASM_CASES_TAC `x IN ring_carrier(subring_generated real_ring s)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_MUL_RINV_UNIQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[REAL_MUL_LZERO] THEN REAL_ARITH_TAC;
    STRIP_TAC THEN EXISTS_TAC `inv x:real` THEN
    ASM_SIMP_TAC[REAL_MUL_RINV]]);;

let REAL_SUBRING_GENERATED_INV = prove
 (`!s x. ring_unit (subring_generated real_ring s) x
         ==> ring_inv (subring_generated real_ring s) x = inv x`,
  SIMP_TAC[RING_INV_SUBRING_GENERATED_GEN; REAL_RING_INV]);;

let RING_HOMOMORPHISM_REAL_OF_INT_SUBRING_GENERATED = prove
 (`!s. ring_homomorphism(integer_ring,subring_generated real_ring s)
                        real_of_int`,
  GEN_TAC THEN
  MP_TAC(ISPEC `subring_generated real_ring (s:real->bool)`
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  REWRITE_TAC[REAL_SUBRING_GENERATED_CLAUSES]);;

let RING_MONOMORPHISM_REAL_OF_INT_SUBRING_GENERATED = prove
 (`!s. ring_monomorphism(integer_ring,subring_generated real_ring s)
                         real_of_int`,
  REWRITE_TAC[ring_monomorphism;
              RING_HOMOMORPHISM_REAL_OF_INT_SUBRING_GENERATED] THEN
  SIMP_TAC[GSYM int_eq]);;

let GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP_REAL_OF_INT = prove
 (`!s. group_homomorphism
         (special_linear_group integer_ring:(int^N^N)group,
          special_linear_group (subring_generated real_ring s))
         (ring_matrix_map real_of_int)`,
  GEN_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_REAL_OF_INT_SUBRING_GENERATED]);;

let GROUP_MONOMORPHISM_SPECIAL_LINEAR_GROUP_REAL_OF_INT = prove
 (`!s. group_monomorphism
         (special_linear_group integer_ring:(int^N^N)group,
          special_linear_group (subring_generated real_ring s))
         (ring_matrix_map real_of_int)`,
  GEN_TAC THEN
  REWRITE_TAC[group_monomorphism;
              GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP_REAL_OF_INT] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`x:int^N^N`; `y:int^N^N`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `subring_generated real_ring (s:real->bool)`;
    `real_of_int`; `x:int^N^N`; `y:int^N^N`] RING_MATRIX_MAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_REAL_OF_INT_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The ring Z[1/q] = subring_generated real_ring {inv(&q)}. For q nonzero    *)
(* its elements are the a / q^n with a an integer: these form a subring of   *)
(* the reals that contains 1/q, and every subring that contains 1/q          *)
(* contains them. The elements q and 1/q are units.                          *)
(* ------------------------------------------------------------------------- *)

let IN_INTEGER_INV_SUBRING = prove
 (`!q. inv(&q:real) IN
       ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
       (!x n. x IN ring_carrier(subring_generated real_ring {inv(&q:real)})
              ==> x / &q pow n IN
                  ring_carrier(subring_generated real_ring {inv(&q:real)}))`,
  GEN_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[REAL_RING_CLAUSES; SUBSET_UNIV; IN_SING];
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[real_div; GSYM REAL_POW_INV] THEN
    ASM_SIMP_TAC[REAL_SUBRING_GENERATED_CLOSED]]);;

let INTEGER_INV_SUBRING_CARRIER = prove
 (`!q. ~(q = 0) ==> ring_carrier (subring_generated real_ring {inv(&q:real)}) =
{x | ?a n. x = real_of_int a / &q pow n}`,
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    REWRITE_TAC[SING_SUBSET; subring_of; REAL_RING_CLAUSES; SUBSET_UNIV;
                IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`; `1`] THEN
      REWRITE_TAC[int_of_num_th; REAL_POW_1; real_div; REAL_MUL_LID];
      MAP_EVERY EXISTS_TAC [`&0:int`; `0`] THEN
      REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1];
      MAP_EVERY EXISTS_TAC [`&1:int`; `0`] THEN
      REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1];
      X_GEN_TAC `x:real` THEN DISCH_THEN(X_CHOOSE_THEN `a:int`
       (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`--(a:int)`; `m:num`] THEN
      REWRITE_TAC[int_neg_th; real_div; REAL_MUL_LNEG];
      MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `m:num` SUBST1_TAC))
       (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `n:num` SUBST1_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`(a:int) * &q pow n + b * &q pow m`; `m + n:num`] THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th;
                  REAL_POW_ADD] THEN
      MATCH_MP_TAC(REAL_FIELD
       `~(p:real = &0) /\ ~(p' = &0)
        ==> x / p + y / p' = (x * p' + y * p) / (p * p')`) THEN
      ASM_SIMP_TAC[REAL_POW_NZ; REAL_OF_NUM_EQ];
      MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `m:num` SUBST1_TAC))
       (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `n:num` SUBST1_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`(a:int) * b`; `m + n:num`] THEN
      REWRITE_TAC[int_mul_th; REAL_POW_ADD; real_div; REAL_INV_MUL;
                  REAL_MUL_AC]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `a:int`; `n:num`] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[IN_INTEGER_INV_SUBRING; REAL_SUBRING_GENERATED_CLOSED]]);;

let INTEGER_INV_SUBRING_UNIT_NUM = prove
 (`!q. ~(q = 0)
       ==> ring_unit (subring_generated real_ring {inv(&q:real)}) (&q) /\
           ring_unit (subring_generated real_ring {inv(&q:real)})
                     (inv(&q)) /\
           ring_inv (subring_generated real_ring {inv(&q:real)}) (&q) =
           inv(&q) /\
           ring_inv (subring_generated real_ring {inv(&q:real)}) (inv(&q)) =
           &q`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q) /\ (p /\ q ==> r /\ s) ==> p /\ q /\ r /\ s`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_SUBRING_GENERATED_UNIT; REAL_INV_INV; REAL_INV_EQ_0;
                REAL_SUBRING_GENERATED_CLOSED; IN_INTEGER_INV_SUBRING] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
    SIMP_TAC[REAL_SUBRING_GENERATED_INV; REAL_INV_INV]]);;

let INTEGER_INV_SUBRING_UNIT_POW = prove
 (`!q k. ~(q = 0)
         ==> ring_unit (subring_generated real_ring {inv(&q:real)})
                       (&q pow k) /\
             ring_unit (subring_generated real_ring {inv(&q:real)})
                       (inv(&q pow k)) /\
             ring_inv (subring_generated real_ring {inv(&q:real)})
                      (&q pow k) = inv(&q pow k) /\
             ring_inv (subring_generated real_ring {inv(&q:real)})
                      (inv(&q pow k)) = &q pow k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q) /\ (p /\ q ==> r /\ s) ==> p /\ q /\ r /\ s`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_SUBRING_GENERATED_UNIT; REAL_INV_INV; REAL_INV_EQ_0] THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_OF_NUM_EQ; GSYM REAL_POW_INV;
                 REAL_SUBRING_GENERATED_CLOSED; IN_INTEGER_INV_SUBRING];
    SIMP_TAC[REAL_SUBRING_GENERATED_INV; REAL_INV_INV]]);;

(* ------------------------------------------------------------------------- *)
(* For a prime q every nonzero element of Z[1/q] is a q^k or a / q^k with a  *)
(* an integer prime to q: a nonzero integer is a power of q times an integer *)
(* prime to q.                                                               *)
(* ------------------------------------------------------------------------- *)

let INT_PRIME_POWER_FACTOR = prove
 (`!p (a:int). prime p /\ ~(a = &0)
               ==> ?k b. a = &p pow k * b /\ coprime(b,&p)`,
  GEN_TAC THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> ?k m. n = p EXP k * m /\ coprime(m,p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXISTS_TAC `index p n` THEN
    MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    ASM_MESON_TAC[PRIME_1; COPRIME_SYM; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_INT_CASES; INT_NEG_EQ_0; INT_OF_NUM_EQ] THEN
  CONJ_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`k:num`; `&m:int`] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW;
                    GSYM num_coprime];
    MAP_EVERY EXISTS_TAC [`k:num`; `-- &m:int`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; INT_MUL_RNEG] THEN
    MATCH_MP_TAC(INTEGER_RULE `coprime(a:int,b) ==> coprime(--a,b)`) THEN
    ASM_REWRITE_TAC[GSYM num_coprime]]);;

let INTEGER_INV_SUBRING_PRIME_POWER_FACTOR = prove
 (`!q x. prime q /\
         x IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
         ~(x = &0)
         ==> ?a k. coprime(a,&q) /\
                   (x = real_of_int a * &q pow k \/
                    x = real_of_int a / &q pow k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  UNDISCH_TAC
   `x IN ring_carrier(subring_generated real_ring {inv(&q:real)})` THEN
  ASM_SIMP_TAC[INTEGER_INV_SUBRING_CARRIER; IN_ELIM_THM;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `n:num`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_CASES_TAC `b:int = &0` THENL
   [UNDISCH_TAC `~(real_of_int b / &q pow n = &0)` THEN
    ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `b:int`] INT_PRIME_POWER_FACTOR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `c:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`c:int`; `if n <= m then m - n else n - m`] THEN
  ASM_REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL [DISJ1_TAC; DISJ2_TAC] THEN
  MP_TAC(SPECL [`&q:real`; `m:num`; `n:num`] REAL_DIV_POW2) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ; real_div] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* So for a prime q the units of Z[1/q] are the q^k, the 1 / q^k and their   *)
(* negatives: if a q^k or a / q^k, with a prime to q, has the inverse        *)
(* b / q^n then a divides a power of q, so that a is 1 or -1.                *)
(* ------------------------------------------------------------------------- *)

let INTEGER_INV_SUBRING_UNIT = prove
 (`!q x. prime q
         ==> (ring_unit (subring_generated real_ring {inv(&q:real)}) x <=>
              ?k. x = &q pow k \/ x = --(&q pow k) \/
                  x = inv(&q pow k) \/ x = --(inv(&q pow k)))`,
  let lemma = prove
   (`!q (a:int) c j.
        coprime(a,&q) /\ a * c = &q pow j ==> a = &1 \/ a = -- &1`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_DIVIDES_ONE] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p c:int. coprime(a,p) /\ a * c = p ==> a divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`(&q:int) pow j`; `c:int`] THEN
    ASM_REWRITE_TAC[INT_COPRIME_RPOW]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `k:num`
     (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[REAL_SUBRING_GENERATED_UNIT; REAL_INV_NEG; REAL_INV_INV;
                REAL_NEG_EQ_0; REAL_INV_EQ_0] THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_OF_NUM_EQ; GSYM REAL_POW_INV;
                 REAL_SUBRING_GENERATED_CLOSED; IN_INTEGER_INV_SUBRING]] THEN
  REWRITE_TAC[REAL_SUBRING_GENERATED_UNIT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `x:real`]
    INTEGER_INV_SUBRING_PRIME_POWER_FACTOR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `k:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  UNDISCH_TAC
   `inv x IN ring_carrier(subring_generated real_ring {inv(&q:real)})` THEN
  ASM_SIMP_TAC[INTEGER_INV_SUBRING_CARRIER; IN_ELIM_THM;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `n:num`] THEN DISCH_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN `(a:int) * (&q pow k * b) = &q pow n` ASSUME_TAC THENL
     [REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
      MATCH_MP_TAC(REAL_FIELD
       `~(a * p = &0) /\ ~(p':real = &0) /\ inv(a * p) = b / p'
        ==> a * p * b = p'`) THEN
      ASM_SIMP_TAC[REAL_POW_NZ; REAL_OF_NUM_EQ];
      MP_TAC(SPECL [`q:num`; `a:int`; `&q pow k * (b:int)`; `n:num`]
        lemma)];
    SUBGOAL_THEN `(a:int) * b = &q pow (k + n)` ASSUME_TAC THENL
     [REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th;
                  REAL_POW_ADD] THEN
      MATCH_MP_TAC(REAL_FIELD
       `~(p:real = &0) /\ ~(p' = &0) /\ ~(a / p = &0) /\
        inv(a / p) = b / p'
        ==> a * b = p * p'`) THEN
      ASM_SIMP_TAC[REAL_POW_NZ; REAL_OF_NUM_EQ];
      MP_TAC(SPECL [`q:num`; `a:int`; `b:int`; `k + n:num`] lemma)]] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  EXISTS_TAC `k:num` THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; real_div; REAL_MUL_LID;
              REAL_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* The ideal n Z[1/q]. For n prime to q an integer lies in it iff n divides  *)
(* the integer (clear the denominator: n (b / q^k) = x gives n b = x q^k),   *)
(* and every element of Z[1/q] is congruent to an integer modulo it (if u is *)
(* an inverse of q modulo n then b / q^k is congruent to b u^k).             *)
(* ------------------------------------------------------------------------- *)

let INTEGER_INV_SUBRING_IDEAL = prove
 (`!q n. ideal_generated (subring_generated real_ring {inv(&q:real)})
                         {&n:real} =
         {&n * y | y | y IN ring_carrier
                            (subring_generated real_ring {inv(&q:real)})}`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[IDEAL_GENERATED_SING_ALT; REAL_SUBRING_GENERATED_CLOSED;
           REAL_SUBRING_GENERATED_CLAUSES]);;

let IN_INTEGER_INV_SUBRING_IDEAL = prove
 (`!q n x. x IN ideal_generated (subring_generated real_ring {inv(&q:real)})
                                {&n:real} <=>
           ?y. y IN ring_carrier(subring_generated real_ring {inv(&q:real)}) /\
               x = &n * y`,
  REWRITE_TAC[INTEGER_INV_SUBRING_IDEAL; IN_ELIM_THM]);;

let INTEGER_INV_SUBRING_IDEAL_CLOSED = prove
 (`!q n. &0 IN ideal_generated
                (subring_generated real_ring {inv(&q:real)}) {&n:real} /\
         (!x. x IN ideal_generated
                    (subring_generated real_ring {inv(&q:real)}) {&n:real}
              ==> --x IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)})
                      {&n:real}) /\
         (!x y. x IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)}) {&n:real} /\
                y IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)}) {&n:real}
                ==> x + y IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)})
                      {&n:real}) /\
         (!x y. x IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)}) {&n:real} /\
                y IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)}) {&n:real}
                ==> x - y IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)})
                      {&n:real}) /\
         (!x y. x IN ring_carrier
                      (subring_generated real_ring {inv(&q:real)}) /\
                y IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)}) {&n:real}
                ==> x * y IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)})
                      {&n:real}) /\
         (!x y. x IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)}) {&n:real} /\
                y IN ring_carrier
                      (subring_generated real_ring {inv(&q:real)})
                ==> x * y IN ideal_generated
                      (subring_generated real_ring {inv(&q:real)})
                      {&n:real})`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
   [`subring_generated real_ring {inv(&q:real)}`;
    `ideal_generated (subring_generated real_ring {inv(&q:real)})
                     {&n:real}`] th))
   [IN_RING_IDEAL_0; IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD; IN_RING_IDEAL_SUB;
    IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL] THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; REAL_SUBRING_GENERATED_CLAUSES] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let INTEGER_INV_SUBRING_IDEAL_DIVIDES = prove
 (`!q n a. (&n:int) divides a
           ==> real_of_int a IN
               ideal_generated
                (subring_generated real_ring {inv(&q:real)}) {&n:real}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_divides; IN_INTEGER_INV_SUBRING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
  EXISTS_TAC `real_of_int k` THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; REAL_SUBRING_GENERATED_CLOSED]);;

let INTEGER_INV_SUBRING_IDEAL_INTEGER = prove
 (`!q n x. ~(q = 0) /\ coprime(n,q) ==> (real_of_int x IN ideal_generated
(subring_generated real_ring {inv(&q:real)}) {&n:real} <=> (&n:int) divides
x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_INTEGER_INV_SUBRING_IDEAL] THEN
  EQ_TAC THENL
   [ASM_SIMP_TAC[INTEGER_INV_SUBRING_CARRIER; IN_ELIM_THM] THEN
    REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`y:real`; `b:int`; `k:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x * &q pow k = &n * (b:int)` MP_TAC THENL
     [REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      MATCH_MP_TAC(REAL_FIELD
       `~(p:real = &0) ==> (m * y / p) * p = m * y`) THEN
      ASM_SIMP_TAC[REAL_POW_NZ; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `coprime(n:int,p) ==> x * p = n * b ==> n divides x`) THEN
    REWRITE_TAC[INT_COPRIME_RPOW] THEN DISJ1_TAC THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
    EXISTS_TAC `real_of_int k` THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; REAL_SUBRING_GENERATED_CLOSED]]);;

let INTEGER_INV_SUBRING_IDEAL_LIFT = prove
 (`!q n x. ~(q = 0) /\ coprime(n,q) /\
           x IN ring_carrier(subring_generated real_ring {inv(&q:real)})
           ==> ?a. x - real_of_int a IN
                   ideal_generated
                    (subring_generated real_ring {inv(&q:real)}) {&n:real}`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[INTEGER_INV_SUBRING_CARRIER; IN_ELIM_THM;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `k:num`] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`&q:int`; `&1:int`; `&n:int`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    DISCH_THEN(X_CHOOSE_TAC `u:int`)] THEN
  MP_TAC(SPECL [`&n:int`; `k:num`; `&q * (u:int)`; `&1:int`]
    INT_CONG_POW) THEN
  ASM_REWRITE_TAC[INT_POW_ONE] THEN REWRITE_TAC[INT_CONG_TO_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  EXISTS_TAC `(b:int) * u pow k` THEN
  REWRITE_TAC[IN_INTEGER_INV_SUBRING_IDEAL] THEN
  EXISTS_TAC `real_of_int(--(b * m)) / &q pow k` THEN
  SIMP_TAC[IN_INTEGER_INV_SUBRING; REAL_SUBRING_GENERATED_CLOSED] THEN
  REWRITE_TAC[int_mul_th; int_neg_th; int_pow_th] THEN
  MATCH_MP_TAC(REAL_FIELD
   `~(p:real = &0) /\ p * w = &1 + m * n
    ==> b / p - b * w = n * (--(b * m) / p)`) THEN
  ASM_SIMP_TAC[REAL_POW_NZ; REAL_OF_NUM_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_eq]) THEN
  REWRITE_TAC[int_pow_th; int_mul_th; int_add_th; int_of_num_th;
              REAL_POW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo n. If j is an ideal of a ring r whose integers are the   *)
(* multiples of n, and every element of r is congruent to an integer modulo  *)
(* j, then there is a ring epimorphism from r onto integer_mod_ring n with   *)
(* kernel j that reduces the integers modulo n: the map a |-> a + j from     *)
(* the integers onto r/j and the reduction modulo n have the same kernel, so *)
(* the second factors through the first.                                     *)
(* ------------------------------------------------------------------------- *)

let RING_EPIMORPHISM_ONTO_INTEGER_MOD_RING_EXISTS = prove
 (`!(r:A ring) j n.
        ring_ideal r j /\
        (!a. ring_of_int r a IN j <=> &n divides a) /\
        (!x. x IN ring_carrier r
             ==> ?a. ring_sub r x (ring_of_int r a) IN j)
        ==> ?f. ring_epimorphism(r,integer_mod_ring n) f /\
                ring_kernel(r,integer_mod_ring n) f = j /\
                !a. f(ring_of_int r a) = a rem &n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_ring,quotient_ring (r:A ring) j)
                     (\a. ring_coset r j (ring_of_int r a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `r:A ring`; `quotient_ring (r:A ring) j`;
      `ring_of_int (r:A ring)`; `ring_coset (r:A ring) j`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                 RING_HOMOMORPHISM_RING_COSET; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `quotient_ring (r:A ring) j`; `integer_mod_ring n`;
    `\a. ring_coset (r:A ring) j (ring_of_int r a)`;
    `ring_of_int (integer_mod_ring n)`]
   RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  RING_EPIMORPHISM_ALT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; ring_image; SUBSET;
                   FORALL_IN_GSPEC; IN_IMAGE; INTEGER_RING; IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_OF_INT];
      REWRITE_TAC[RING_KERNEL_INTEGER_MOD_RING;
                  INTEGER_RING_IDEAL_GENERATED_SING] THEN
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM; INTEGER_RING;
                  IN_UNIV] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_INT]];
    REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_MOD_RING_OF_INT] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(A->bool)->int` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `\x:A. (h:(A->bool)->int)(ring_coset r j x)` THEN
  ASM_REWRITE_TAC[RING_EPIMORPHISM_ALT] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring (r:A ring) j`; `integer_mod_ring n`;
      `ring_coset (r:A ring) j`; `h:(A->bool)->int`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; o_DEF];
    REWRITE_TAC[SUBSET; ring_image; IN_IMAGE;
                INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_of_int (r:A ring) c` THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; INTEGER_MOD_RING] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier r` THENL
     [ASM_REWRITE_TAC[];
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
    SUBGOAL_THEN
     `ring_coset r j (x:A) = ring_coset r j (ring_of_int r a)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_COSET_EQ; RING_OF_INT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`] RING_COSET_EQ_IDEAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `ring_of_int (r:A ring) a`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INT; INT_REM_EQ_0] THEN CONV_TAC TAUT]);;

let INTEGER_INV_SUBRING_REDUCTION = prove
 (`!q n. ~(q = 0) /\ coprime(n,q)
         ==> ?f. ring_epimorphism
                  (subring_generated real_ring {inv(&q:real)},
                   integer_mod_ring n) f /\
                 ring_kernel
                  (subring_generated real_ring {inv(&q:real)},
                   integer_mod_ring n) f =
                 ideal_generated
                  (subring_generated real_ring {inv(&q:real)}) {&n:real} /\
                 !a. f(real_of_int a) = a rem &n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated real_ring {inv(&q:real)}`;
    `ideal_generated (subring_generated real_ring {inv(&q:real)})
                     {&n:real}`;
    `n:num`] RING_EPIMORPHISM_ONTO_INTEGER_MOD_RING_EXISTS) THEN
  REWRITE_TAC[REAL_SUBRING_GENERATED_CLAUSES; RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGER_INV_SUBRING_IDEAL_INTEGER] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGER_INV_SUBRING_IDEAL_LIFT THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* SL_2(Z[1/q]) and its congruence subgroups of level prime to q. SL_N(Z)    *)
(* goes into SL_N of a subring of the reals by ring_matrix_map real_of_int.  *)
(* An integral matrix lies in Gamma_0(N)[1/q] or Gamma(M)[1/q] iff it lies   *)
(* in Gamma_0(N) or Gamma(M).                                                *)
(* ------------------------------------------------------------------------- *)

let IN_SPECIAL_LINEAR_GROUP_REAL_OF_INT = prove
 (`!s (x:int^N^N).
        ring_matrix_map real_of_int x IN
        group_carrier(special_linear_group(subring_generated real_ring s)) <=>
        x IN group_carrier(special_linear_group integer_ring)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `subring_generated real_ring (s:real->bool)`;
    `real_of_int`; `x:int^N^N`] RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `subring_generated real_ring (s:real->bool)`;
    `real_of_int`; `x:int^N^N`] RING_MATRIX_MAP) THEN
  SUBGOAL_THEN `ring_matrix integer_ring (x:int^N^N)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_REAL_OF_INT_SUBRING_GENERATED] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[REAL_SUBRING_GENERATED_CLAUSES; INTEGER_RING; int_eq;
                  int_of_num_th]);;

let IN_SPECIAL_LINEAR_GROUP_REAL_OF_INT_MAT2 = prove
 (`!s a b c d.
        ring_mat2 (real_of_int a) (real_of_int b)
                  (real_of_int c) (real_of_int d) IN
        group_carrier(special_linear_group(subring_generated real_ring s)) <=>
        a * d - b * c = &1`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; REAL_SUBRING_GENERATED_CLOSED;
              REAL_SUBRING_GENERATED_CLAUSES] THEN
  REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_of_num_th]);;

let CONGRUENCE_SUBGROUP_0_INTEGER_INV_INTEGER = prove
 (`!q N x. ~(q = 0) /\ coprime(N,q) ==> (ring_matrix_map real_of_int x IN
(ring_congruence_subgroup_0 (subring_generated real_ring {inv(&q:real)})
(ideal_generated (subring_generated real_ring {inv(&q:real)}) {&N:real}))
<=> x IN congruence_subgroup_0 N)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_RING_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_SPECIAL_LINEAR_GROUP_REAL_OF_INT_MAT2] THEN
  ASM_SIMP_TAC[INTEGER_INV_SUBRING_IDEAL_INTEGER]);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_INTEGER_INV_INTEGER = prove
 (`!q M x. ~(q = 0) /\ coprime(M,q) ==> (ring_matrix_map real_of_int x IN
(ring_principal_congruence_subgroup (subring_generated real_ring
{inv(&q:real)}) (ideal_generated (subring_generated real_ring
{inv(&q:real)}) {&M:real}):real^2^2->bool) <=> x IN
principal_congruence_subgroup M)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2;
              IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_SPECIAL_LINEAR_GROUP_REAL_OF_INT_MAT2;
              REAL_SUBRING_GENERATED_CLAUSES] THEN
  SUBGOAL_THEN
   `real_of_int a - &1 = real_of_int(a - &1) /\
    real_of_int d - &1 = real_of_int(d - &1)`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[int_sub_th; int_of_num_th]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_INV_SUBRING_IDEAL_INTEGER] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Conjugation by [q 0; 0 1] takes [a b; c d] to [a b/q; q c d]. For a       *)
(* matrix in Gamma_0(N) INTER Gamma(M) the conjugate lies in SL_2(Z[1/q]),   *)
(* in Gamma_0(N)[1/q] and in Gamma(M)[1/q] (no coprimality is needed).       *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_INTEGER_INV_CONJUGATE = prove
 (`!q N M a b c d. ~(q = 0) /\ ring_mat2 a b c d IN congruence_subgroup_0 N /\
ring_mat2 a b c d IN principal_congruence_subgroup M ==> (ring_mat2
(real_of_int a) (real_of_int b / &q) (&q * real_of_int c) (real_of_int d))
IN (ring_congruence_subgroup_0 (subring_generated real_ring {inv(&q:real)})
(ideal_generated (subring_generated real_ring {inv(&q:real)}) {&N:real})) /\
(ring_mat2 (real_of_int a) (real_of_int b / &q) (&q * real_of_int c)
(real_of_int d)) IN (ring_principal_congruence_subgroup (subring_generated
real_ring {inv(&q:real)}) (ideal_generated (subring_generated real_ring
{inv(&q:real)}) {&M:real}):real^2^2->bool)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              INTEGER_RULE
               `!a n:int. (a == &1) (mod n) <=> n divides (a - &1)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (real_of_int a) (real_of_int b / &q) (&q * real_of_int c)
              (real_of_int d) IN
    group_carrier(special_linear_group
      (subring_generated real_ring {inv(&q:real)}))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2;
                REAL_SUBRING_GENERATED_CLAUSES] THEN
    SIMP_TAC[REAL_SUBRING_GENERATED_CLOSED; real_div;
             IN_INTEGER_INV_SUBRING] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_eq]) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
    SUBGOAL_THEN `~(&q:real = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_RING_CONGRUENCE_SUBGROUP_0_MAT2;
                  IN_RING_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
                  REAL_SUBRING_GENERATED_CLAUSES] THEN
  SUBGOAL_THEN
   `real_of_int a - &1 = real_of_int(a - &1) /\
    real_of_int d - &1 = real_of_int(d - &1)`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[int_sub_th; int_of_num_th]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_INV_SUBRING_IDEAL_CLOSED;
               INTEGER_INV_SUBRING_IDEAL_DIVIDES;
               REAL_SUBRING_GENERATED_CLOSED; IN_INTEGER_INV_SUBRING;
               real_div]);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo M for M prime to q: the ring epimorphism from Z[1/q]     *)
(* onto Z/M induces a homomorphism SL_2(Z[1/q]) -> SL_2(Z/M) whose kernel is *)
(* the principal congruence subgroup of level M; it is onto because already  *)
(* SL_2(Z) -> SL_2(Z/M) is, and on integral matrices it is the reduction.    *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_2_INTEGER_INV_REDUCTION = prove
 (`!q M. ~(q = 0) /\ ~(M = 0) /\ coprime(M,q) ==> ?f. group_epimorphism
((special_linear_group (subring_generated real_ring
{inv(&q:real)})),(special_linear_group (integer_mod_ring M):(int^2^2)group))
f /\ group_kernel ((special_linear_group (subring_generated real_ring
{inv(&q:real)})),(special_linear_group (integer_mod_ring M):(int^2^2)group))
f = (ring_principal_congruence_subgroup (subring_generated real_ring
{inv(&q:real)}) (ideal_generated (subring_generated real_ring
{inv(&q:real)}) {&M:real}):real^2^2->bool) /\ !x. x IN
group_carrier(special_linear_group integer_ring) ==> f (ring_matrix_map
real_of_int x) = ring_matrix_map (ring_of_int (integer_mod_ring M)) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`] INTEGER_INV_SUBRING_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_map (f:real->int):real^2^2->int^2^2` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_KERNEL_SPECIAL_LINEAR_GROUP_RING_MATRIX_MAP] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MATRIX_SPECIAL_LINEAR_GROUP; INTEGER_MOD_RING_OF_INT];
    DISCH_TAC] THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_ALT] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP] THEN
  MP_TAC(SPEC `M:num` GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_ALT; SUBSET; group_image; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:int^2^2` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_map real_of_int (x:int^2^2):real^2^2` THEN
  ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_REAL_OF_INT]);;

the_interface := congruence_subgroups_saved_interface;;
