(* ========================================================================= *)
(* Matrix lemmas for the Hecke operators, degeneracy maps and diamonds on    *)
(* the H^1 carriers: the level groups Gamma_H(M), their images under the     *)
(* conjugation maps conj_lower d and conj_upper l, explicit coset            *)
(* representatives, and the Fricke matrix.                                   *)
(*                                                                           *)
(* The operators are transfers along conj_lower and conj_upper between level *)
(* groups; an identity between two composites of them needs of the matrices  *)
(* (1) when a matrix lies in a level group or in an image of one,            *)
(* (2) that a conjugation map meets every left coset of such an image,       *)
(* (3) the preimage of an image under a conjugation map,                     *)
(* (4) that the conjugation maps commute and compose.                        *)
(* The lemmas of this file are these facts, each stated once.                *)
(*                                                                           *)
(*  COHCARRIER_CONJ_UPPER_CONJ_UPPER_COMM                                    *)
(*      conj_upper d and conj_upper l commute, on every matrix               *)
(*  COHCARRIER_IOTA_RANGE_MAT2                                               *)
(*      the matrices of the image K of Gamma_H'(M') under conj_lower d       *)
(*  COHCARRIER_CONJ_UPPER_MEETS_IOTA_RANGE_GEN                               *)
(*      conj_upper l (Gamma_H(M) INTER Gamma^0(l)) meets every left coset of *)
(*      K in Gamma_H(M) when l is prime to M' / (M d) and either prime to d  *)
(*      or a divisor of M                                                    *)
(*  COHCARRIER_HECKE_T_I_DEG_MATRICES, COHCARRIER_HECKE_LOWER_SYM_MATRICES   *)
(*      coset representatives of the upper and of the lower group at a prime *)
(*  cohcarrier_fricke_mat, cohcarrier_fricke_h1                              *)
(*      the Fricke matrix and the map it induces on functions                *)
(*                                                                           *)
(* Most of the lemmas stand as local lemmas in the proofs of                 *)
(* FLT/cohjdeghecke.ml, cohuqtop.ml, cohcornersq.ml, cohleveldiamond.ml      *)
(* and cohfricke.ml, or at top level in cohlowersym.ml, cohheckecomm.ml,     *)
(* cohdegtable.ml, cohuq.ml, cohdiamondcomm.ml, cohatkinlehnerexplicit.ml    *)
(* and cohcarriercomp.ml, with the same statements and proofs.               *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 67 theorems of this file are kept.  *)

let cohcarrier_matrices_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohlower.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_base.ml";;
type_invention_error := cohcarrier_matrices_saved_tie;;

let cohcarrier_matrices_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;
(* ------------------------------------------------------------------------- *)
(* Matrices of the lowered Hecke operator at q: with N A + q B = 1 the       *)
(* matrix [q B, -A; N, 1] of Gamma_H(N) conjugates Gamma_H(N) INTER          *)
(* Gamma_0(q N) to Gamma_H(N) INTER Gamma^0(q).                              *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_LOWER_SYM_MATRICES = prove
 (`!N q (H:int->bool) A B.
        ~(q = 0) /\ &q * B + &N * A = &1 /\
        H subgroup_of unit_group(integer_mod_ring N)
        ==> ring_mat2 (&q * B) (--A) (&N) (&1) IN cohcarrier_gamma_h N H /\
            ring_mat2 (&q) A (-- &N) B IN congruence_subgroup_0 N /\
            !x. x IN cohcarrier_gamma_h N H
                ==> (x IN congruence_subgroup_0 (q * N) <=>
                     group_mul (special_linear_group integer_ring)
                       (ring_mat2 (&q * B) (--A) (&N) (&1))
                       (group_mul (special_linear_group integer_ring) x
                         (group_inv (special_linear_group integer_ring)
                           (ring_mat2 (&q * B) (--A) (&N) (&1))))
                     IN cohcarrier_gamma0_upper q) /\
                    (x IN congruence_subgroup_0 (q * N)
                     ==> cohcarrier_conj_lower q x =
                         group_mul (special_linear_group integer_ring)
                          (ring_mat2 (&q) A (-- &N) B)
                          (group_mul (special_linear_group integer_ring)
                            (cohcarrier_conj_upper q
                              (group_mul (special_linear_group integer_ring)
                                (ring_mat2 (&q * B) (--A) (&N) (&1))
                                (group_mul (special_linear_group integer_ring)
                                  x
                                  (group_inv (special_linear_group
                                                integer_ring)
                                    (ring_mat2 (&q * B) (--A) (&N) (&1))))))
                            (group_inv (special_linear_group integer_ring)
                              (ring_mat2 (&q) A (-- &N) B))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(&q * B) * &1 - --A * &N = (&1:int) /\ &q * B - A * -- &N = (&1:int)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&q * B + &N * A = (&1:int)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 rem &N IN (H:int->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[subgroup_of]) THEN
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INT_DIVIDES_REFL; INT_DIVIDES_RNEG] THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring)
      (ring_mat2 (&q * B) (--A) (&N) (&1)) =
    ring_mat2 (&1) A (-- &N) (&q * B) /\
    group_inv (special_linear_group integer_ring)
      (ring_mat2 (&q) A (-- &N) B) =
    ring_mat2 B (--A) (&N) (&q)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; INT_NEG_NEG];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (ring_mat2 (&q * B) (--A) (&N) (&1))
       (group_mul (special_linear_group integer_ring) (ring_mat2 a b c d)
         (ring_mat2 (&1) A (-- &N) (&q * B))) =
      ring_mat2 (&q * B * a - A * c - &N * (&q * B * b - A * d))
                ((&q * B * a - A * c) * A + (&q * B * b - A * d) * &q * B)
                (&N * a + c - &N * (&N * b + d))
                ((&N * a + c) * A + (&N * b + d) * &q * B)`
    SUBST1_TAC THENL
     [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    MATCH_MP_TAC(TAUT `q /\ (p <=> r) ==> (p <=> q /\ r)`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
      UNDISCH_TAC `&q * B + &N * A = (&1:int)` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `(&N:int) divides c` THEN
      UNDISCH_TAC `&q * B + &N * A = (&1:int)` THEN
      SPEC_TAC(`&N:int`,`n:int`) THEN SPEC_TAC(`&q:int`,`p:int`) THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    MATCH_MP (INTEGER_RULE
      `!p n c:int. (p * n) divides c ==> p divides c`)) THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (ring_mat2 (&q * B) (--A) (&N) (&1))
     (group_mul (special_linear_group integer_ring)
       (ring_mat2 a b (&q * c') d)
       (ring_mat2 (&1) A (-- &N) (&q * B))) =
    ring_mat2 (&q * B * a - A * &q * c' - &N * (&q * B * b - A * d))
              (&q * (A * B * a - A * A * c' + &q * B * B * b - A * B * d))
              (&N * a + &q * c' - &N * (&N * b + d))
              ((&N * a + &q * c') * A + (&N * b + d) * &q * B)`
  SUBST1_TAC THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_MAT2; COHCARRIER_CONJ_UPPER_MAT2] THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN UNDISCH_TAC `&q * B + &N * A = (&1:int)` THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The conjugation maps conj_upper l [a, b; c, e] = [a, b / l; c l, e] and   *)
(* conj_lower d [a, b; c, e] = [a, b d; c / d, e]: they commute, compose and *)
(* multiply, and conj_lower d is a homomorphism on Gamma_0(d).               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CONJ_UPPER_CONJ_LOWER_COMM = prove
 (`!d l g. ~(d = 0) /\ ~(l = 0) /\ &l divides g$1$2 /\ &d divides g$2$1
           ==> cohcarrier_conj_upper l (cohcarrier_conj_lower d g) =
               cohcarrier_conj_lower d (cohcarrier_conj_upper l g)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COHCARRIER_CONJ_UPPER_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gm:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&d:int) divides c`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `bt:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&l:int) divides b`)) THEN
  ASM_SIMP_TAC[GSYM INT_MUL_ASSOC; INT_DIV_MUL; INT_OF_NUM_EQ;
               RING_MAT2_EQ]);;

let COHCARRIER_CONJ_LOWER_IN_GAMMA0_UPPER = prove
 (`!d l g. ~(d = 0) /\ coprime(l,d) /\ g IN congruence_subgroup_0 d
           ==> (cohcarrier_conj_lower d g IN cohcarrier_gamma0_upper l <=>
                g IN cohcarrier_gamma0_upper l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `g:int^2^2`] COHCARRIER_CONJ_LOWER_IN_SL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 d` THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
  UNDISCH_TAC `coprime(l:num,d)` THEN REWRITE_TAC[num_coprime] THEN
  SPEC_TAC(`(g:int^2^2)$1$2`,`b:int`) THEN
  SPEC_TAC(`&d:int`,`dd:int`) THEN SPEC_TAC(`&l:int`,`ll:int`) THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_CONJ_UPPER_CONJ_LOWER_MUL = prove
 (`!d' q g. ~(d' = 0) /\ ~(q = 0) /\ &(d' * q) divides g$2$1
            ==> cohcarrier_conj_upper q (cohcarrier_conj_lower (d' * q) g) =
                cohcarrier_conj_lower d' g`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COHCARRIER_CONJ_UPPER_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `x:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `(b * &(d' * q)) div &q = b * &d'` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_MUL_ASSOC] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&(d' * q) * t) div &(d' * q) = t` SUBST1_TAC THENL
   [ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(&(d' * q) * t) div &d' = &q * t` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN INT_ARITH_TAC);;

let COHCARRIER_CONJ_LOWER_CONJ_LOWER_MUL = prove
 (`!d q g. ~(d = 0) /\ ~(q = 0) /\ &(d * q) divides g$2$1
           ==> cohcarrier_conj_lower q (cohcarrier_conj_lower d g) =
               cohcarrier_conj_lower (d * q) g`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `x:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `(&(d * q) * t) div &d = &q * t` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&(d * q) * t) div &(d * q) = t` SUBST1_TAC THENL
   [ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; MULT_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The upper group Gamma_H(M) INTER Gamma^0(q) at a divisor q of M has index *)
(* q, and the coset representatives of the upper group at a prime q not      *)
(* dividing N.                                                               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_INDEX_GAMMA_H_UPPER_DVD = prove
 (`!M (H:int->bool) q.
        ~(q = 0) /\ q divides M /\
        H subgroup_of unit_group(integer_mod_ring M)
        ==> CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h M H)) x
                    (cohcarrier_gamma_h M H INTER
                     cohcarrier_gamma0_upper q) |x|
                  x IN cohcarrier_gamma_h M H} = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&q:int) divides &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_divides]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d a' b' c' d'.
      ring_mat2 a b c d IN cohcarrier_gamma_h M H /\
      ring_mat2 a' b' c' d' IN cohcarrier_gamma_h M H
      ==> (left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h M H)) (ring_mat2 a b c d)
            (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) =
           left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h M H)) (ring_mat2 a' b' c' d')
            (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) <=>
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
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h M (H:int->bool)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h M (H:int->bool)` THEN
    UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma_h M (H:int->bool)` THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_INV_MUL_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
                 IN_COHCARRIER_GAMMA0_UPPER_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ring_mat2 (&1) t (&0) (&1) IN cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; INT_DIVIDES_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M H)) =
    cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `~(q = 0) /\ c = (q - 1) + 1 ==> c = q`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper q`;
    `\j. ring_mat2 (&1) (&j) (&0) (&1:int)`;
    `q - 1`] CARD_LEFT_COSETS_OF_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `j < q /\ k < (q:num)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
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
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `coprime(&q:int,d)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma_h M (H:int->bool)` THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:int) * d - b * c = &1`; `(&M:int) divides c`;
      `(&q:int) divides &M`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?j0. (&q:int) divides d * j0 + --b * &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&q:int,d)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(j0 rem &q)` THEN
  SUBGOAL_THEN `&(num_of_int(j0 rem &q)) = j0 rem &q` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC[INT_REM_POS; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `num_of_int(j0 rem &q) < q` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`j0:int`; `&q:int`] INT_LT_REM) THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_REWRITE_TAC[INT_REM_DIV] THEN
  UNDISCH_TAC `(&q:int) divides d * j0 + --b * &1` THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_HECKE_T_I_DEG_MATRICES = prove
 (`!N q (H:int->bool) A B.
        prime q /\ &N * A + &q * B = &1 /\
        H subgroup_of unit_group(integer_mod_ring N)
        ==> ring_mat2 (&1) (--(&1)) (&N * A) (&q * B) IN
            cohcarrier_gamma_h N H /\
            ring_mat2 B (&1) (--(&N * A)) (&q) IN congruence_subgroup_0 N /\
            (!x. x IN cohcarrier_gamma_h N H
                 ==> (left_coset (subgroup_generated
                                    (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h N H)) x
                        (cohcarrier_gamma_h N H INTER
                         cohcarrier_gamma0_upper q) =
                      left_coset (subgroup_generated
                                    (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h N H))
                        (ring_mat2 (&1) (--(&1)) (&N * A) (&q * B))
                        (cohcarrier_gamma_h N H INTER
                         cohcarrier_gamma0_upper q) <=>
                      (&q:int) divides x$2$2) /\
                     (~((&q:int) divides x$2$2)
                      ==> ?j. left_coset (subgroup_generated
                                           (special_linear_group integer_ring)
                                           (cohcarrier_gamma_h N H)) x
                                (cohcarrier_gamma_h N H INTER
                                 cohcarrier_gamma0_upper q) =
                              left_coset (subgroup_generated
                                           (special_linear_group integer_ring)
                                           (cohcarrier_gamma_h N H))
                                (ring_mat2 (&1) j (&0) (&1))
                                (cohcarrier_gamma_h N H INTER
                                 cohcarrier_gamma0_upper q))) /\
            (!g. g IN group_carrier(special_linear_group integer_ring) /\
                 (&q:int) divides g$2$1
                 ==> ~((&q:int) divides g$2$2) /\
                     group_mul (special_linear_group integer_ring)
                       (group_inv (special_linear_group integer_ring)
                         (ring_mat2 (&1) (--(&1)) (&N * A) (&q * B)))
                       (group_mul (special_linear_group integer_ring) g
                         (ring_mat2 (&1) (--(&1)) (&N * A) (&q * B))) IN
                     cohcarrier_gamma0_upper q /\
                     cohcarrier_conj_upper q
                      (group_mul (special_linear_group integer_ring)
                        (group_inv (special_linear_group integer_ring)
                          (ring_mat2 (&1) (--(&1)) (&N * A) (&q * B)))
                        (group_mul (special_linear_group integer_ring) g
                          (ring_mat2 (&1) (--(&1)) (&N * A) (&q * B)))) =
                     group_mul (special_linear_group integer_ring)
                      (ring_mat2 B (&1) (--(&N * A)) (&q))
                      (group_mul (special_linear_group integer_ring)
                        (cohcarrier_conj_lower q g)
                        (group_inv (special_linear_group integer_ring)
                          (ring_mat2 B (&1) (--(&N * A)) (&q)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~((&q:int) divides &1) /\ int_prime(&q)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_divides; INT_PRIME; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&1 * &q * B - --(&1) * &N * A = (&1:int) /\
    B * &q - &1 * --(&N * A) = (&1:int)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&N * A + &q * B = (&1:int)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (&1) (--(&1)) (&N * A) (&q * B) IN cohcarrier_gamma_h N H`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
    SUBGOAL_THEN `(&q * B) rem &N = &1 rem &N` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `&N * A + &q * B = (&1:int)` THEN CONV_TAC INTEGER_RULE;
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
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
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
    CONJ_TAC THENL [CONV_TAC INTEGER_RULE; DISCH_TAC] THEN
    SUBGOAL_THEN `coprime(&q:int,d)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `?j. (&q:int) divides d * j + --b * &1`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(&q:int,d)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    EXISTS_TAC `j:int` THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) (j:int) (&0) (&1) IN cohcarrier_gamma_h N H`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; INT_DIVIDES_0] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c':int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((&q:int) divides &1)` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:int) * d - b * &q * c' = &1`; `(&q:int) divides d`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring)
      (ring_mat2 (&1) (--(&1)) (&N * A) (&q * B)) =
    ring_mat2 (&q * B) (&1) (--(&N * A)) (&1) /\
    group_inv (special_linear_group integer_ring)
      (ring_mat2 B (&1) (--(&N * A)) (&q)) =
    ring_mat2 (&q) (--(&1)) (&N * A) B`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; INT_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (ring_mat2 (&q * B) (&1) (--(&N * A)) (&1))
     (group_mul (special_linear_group integer_ring)
       (ring_mat2 a b (&q * c') d)
       (ring_mat2 (&1) (--(&1)) (&N * A) (&q * B))) =
    ring_mat2 (&q * B * a + &q * c' + &N * A * (&q * B * b + d))
              (&q * (B * (&q * B * b + d) - B * a - c'))
              (--(&N * A * a) + &q * c' + &N * A * (d - &N * A * b))
              (&N * A * a - &q * c' + &q * B * (d - &N * A * b))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
              COHCARRIER_CONJ_UPPER_MAT2] THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:int) * d - b * &q * c' = &1`; `&N * A + &q * B = (&1:int)`] THEN
      CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN UNDISCH_TAC `&N * A + &q * B = (&1:int)` THEN
  CONV_TAC INT_RING);;

let COHCARRIER_CONJ_LOWER_HOMOMORPHISM_GAMMA0 = prove
 (`!d. ~(d = 0)
       ==> group_homomorphism
            (subgroup_generated (special_linear_group integer_ring)
               (congruence_subgroup_0 d),
             special_linear_group integer_ring)
            (cohcarrier_conj_lower d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
           CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; COHCARRIER_CONJ_LOWER_IN_SL2;
               COHCARRIER_CONJ_LOWER_MUL]);;

(* ------------------------------------------------------------------------- *)
(* conj_upper l on Gamma_H(M) INTER Gamma^0(l): it keeps membership in       *)
(* Gamma_H'(M), and conj_upper 1 is the identity.                            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CONJ_UPPER_1 = prove
 (`!m:int^2^2. cohcarrier_conj_upper 1 m = m`,
  GEN_TAC THEN
  MP_TAC(SPECL [`1:num`; `m:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; INT_DIVIDES_1; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The image K of Gamma_H'(M') under conj_lower d: its matrices; conj_upper  *)
(* l keeps K on Gamma_H(M) INTER Gamma^0(l) for a prime l away from the      *)
(* level; the maps conj_upper commute, without any side condition;           *)
(* conj_upper l meets every left coset of K in Gamma_H(M) when l is prime to *)
(* M' / (M d) and either prime to d or a divisor of M (the difference of g   *)
(* and the element found is [1 + s d r, s d; r, 1] with M' / d dividing r);  *)
(* conj_upper d maps K INTER Gamma^0(l) to Gamma_H'(M') INTER Gamma^0(l).    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_IOTA_RANGE_MAT2 = prove
 (`!M' (H':int->bool) d a b c e.
   ~(d = 0) /\ d divides M'
   ==> (ring_mat2 a b c e IN IMAGE (cohcarrier_conj_lower d)
       (cohcarrier_gamma_h M' H') <=>
        a * e - b * c = &1 /\ &d divides b /\ &M' divides c * &d /\
        e rem &M' IN H')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2;
                COHCARRIER_CONJ_LOWER_MAT2; RING_MAT2_EQ;
                IN_COHCARRIER_GAMMA_H_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&d divides (r:int)` MP_TAC THENL
     [UNDISCH_TAC `(d:num) divides M'` THEN REWRITE_TAC[num_divides] THEN
      UNDISCH_TAC `&M' divides (r:int)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int` SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(SIMP_RULE[INT_DIV_MUL; INT_OF_NUM_EQ; ASSUME `~(d = 0)`])
        THEN
    ASM_REWRITE_TAC[GSYM int_divides] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `p * s - q * &d * w:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `&M' divides &d * w:int` THEN CONV_TAC INTEGER_RULE];
    STRIP_TAC THEN
    EXISTS_TAC `ring_mat2 (a:int) (b div &d) (c * &d) e` THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_MAT2; RING_MAT2_EQ;
                IN_COHCARRIER_GAMMA_H_MAT2] THEN
    UNDISCH_TAC `&d divides (b:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int` SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
    REPEAT CONJ_TAC THENL
     [INT_ARITH_TAC;
      UNDISCH_TAC `a * e - (&d * w) * c:int = &1` THEN CONV_TAC INT_RING;
      REWRITE_TAC[GSYM int_divides] THEN ASM_REWRITE_TAC[]]]);;

let COHCARRIER_LEVEL_LE_DVD_LEVEL = prove
 (`!M M' (H:int->bool) (H':int->bool) d.
        cohcarrier_level_le M M' H H' d ==> d divides M'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COHCARRIER_LEVEL_LE_EXISTS_EQ) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN NUMBER_TAC);;

let COHCARRIER_CONJ_UPPER_CONJ_UPPER_COMM = prove
 (`!l d z:int^2^2.
        cohcarrier_conj_upper d (cohcarrier_conj_upper l z) =
        cohcarrier_conj_upper l (cohcarrier_conj_upper d z)`,
  REWRITE_TAC[cohcarrier_conj_upper; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[INT_DIV_DIV; INT_POS] THEN
  REWRITE_TAC[INT_MUL_AC]);;

let COHCARRIER_CONJ_UPPER_MEETS_IOTA_RANGE_GEN = prove
 (`!M M' (H:int->bool) (H':int->bool) d l g.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        ~(l = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        (coprime(l,d) \/ l divides M) /\ coprime(l,M' DIV (M * d)) /\
        g IN cohcarrier_gamma_h M H
        ==> ?u. u IN cohcarrier_gamma_h M H /\
                u IN cohcarrier_gamma0_upper l /\
                cohcarrier_conj_upper l u IN
                left_coset (special_linear_group integer_ring) g
                  (IMAGE (cohcarrier_conj_lower d)
                         (cohcarrier_gamma_h M' H'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET
    group_carrier(special_linear_group integer_ring) /\
    cohcarrier_gamma_h M (H:int->bool) SUBSET
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(s:int^2^2->bool) SUBSET t /\ t SUBSET u ==> s SUBSET u /\ t SUBSET u`)
    THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[COHCARRIER_LEVEL_LE_CONJ_LOWER_IN];
      ASM_MESON_TAC[COHCARRIER_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    MATCH_MP COHCARRIER_LEVEL_LE_EXISTS_EQ) THEN
  SUBGOAL_THEN `~(M = 0) /\ ~(m = 0) /\ d divides M * d * m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(M * d * m = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&l:int,&m)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(l,(M * d * m) DIV (M * d))` THEN
    SUBGOAL_THEN `(M * d * m) DIV (M * d) = m` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_ASSOC] THEN MATCH_MP_TAC DIV_MULT THEN
      ASM_REWRITE_TAC[MULT_EQ_0];
      REWRITE_TAC[num_coprime]];
    ALL_TAC] THEN
  UNDISCH_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THEN
  SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_COHCARRIER_GAMMA_H_MAT2]) THEN
  SUBGOAL_THEN `?s:int. coprime(&l:int,e + s * (c * &d))` STRIP_ASSUME_TAC
  THENL
   [MATCH_MP_TAC INT_COPRIME_ADD_MUL_EXISTS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [UNDISCH_TAC `a * e - b * c:int = &1` THEN
      UNDISCH_TAC `coprime(l:num,d)` THEN REWRITE_TAC[num_coprime] THEN
      CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `a * e - b * c:int = &1` THEN
      UNDISCH_TAC `&M divides (c:int)` THEN
      UNDISCH_TAC `(l:num) divides M` THEN REWRITE_TAC[num_divides] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  ABBREV_TAC `e':int = e + s * (c * &d)` THEN
  ABBREV_TAC `b1:int = b + s * (a * &d)` THEN
  SUBGOAL_THEN `?x y:int. &l * x + (e' * &m) * y = &1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`coprime(&l:int,e')`; `coprime(&l:int,&m)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `a * e' - b1 * c:int = &1` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e'"; "b1"] THEN
    UNDISCH_TAC `a * e - b * c:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `e' rem &M = e rem &M` ASSUME_TAC THENL
   [EXPAND_TAC "e'" THEN REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `&M divides (c:int)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `r:int = --(&m * c * y)` THEN
  SUBGOAL_THEN `(a + b1 * r) * e' - (b1 * &l) * (c * x):int = &1`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    MAP_EVERY UNDISCH_TAC
     [`a * e' - b1 * c:int = &1`; `&l * x + (e' * &m) * y:int = &1`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a + b1 * r) (b1 * &l) (c * x) (e':int) IN
    cohcarrier_gamma_h M H /\
    ring_mat2 (a + b1 * r) (b1 * &l) (c * x) (e':int) IN
    cohcarrier_gamma0_upper l`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2;
                    IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&M divides (c:int)` THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (a + b1 * r) (b1 * &l) (c * x) (e':int)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`;
     `ring_mat2 (a + b1 * r) (b1 * &l) (c * x) (e':int)`]
     COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IN_LEFT_COSET o snd) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_MAT2; COHCARRIER_INV_MUL_MAT2;
               INT_DIV_MUL; INT_OF_NUM_EQ; COHCARRIER_IOTA_RANGE_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`a * e - b * c:int = &1`;
      `(a + b1 * r) * e' - (b1 * &l) * (c * x):int = &1`] THEN
    CONV_TAC INT_RING;
    MAP_EVERY EXPAND_TAC ["e'"; "b1"] THEN CONV_TAC INTEGER_RULE;
    EXPAND_TAC "r" THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`a * e' - b1 * c:int = &1`; `&l * x + (e' * &m) * y:int = &1`;
      `&M divides (c:int)`] THEN
    CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN `--c * b1 + a * e':int = &1` SUBST1_TAC THENL
     [UNDISCH_TAC `a * e' - b1 * c:int = &1` THEN CONV_TAC INT_RING;
      ASM_SIMP_TAC[COHCARRIER_GAMMA_H_ONE_REM_IN]]]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation by an element s of Gamma_0(M) INTER Gamma_0(M'): conj_lower d *)
(* turns it into conjugation by conj_lower d s, on K and on its preimage.    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CONJ_LOWER_GAMMA0_QUOTIENT_IN_GAMMA_H = prove
 (`!M M' (H:int->bool) (H':int->bool) d s.
     cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
     H subgroup_of unit_group(integer_mod_ring M) /\
     s IN congruence_subgroup_0 M /\ s IN congruence_subgroup_0 M'
     ==> cohcarrier_conj_lower d s IN congruence_subgroup_0 M /\
         group_mul (special_linear_group integer_ring)
          (group_inv (special_linear_group integer_ring)
            (cohcarrier_conj_lower d s)) s IN cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_level_le] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `s IN congruence_subgroup_0 M'` THEN
  UNDISCH_TAC `s IN congruence_subgroup_0 M` THEN
  SPEC_TAC(`s:int^2^2`,`s:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `?q:int. c = &d * (&M * q)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(M:num) divides M'` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `x:num`) THEN
    SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    UNDISCH_TAC `(d:num) divides (M' DIV M)` THEN
    ASM_SIMP_TAC[DIV_MULT] THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `y:num`) THEN
    UNDISCH_TAC `&M' divides (c:int)` THEN
    ASM_REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN EXISTS_TAC `&y * k:int` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN `a * e - (b * &d) * ((&M:int) * q) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `a * e - b * (&d * ((&M:int) * q)) = &1` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_INV_MUL_MAT2] THEN CONJ_TAC THENL
   [REWRITE_TAC[int_divides] THEN EXISTS_TAC `q:int` THEN REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * e - b * (&d * ((&M:int) * q)) = &1` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `a * q * (&d - &1):int` THEN CONV_TAC INT_RING;
    SUBGOAL_THEN
     `(--(&M * q) * b + a * e) rem &M = &1 rem (&M:int)` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ; int_congruent] THEN
      EXISTS_TAC `q * b * (&d - &1):int` THEN
      UNDISCH_TAC `a * e - b * (&d * ((&M:int) * q)) = &1` THEN
      CONV_TAC INT_RING;
      MATCH_MP_TAC COHCARRIER_GAMMA_H_ONE_REM_IN THEN ASM_REWRITE_TAC[]]]);;

let COHCARRIER_CONJ_LOWER_CONJUGATE = prove
 (`!d (s:int^2^2) (w:int^2^2).
     ~(d = 0) /\ s IN congruence_subgroup_0 d /\ w IN congruence_subgroup_0 d
     ==> cohcarrier_conj_lower d
          (group_mul (special_linear_group integer_ring) s
            (group_mul (special_linear_group integer_ring) w
              (group_inv (special_linear_group integer_ring) s))) =
         group_mul (special_linear_group integer_ring)
          (cohcarrier_conj_lower d s)
          (group_mul (special_linear_group integer_ring)
            (cohcarrier_conj_lower d w)
            (group_inv (special_linear_group integer_ring)
              (cohcarrier_conj_lower d s)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COHCARRIER_CONJ_LOWER_HOMOMORPHISM_GAMMA0) THEN
  REWRITE_TAC[group_homomorphism] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `d:num` CONGRUENCE_SUBGROUP_0) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) (s:int^2^2) IN
      congruence_subgroup_0 d /\
    group_mul (special_linear_group integer_ring) (w:int^2^2)
      (group_inv (special_linear_group integer_ring) s) IN
      congruence_subgroup_0 d`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]);;

let CONGRUENCE_SUBGROUP_0_OF_DIVIDES = prove
 (`!d n (s:int^2^2). d divides n /\ s IN congruence_subgroup_0 n
     ==> s IN congruence_subgroup_0 d`,
  REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&n:int` THEN
  ASM_REWRITE_TAC[GSYM num_divides]);;

let COHCARRIER_CONJ_UPPER_CONJUGATE_CONJ_LOWER = prove
 (`!M M' (H:int->bool) (H':int->bool) d (s:int^2^2) (w:int^2^2).
     cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
     s IN congruence_subgroup_0 M' /\ w IN cohcarrier_gamma_h M' H'
     ==> cohcarrier_conj_upper d
          (group_mul (special_linear_group integer_ring)
            (cohcarrier_conj_lower d s)
            (group_mul (special_linear_group integer_ring)
              (cohcarrier_conj_lower d w)
              (group_inv (special_linear_group integer_ring)
                (cohcarrier_conj_lower d s)))) =
         group_mul (special_linear_group integer_ring) s
          (group_mul (special_linear_group integer_ring)
            (cohcarrier_conj_upper d (cohcarrier_conj_lower d w))
            (group_inv (special_linear_group integer_ring) s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN congruence_subgroup_0 d /\
    (w:int^2^2) IN congruence_subgroup_0 d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_OF_DIVIDES THEN EXISTS_TAC `M':num`
         THEN
      ASM_MESON_TAC[COHCARRIER_LEVEL_LE_DVD_LEVEL];
      ASM_MESON_TAC[COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET; SUBSET]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM COHCARRIER_CONJ_LOWER_CONJUGATE] THEN
  SUBGOAL_THEN
   `!z:int^2^2. z IN cohcarrier_gamma_h M' H'
                ==> cohcarrier_conj_upper d (cohcarrier_conj_lower d z) = z`
   (fun th -> ASM_SIMP_TAC[th; COHCARRIER_GAMMA_H_NORMAL]) THEN
  ASM_MESON_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER;
                COHCARRIER_LEVEL_LE_DVD_ENTRY]);;

let COHCARRIER_IOTA_RANGE_CONJUGATE_IN = prove
 (`!M M' (H:int->bool) (H':int->bool) d (s:int^2^2) (t:int^2^2).
     cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
     s IN congruence_subgroup_0 M' /\
     t IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
     ==> group_mul (special_linear_group integer_ring)
          (cohcarrier_conj_lower d s)
          (group_mul (special_linear_group integer_ring) t
            (group_inv (special_linear_group integer_ring)
              (cohcarrier_conj_lower d s))) IN
         IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN congruence_subgroup_0 d /\
    (x:int^2^2) IN congruence_subgroup_0 d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_OF_DIVIDES THEN EXISTS_TAC `M':num`
         THEN
      ASM_MESON_TAC[COHCARRIER_LEVEL_LE_DVD_LEVEL];
      ASM_MESON_TAC[COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET; SUBSET]];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (special_linear_group integer_ring) (s:int^2^2)
     (group_mul (special_linear_group integer_ring) (x:int^2^2)
       (group_inv (special_linear_group integer_ring) s))` THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_CONJUGATE; COHCARRIER_GAMMA_H_NORMAL]);;

let COHCARRIER_IOTA_RANGE_CONJUGATE_IFF = prove
 (`!M M' (H:int->bool) (H':int->bool) d (s:int^2^2) (z:int^2^2).
     cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
     s IN congruence_subgroup_0 M' /\
     z IN group_carrier (special_linear_group integer_ring)
     ==> (group_mul (special_linear_group integer_ring)
          (cohcarrier_conj_lower d s)
          (group_mul (special_linear_group integer_ring) z
            (group_inv (special_linear_group integer_ring)
              (cohcarrier_conj_lower d s))) IN
          IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') <=>
          z IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H'))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[COHCARRIER_IOTA_RANGE_CONJUGATE_IN]] THEN
  SUBGOAL_THEN `(s:int^2^2) IN congruence_subgroup_0 d` ASSUME_TAC THENL
   [MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_OF_DIVIDES THEN EXISTS_TAC `M':num` THEN
    ASM_MESON_TAC[COHCARRIER_LEVEL_LE_DVD_LEVEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower d
      (group_inv (special_linear_group integer_ring) (s:int^2^2)) =
    group_inv (special_linear_group integer_ring)
      (cohcarrier_conj_lower d s) /\
    cohcarrier_conj_lower d s IN
      group_carrier (special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COHCARRIER_CONJ_LOWER_HOMOMORPHISM_GAMMA0)
       THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) (s:int^2^2) IN
    congruence_subgroup_0 M'`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `M':num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`;
    `group_inv (special_linear_group integer_ring) (s:int^2^2)`;
    `group_mul (special_linear_group integer_ring)
      (cohcarrier_conj_lower d (s:int^2^2))
      (group_mul (special_linear_group integer_ring) (z:int^2^2)
        (group_inv (special_linear_group integer_ring)
          (cohcarrier_conj_lower d s)))`] COHCARRIER_IOTA_RANGE_CONJUGATE_IN)
              THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `cohcarrier_conj_lower d (s:int^2^2)`; `z:int^2^2`]
   GROUP_CONJUGATION_LINV) THEN
  ASM_REWRITE_TAC[group_conjugation] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image K and Gamma^0(l d): the forms of the lemmas on K for an l that  *)
(* may divide the level.                                                     *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_GAMMA0_UPPER_MUL_SUBSET = prove
 (`!l d. cohcarrier_gamma0_upper (l * d) SUBSET cohcarrier_gamma0_upper l`,
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN SIMP_TAC[] THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_IOTA_RANGE_CONJ_UPPER_IN_UPPER_MUL = prove
 (`!M' (H':int->bool) d l z.
        ~(d = 0) /\ d divides M' /\
        z IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
        ==> (cohcarrier_conj_upper d z IN
             cohcarrier_gamma_h M' H' INTER cohcarrier_gamma0_upper l <=>
             z IN cohcarrier_gamma0_upper (l * d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `z IN IMAGE (cohcarrier_conj_lower d)
                           (cohcarrier_gamma_h M' (H':int->bool))` THEN
  SPEC_TAC(`z:int^2^2`,`z:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_RANGE_MAT2] THEN STRIP_TAC THEN
  UNDISCH_TAC `&d divides (b:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[IN_INTER; COHCARRIER_CONJ_UPPER_MAT2;
      IN_COHCARRIER_GAMMA_H_MAT2;
               IN_COHCARRIER_GAMMA0_UPPER_MAT2; INT_DIV_MUL; INT_OF_NUM_EQ]
                   THEN
  SUBGOAL_THEN `a * e - w * c * &d:int = &1` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `a * e - (&d * w) * c:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&d:int = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

let COHCARRIER_GAMMA0_UPPER_DVD = prove
 (`!l z:int^2^2. z IN cohcarrier_gamma0_upper l ==> &l divides z$1$2`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
              RING_MAT2_COMPONENT] THEN
  SIMP_TAC[]);;

let COHCARRIER_CONJ_UPPER_IN_IOTA_RANGE_IFF_MUL = prove
 (`!M M' (H:int->bool) (H':int->bool) d l z.
     cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\ ~(l = 0) /\
     coprime(l,M' DIV (M * d)) /\
     z IN cohcarrier_gamma_h M H /\ z IN cohcarrier_gamma0_upper l
     ==> (cohcarrier_conj_upper l z IN
          IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') <=>
          z IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
              INTER
               cohcarrier_gamma0_upper (l * d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:num) divides M'` ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_LEVEL_LE_DVD_LEVEL]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP COHCARRIER_LEVEL_LE_EXISTS_EQ)
      THEN
  SUBGOAL_THEN `M' DIV (M * d) = k` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `~(M' = 0)` THEN ASM_REWRITE_TAC[MULT_ASSOC] THEN
    MESON_TAC[DIV_MULT; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&l:int,&k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[num_coprime]; ALL_TAC] THEN
  UNDISCH_TAC `z IN cohcarrier_gamma0_upper l` THEN
  UNDISCH_TAC `z IN cohcarrier_gamma_h M (H:int->bool)` THEN
  SPEC_TAC(`z:int^2^2`,`z:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2; IN_INTER;
              IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_CONJ_UPPER_MAT2]
                  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `&l divides (b:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; COHCARRIER_IOTA_RANGE_MAT2] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[INT_DIVIDES_LMUL2_EQ; INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN `a * e - w * c * &l:int = &1` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `a * e - (&l * w) * c:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(?x. &l * w = (&l * &d) * x) <=> &d divides (w:int)`
      SUBST1_TAC THENL
   [REWRITE_TAC[GSYM int_divides] THEN
    ASM_SIMP_TAC[INT_DIVIDES_LMUL2_EQ; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&M * &d * &k divides (c * &l) * &d <=>
                &M * &d * &k divides (c:int) * &d` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&M divides (c:int)`; `coprime(&l:int,&k)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MESON_TAC[INT_DIVIDES_LMUL; INT_DIVIDES_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* The matrix t = [1, -v; M, u0 q] with u0 q + v M = 1 for a prime q not     *)
(* dividing M: g |-> t (conj_lower q g) t^-1 is an endomorphism of           *)
(* Gamma_H'(M q), H' the preimage of H.                                      *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_AL_PRE_H_REM_IN = prove
 (`!M:num q:num (H:int->bool) (H':int->bool) (x:int) (y:int).
        ~(M = 0) /\ ~(q = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!z. z IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (z IN H' <=> z rem &M IN H)) /\
        y rem &(M * q) IN H' /\ coprime(x,&(M * q)) /\ (x == y) (mod &M)
        ==> x rem &(M * q) IN H'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `y rem &(M * q):int IN
                group_carrier(unit_group(integer_mod_ring (M * q)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x rem &(M * q) == x) (mod &(M * q))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_REM]; ALL_TAC] THEN
  SUBGOAL_THEN `x rem &(M * q):int IN
                group_carrier(unit_group(integer_mod_ring (M * q)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                INTEGER_MOD_RING_CARRIER_REM] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `(a == x) (mod n) /\ coprime(x,n) ==> coprime(a:int,n)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `y rem &(M * q) rem &M IN (H:int->bool)` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
  SUBGOAL_THEN `x rem &M = y rem &M` (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[INT_REM_EQ]);;

let COHCARRIER_AL_CONJ_IN_GAMMA_H = prove
 (`!M:num q:num (H:int->bool) (H':int->bool) (u0:int) (v:int) a b c d.
        ~(M = 0) /\ ~(q = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\
        ring_mat2 a b c d IN cohcarrier_gamma_h (M * q) H'
        ==> group_mul (special_linear_group integer_ring)
             (ring_mat2 (&1) (--v) (&M) (u0 * &q))
             (group_mul (special_linear_group integer_ring)
               (cohcarrier_conj_lower q (ring_mat2 a b c d))
               (group_inv (special_linear_group integer_ring)
                 (ring_mat2 (&1) (--v) (&M) (u0 * &q)))) IN
            cohcarrier_gamma_h (M * q) H'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [int_divides]) THEN
  REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN `(&(M * q) * c1) div &q = &M * c1:int` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_ARITH
     `(&M * &q) * c1:int = (&M * c1) * &q`] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (INT_RING
    `u0 * &q + v * &M:int = &1 ==> &1 * u0 * &q - --v * &M = &1`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (INT_RING
    `a * d - b * (&M * &q) * c1:int = &1
     ==> a * d - (b * &q) * (&M * c1) = &1`) o
    REWRITE_RULE[GSYM INT_OF_NUM_MUL] o
    check (fun th -> free_in `c1:int` (concl th) && is_eq (concl th))) THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (free_in `c1:int` o concl)) THEN
      FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `&1 * u0 * &q - --v * &M:int = &1`)) THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; int_divides] THEN
      EXISTS_TAC `a * u0 - b * &M + u0 * u0 * &q * c1 - u0 * d:int` THEN
      CONV_TAC INT_RING];
    MATCH_MP_TAC COHCARRIER_AL_PRE_H_REM_IN THEN
    MAP_EVERY EXISTS_TAC [`H:int->bool`; `d:int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!u w. u * x - w * n = &1 ==> coprime(x:int,n)`) THEN
      MAP_EVERY EXISTS_TAC
       [`(a * u0 * &q - b * &q * &M) - v * (&M * c1 * u0 * &q - d * &M):int`;
        `((a * v + b * &q) - v * (&M * c1 * v + d)) *
         (a * u0 - b * &M + u0 * u0 * &q * c1 - u0 * d):int`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[int_congruent] THEN
      EXISTS_TAC `a * v + b * &q + u0 * &q * c1 * v - v * d:int` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING]]);;

let COHCARRIER_AL_HOM_CONJ_ABELIAN = prove
 (`!G V (f:A->B) t x.
        group_homomorphism(G,V) f /\ abelian_group V /\
        t IN group_carrier G /\ x IN group_carrier G
        ==> f(group_mul G t (group_mul G x (group_inv G t))) = f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
    MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_MUL; GROUP_INV]) THEN
  SUBGOAL_THEN `(f:A->B) t IN group_carrier V /\ f x IN group_carrier V`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul V ((f:A->B) x) (group_inv V (f t)) =
    group_mul V (group_inv V (f t)) (f x)`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_MUL_AC; GROUP_INV]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(f:A->B) t IN group_carrier V`; `(f:A->B) x IN group_carrier V`] THEN
  REWRITE_TAC[IMP_IMP] THEN GROUP_TAC);;

let COHCARRIER_AL_ALPHA_IN = prove
 (`!M q (H:int->bool) (H':int->bool) u0 v g.
        ~(M = 0) /\ ~(q = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1 /\ g IN cohcarrier_gamma_h (M * q) H'
        ==> group_conjugation (special_linear_group integer_ring)
             (ring_mat2 (&1) (--v) (&M) (u0 * &q))
             (cohcarrier_conj_lower q g) IN cohcarrier_gamma_h (M * q) H'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_conjugation] THEN
  SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COHCARRIER_AL_CONJ_IN_GAMMA_H THEN
  EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_AL_A_HOM = prove
 (`!M q (H:int->bool) (H':int->bool) (u0:int) (v:int).
        ~(M = 0) /\ ~(q = 0) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        u0 * &q + v * &M = &1
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h (M * q) H'),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h (M * q) H'))
             (group_conjugation (special_linear_group integer_ring)
                (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
              cohcarrier_conj_lower q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `ring_mat2 (&1) (--v) (&M) (u0 * &q) IN
    group_carrier(special_linear_group integer_ring) /\
    (!g. g IN cohcarrier_gamma_h (M * q) H'
         ==> g IN congruence_subgroup_0 q) /\
    cohcarrier_gamma_h (M * q) H' SUBSET
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mat2 (&1) (--v) (&M) (u0 * &q) IN congruence_subgroup_0 M`
      MP_TAC THENL
       [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
         [UNDISCH_TAC `u0 * &q + v * &M:int = &1` THEN CONV_TAC INT_RING;
          CONV_TAC INTEGER_RULE];
        REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[]];
      REWRITE_TAC[FORALL_RING_MAT2; cohcarrier_gamma_h; IN_ELIM_THM;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2; GSYM INT_OF_NUM_MUL] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[INTEGER_RULE
       `!m q c:int. (m * q) divides c ==> q divides c`];
      MP_TAC(ISPECL [`M * q:num`; `H':int->bool`]
        COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
      REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; group_conjugation] THEN
    REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COHCARRIER_AL_CONJ_IN_GAMMA_H THEN
    EXISTS_TAC `H:int->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[o_THM; COHCARRIER_CONJ_LOWER_MUL] THEN
    SUBGOAL_THEN
     `cohcarrier_conj_lower q g IN
      group_carrier(special_linear_group integer_ring) /\
      cohcarrier_conj_lower q h IN
      group_carrier(special_linear_group integer_ring)`
    MP_TAC THENL [ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_IN_SL2]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mat2 (&1) (--v) (&M) (u0 * &q) IN
      group_carrier(special_linear_group integer_ring)` THEN
    REWRITE_TAC[group_conjugation; IMP_IMP] THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lower right entry mod M is a homomorphism from Gamma_0(M) to the      *)
(* units, and the cosets of Gamma_H(M) in Gamma_0(M) are the cosets of H.    *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_LOWER_RIGHT_HOM = prove
 (`!M (x:int^2^2) (y:int^2^2).
   x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M
   ==> ring_of_int (integer_mod_ring M) (x$2$2) IN
         group_carrier(unit_group(integer_mod_ring M)) /\
       ring_of_int (integer_mod_ring M)
        ((group_mul (special_linear_group integer_ring) x y)$2$2) =
       group_mul (unit_group(integer_mod_ring M))
        (ring_of_int (integer_mod_ring M) (x$2$2))
        (ring_of_int (integer_mod_ring M) (y$2$2)) /\
       ring_of_int (integer_mod_ring M)
        ((group_inv (special_linear_group integer_ring) x)$2$2) =
       group_inv (unit_group(integer_mod_ring M))
        (ring_of_int (integer_mod_ring M) (x$2$2))`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
         CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
         CONJUNCT2 SUBGROUP_GENERATED] THEN
ASM_SIMP_TAC[]);;

let COHCARRIER_LEVEL_LE_SELF_SUBSET = prove
 (`!M (H:int->bool) (H':int->bool).
   ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
   cohcarrier_level_le M M H' H 1 ==> H SUBSET H'`,
REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:int` THEN
  DISCH_TAC THEN
MP_TAC(SPECL [`M:num`; `u:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
ANTS_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
DISCH_THEN(X_CHOOSE_THEN `s:int^2^2`
  (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_level_le; INTEGER_MOD_RING_OF_INT])
  THEN
REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN ASM_MESON_TAC[INT_REM_REM]);;

let COHCARRIER_GAMMA_H_LEFT_COSET_EQ_UNITS = prove
 (`!M (H:int->bool) (x1:int^2^2) (x2:int^2^2).
   H subgroup_of unit_group(integer_mod_ring M) /\
   x1 IN congruence_subgroup_0 M /\ x2 IN congruence_subgroup_0 M
   ==> (left_coset (special_linear_group integer_ring) x1 (cohcarrier_gamma_h
     M H) =
        left_coset (special_linear_group integer_ring) x2 (cohcarrier_gamma_h
          M H) <=>
        left_coset (unit_group(integer_mod_ring M))
         (group_inv (unit_group(integer_mod_ring M))
           (ring_of_int (integer_mod_ring M) (x1$2$2))) H =
        left_coset (unit_group(integer_mod_ring M))
         (group_inv (unit_group(integer_mod_ring M))
           (ring_of_int (integer_mod_ring M) (x2$2$2))) H)`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN `cohcarrier_gamma_h M H subgroup_of special_linear_group
  integer_ring`
 ASSUME_TAC THENL [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP]; ALL_TAC] THEN
SUBGOAL_THEN `(x1:int^2^2) IN group_carrier(special_linear_group
  integer_ring) /\
              (x2:int^2^2) IN group_carrier(special_linear_group
                integer_ring) /\
              group_inv (special_linear_group integer_ring) x1 IN
                congruence_subgroup_0 M /\
              group_mul (special_linear_group integer_ring)
               (group_inv (special_linear_group integer_ring) x1) x2
              IN congruence_subgroup_0 M`
 STRIP_ASSUME_TAC THENL
 [MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN REWRITE_TAC[subgroup_of;
   SUBSET] THEN
  ASM_MESON_TAC[]; ALL_TAC] THEN
MP_TAC(SPECL [`M:num`; `x1:int^2^2`; `x1:int^2^2`]
    CONGRUENCE_SUBGROUP_0_LOWER_RIGHT_HOM) THEN
MP_TAC(SPECL [`M:num`; `x2:int^2^2`; `x2:int^2^2`]
    CONGRUENCE_SUBGROUP_0_LOWER_RIGHT_HOM) THEN
MP_TAC(SPECL [`M:num`; `group_inv (special_linear_group integer_ring)
  (x1:int^2^2)`;
              `x2:int^2^2`] CONGRUENCE_SUBGROUP_0_LOWER_RIGHT_HOM) THEN
ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_INV; GROUP_INV_INV] THEN
REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
SUBGOAL_THEN
 `group_mul (unit_group(integer_mod_ring M))
   (group_inv (unit_group(integer_mod_ring M))
     (ring_of_int (integer_mod_ring M) ((x1:int^2^2)$2$2)))
   (ring_of_int (integer_mod_ring M) ((x2:int^2^2)$2$2)) =
  group_inv (unit_group(integer_mod_ring M))
   (group_mul (unit_group(integer_mod_ring M))
    (ring_of_int (integer_mod_ring M) (x1$2$2))
    (group_inv (unit_group(integer_mod_ring M))
      (ring_of_int (integer_mod_ring M) (x2$2$2))))`
 SUBST1_TAC THENL
 [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  MP_TAC(ISPEC `integer_mod_ring M` ABELIAN_UNIT_GROUP) THEN
  REWRITE_TAC[abelian_group] THEN ASM_MESON_TAC[GROUP_INV];
  ALL_TAC] THEN
ASM_MESON_TAC[subgroup_of; GROUP_INV_INV; GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* conj_lower of a product.                                                  *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_IOTA_DEG_COMP = prove
 (`!d1 d2 (g:int^2^2).
        cohcarrier_conj_lower (d1 * d2) g =
        cohcarrier_conj_lower d1 (cohcarrier_conj_lower d2 g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  SIMP_TAC[INT_DIV_DIV; INT_POS] THEN REWRITE_TAC[INT_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The levels N q and N q^2: images under conj_lower and level relations.    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_IOTA_DEG_RANGE_PRE_H_SQ_Q = prove
 (`!N q (H:int->bool).
        ~(q = 0)
        ==> IMAGE (cohcarrier_conj_lower q)
              (cohcarrier_gamma_h (N * q EXP 2)
                 (cohcarrier_pre_h N (q EXP 2) H)) =
            cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) INTER
            cohcarrier_gamma0_upper q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N * q:num`; `q:num`; `cohcarrier_pre_h N q (H:int->bool)`]
    COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL] THEN
  SUBST1_TAC(NUM_RING `(N * q) * q = N * q EXP 2`) THEN
  MATCH_MP_TAC(SET_RULE
   `(c:int^2^2->bool) SUBSET b ==> g INTER c = (g INTER b) INTER c`) THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(b ==> c) ==> a /\ b ==> a /\ c`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_PRE_H_FULL_LEVEL_LE = prove
 (`!(N:num) (p:num).
        cohcarrier_pre_h N p (group_carrier(unit_group(integer_mod_ring N))) =
        group_carrier(unit_group(integer_mod_ring (N * p))) /\
        (~(N = 0)
         ==> cohcarrier_level_le N (N * p)
               (group_carrier(unit_group(integer_mod_ring N)))
               (group_carrier(unit_group(integer_mod_ring (N * p)))) 1 /\
             cohcarrier_level_le N (N * p)
               (group_carrier(unit_group(integer_mod_ring N)))
               (group_carrier(unit_group(integer_mod_ring (N * p)))) p)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_pre_h N p (group_carrier(unit_group(integer_mod_ring N))) =
    group_carrier(unit_group(integer_mod_ring (N * p)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_pre_h; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `u:int` THEN ASM_CASES_TAC `(N:num) = 0` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; INT_REM_0] THEN
    EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(N:num) * (p:num)`; `N:num`]
      COHCARRIER_UNIT_GROUP_REDUCTION) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `!(N:num) (p:num). N divides N * p`] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`;
                `group_carrier(unit_group(integer_mod_ring N))`]
    COHCARRIER_LEVEL_LE_PRE_H) THEN
  ASM_REWRITE_TAC[]);;

let COHCARRIER_PRE_H_FULL =
  GEN `N:num` (GEN `p:num`
   (CONJUNCT1(SPECL [`N:num`; `p:num`] COHCARRIER_PRE_H_FULL_LEVEL_LE)));;

let COHCARRIER_LEVEL_LE_TOP_SQ = prove
 (`!(N:num) (q:num).
        ~(N = 0)
        ==> cohcarrier_level_le N (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring N)))
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
            cohcarrier_level_le N (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring N)))
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
            cohcarrier_level_le N (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring N)))
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (q EXP 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q EXP 2`;
                `group_carrier(unit_group(integer_mod_ring N))`]
    COHCARRIER_LEVEL_LE_PRE_H) THEN
  ASM_REWRITE_TAC[COHCARRIER_PRE_H_FULL] THEN
  SIMP_TAC[cohcarrier_level_le] THEN ASM_SIMP_TAC[DIV_MULT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
  REWRITE_TAC[DIVIDES_REFL]);;

let COHCARRIER_IOTA_RANGE_SQ_SUBSET = prove
 (`!(N:num) (q:num).
     ~(q = 0)
     ==> IMAGE (cohcarrier_conj_lower q)
          (cohcarrier_gamma_h (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
         SUBSET cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))) INTER
                cohcarrier_gamma0_upper q /\
         IMAGE (cohcarrier_conj_lower (q EXP 2))
          (cohcarrier_gamma_h (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
         SUBSET cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))) INTER
                cohcarrier_gamma0_upper q /\
         IMAGE (cohcarrier_conj_lower q)
          (cohcarrier_gamma_h (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
         SUBSET cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))) INTER
                congruence_subgroup_0 (q * N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[COHCARRIER_PRE_H_FULL]
   (SPECL [`N:num`; `q:num`; `group_carrier(unit_group(integer_mod_ring N))`]
     COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL)) THEN
  MP_TAC(REWRITE_RULE[COHCARRIER_PRE_H_FULL; NUM_RING `(N * q) * q = N * q EXP
      2`]
   (SPECL [`N * q:num`; `q:num`;
           `group_carrier(unit_group(integer_mod_ring (N * q)))`]
     COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q)) THEN
  MP_TAC(REWRITE_RULE[COHCARRIER_PRE_H_FULL]
   (SPECL [`N:num`; `q EXP 2`; `group_carrier(unit_group(integer_mod_ring
     N))`]
     COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q)) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `cohcarrier_gamma0_upper (q EXP 2) SUBSET
                cohcarrier_gamma0_upper q` MP_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2]
     THEN
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> a /\ b ==> a /\ c`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBST1_TAC(ARITH_RULE `(N:num) * q = q * N`) THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke matrix of level M, [a, b; c, e] |-> [e, -c / M; -M b, a], an   *)
(* involutive automorphism of Gamma_H(M) that exchanges conj_upper q and     *)
(* conj_lower q, and the operator it induces on functions.                   *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_fricke_mat = new_definition
 `cohcarrier_fricke_mat M (m:int^2^2) =
        ring_mat2 (m$2$2) (--(m$2$1 div &M)) (--(&M * m$1$2)) (m$1$1)`;;

let COHCARRIER_FRICKE_MAT_MAT2 = prove
 (`!M a b c d.
        cohcarrier_fricke_mat M (ring_mat2 a b c d) =
        ring_mat2 d (--(c div &M)) (--(&M * b)) a`,
  REWRITE_TAC[cohcarrier_fricke_mat; RING_MAT2_COMPONENT]);;

let COHCARRIER_FRICKE_MAT_IN_GAMMA_H = prove
 (`!M (H:int->bool) m.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        m IN cohcarrier_gamma_h M H
        ==> cohcarrier_fricke_mat M m IN cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) m IN
    cohcarrier_gamma_h M (H:int->bool)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`m:int^2^2`,`m:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
               COHCARRIER_FRICKE_MAT_MAT2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&M:int) divides c`)) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE]);;

let COHCARRIER_FRICKE_MAT_INVOLUTION = prove
 (`!M m. ~(M = 0) /\ m IN congruence_subgroup_0 M
         ==> cohcarrier_fricke_mat M (cohcarrier_fricke_mat M m) = m`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&M:int) divides c`)) THEN
  REWRITE_TAC[COHCARRIER_FRICKE_MAT_MAT2] THEN
  REWRITE_TAC[INT_ARITH `--((&M:int) * b) = &M * --b`] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; INT_NEG_NEG]);;

let COHCARRIER_FRICKE_MAT_MUL = prove
 (`!M g h.
      ~(M = 0) /\ g IN congruence_subgroup_0 M /\
      h IN congruence_subgroup_0 M
      ==> cohcarrier_fricke_mat M
            (group_mul (special_linear_group integer_ring) g h) =
          group_mul (special_linear_group integer_ring)
            (cohcarrier_fricke_mat M g) (cohcarrier_fricke_mat M h)`,
GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`;
                     `a':int`; `b':int`; `c':int`; `e':int`] THEN
REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
FIRST_X_ASSUM(X_CHOOSE_THEN `gm':int` SUBST_ALL_TAC o
  REWRITE_RULE[int_divides] o
  check (fun th -> concl th = `(&M:int) divides c'`)) THEN
FIRST_X_ASSUM(X_CHOOSE_THEN `gm:int` SUBST_ALL_TAC o
  REWRITE_RULE[int_divides] o
  check (fun th -> concl th = `(&M:int) divides c`)) THEN
REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
            COHCARRIER_FRICKE_MAT_MAT2] THEN
SUBGOAL_THEN
 `(&M * gm) * a' + e * (&M * gm') = &M * (gm * a' + e * gm'):int`
SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
MATCH_MP_TAC(MESON[]
 `!a b c d a' b' c' d'.
      (a:int) = a' /\ (b:int) = b' /\ (c:int) = c' /\ (d:int) = d'
      ==> ring_mat2 a b c d = ring_mat2 a' b' c' d'`) THEN
REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

let COHCARRIER_FRICKE_MAT_AUTOMORPHISM = prove
 (`!M (H:int->bool).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> group_isomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H))
             (cohcarrier_fricke_mat M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. m IN cohcarrier_gamma_h M (H:int->bool)
        ==> m IN congruence_subgroup_0 M`
  ASSUME_TAC THENL [SIMP_TAC[cohcarrier_gamma_h; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `cohcarrier_fricke_mat M` THEN
  REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[COHCARRIER_FRICKE_MAT_IN_GAMMA_H; COHCARRIER_FRICKE_MAT_MUL;
               COHCARRIER_FRICKE_MAT_INVOLUTION]);;

let cohcarrier_fricke_h1 = new_definition
 `cohcarrier_fricke_h1 M (H:int->bool) (f:int^2^2->B) =
        RESTRICTION (cohcarrier_gamma_h M H)
         (\g. f(cohcarrier_fricke_mat M g))`;;

let COHCARRIER_FRICKE_MAT_CONJ_UPPER = prove
 (`!M q m. ~(M = 0) /\ ~(q = 0) /\ m IN congruence_subgroup_0 M /\
         m IN cohcarrier_gamma0_upper q
         ==> cohcarrier_conj_lower q (cohcarrier_fricke_mat M m) =
             cohcarrier_fricke_mat M (cohcarrier_conj_upper q m)`,
GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
            IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
STRIP_TAC THEN
FIRST_X_ASSUM(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC o
  REWRITE_RULE[int_divides] o
  check (fun th -> concl th = `(&q:int) divides b`)) THEN
FIRST_X_ASSUM(X_CHOOSE_THEN `i:int` SUBST_ALL_TAC o
  REWRITE_RULE[int_divides] o
  check (fun th -> concl th = `(&M:int) divides c`)) THEN
REWRITE_TAC[COHCARRIER_FRICKE_MAT_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
            COHCARRIER_CONJ_UPPER_MAT2] THEN
REWRITE_TAC[INT_ARITH `((&M:int) * i) * &q = &M * (i * &q)`;
            INT_ARITH `--((&M:int) * &q * j) = &q * --(&M * j)`] THEN
ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; INT_MUL_LNEG]);;

let COHCARRIER_FRICKE_MAT_IMAGE_UPPER = prove
 (`!M (H:int->bool) q.
      ~(M = 0) /\ ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
      ==> IMAGE (cohcarrier_fricke_mat M)
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) =
          cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)`,
REPEAT STRIP_TAC THEN
SUBGOAL_THEN
 `!x. x IN cohcarrier_gamma_h M H /\ x IN cohcarrier_gamma0_upper q
      ==> cohcarrier_fricke_mat M x IN congruence_subgroup_0 (q * M)`
ASSUME_TAC THENL
 [REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
    IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_FRICKE_MAT_MAT2;
    IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&q:int) divides b`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&M:int) divides c`)) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING;
    REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
    EXISTS_TAC `--j:int` THEN CONV_TAC INT_RING];
  ALL_TAC] THEN
SUBGOAL_THEN
 `!m. m IN cohcarrier_gamma_h M H /\ m IN congruence_subgroup_0 (q * M)
      ==> cohcarrier_fricke_mat M m IN cohcarrier_gamma0_upper q`
ASSUME_TAC THENL
 [REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
    IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_FRICKE_MAT_MAT2;
    IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&(q * M):int) divides c`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_MUL]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL;
              INT_ARITH `((&q:int) * &M) * i = &M * &q * i`] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `--i:int` THEN
    CONV_TAC INT_RING];
  ALL_TAC] THEN
REWRITE_TAC[EXTENSION; IN_IMAGE; IN_INTER] THEN
X_GEN_TAC `m:int^2^2` THEN EQ_TAC THENL
 [DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[COHCARRIER_FRICKE_MAT_IN_GAMMA_H];
  STRIP_TAC THEN EXISTS_TAC `cohcarrier_fricke_mat M m` THEN
  SUBGOAL_THEN `m IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_FRICKE_MAT_INVOLUTION;
               COHCARRIER_FRICKE_MAT_IN_GAMMA_H]]);;

the_interface := cohcarrier_matrices_saved_interface;;
type_invention_error := cohcarrier_matrices_saved_tie;;
