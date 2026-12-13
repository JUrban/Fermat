(* ========================================================================= *)
(* T_l and T_l' commute. For l prime and l' nonzero and coprime to l, T_l    *)
(* T_l' = T_l' T_l on H1. Both composites of the families of T_l and T_l'    *)
(* are distinct, and the two-sided reduction alpha_l' g alpha_l = g1 alpha_l *)
(* alpha_l' g3 (l prime) puts every coset of one composite inside a coset of *)
(* the other; then the commutation criterion HECKE_FAMILY_T_COMM. The file   *)
(* needs FLT/heckefamt.ml.                                                   *)
(*                                                                           *)
(*   COHCARRIER_ALPHA_Z_COMP_DIVIDES and COHCARRIER_FAMT_COMP_DISTINCT:      *)
(*   distinct composites.                                                    *)
(*                                                                           *)
(*   COHCARRIER_TWO_SIDED_REDUCTION_OF_PRIME: the two-sided reduction.       *)
(*                                                                           *)
(*   RING_MATRIX_MUL_COMP_CHAIN and COHCARRIER_FAMT_COMP_EXISTS: the same    *)
(*   cosets.                                                                 *)
(*                                                                           *)
(*   COHCARRIER_HECKE_T_COMM_OF_PRIME: the main statement.                   *)
(* ========================================================================= *)

needs "FLT/heckefamt.ml";;
needs "FLT/cohcarrier_base.ml";;

(* ------------------------------------------------------------------------- *)
(* Distinct composites.                                                      *)
(* COHCARRIER_ALPHA_Z_COMP_DIVIDES: for l, l' coprime and det a = 1,         *)
(* (alpha_l a)(alpha_l' g) = e (alpha_l b) alpha_l' forces l' to divide the  *)
(* upper right entry of g; the entries (1,2) and (2,2) give l' | a_11 g_12   *)
(* and l' | l a_21 g_12, so l' | a_21 g_12, and g_12 = a_22 (a_11 g_12) -    *)
(* a_12 (a_21 g_12) (INTEGER_RULE). COHCARRIER_FAMT_COMP_DISTINCT: if        *)
(* delta_l Y1 delta_l' X1 = iota(e) delta_l Y2 delta_l' X2, multiplying the  *)
(* integer equation by r(X2) on the right shows that r(X1)^-1 r(X2) lies in  *)
(* Gamma^0(l'), so X1 = X2; cancelling delta_l' X2 in GL2 leaves delta_l Y1  *)
(* = iota(e) delta_l Y2, so Y1 = Y2.                                         *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ALPHA_Z_COMP_DIVIDES = prove
 (`!l l' a g e b:int^2^2.
        coprime(&l:int,&l') /\ ring_matrix_det integer_ring a = &1 /\
        ring_matrix_mul integer_ring
         (ring_matrix_mul integer_ring (cohcarrier_alpha_z l) a)
         (ring_matrix_mul integer_ring (cohcarrier_alpha_z l') g) =
        ring_matrix_mul integer_ring e
         (ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring (cohcarrier_alpha_z l) b)
           (cohcarrier_alpha_z l'))
        ==> &l' divides g$1$2`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; cohcarrier_alpha_z; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_DET_MAT2; INTEGER_RING; IN_UNIV;
           RING_MAT2_EQ; ring_sub] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID;
              INT_MUL_LID; INT_MUL_RID; GSYM INT_SUB] THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_FAMT_COMP_DISTINCT = prove
 (`!M (H:int->bool) l l' Y1 X1 Y2 X2 e.
        ~(l = 0) /\ ~(l' = 0) /\ coprime(l,l') /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        Y1 IN cohcarrier_famt_cosets M H l /\
        X1 IN cohcarrier_famt_cosets M H l' /\
        Y2 IN cohcarrier_famt_cosets M H l /\
        X2 IN cohcarrier_famt_cosets M H l' /\
        e IN cohcarrier_gamma_h M H /\
        group_mul (general_linear_group real_ring)
          (cohcarrier_famt_delta l Y1) (cohcarrier_famt_delta l' X1) =
        group_mul (general_linear_group real_ring) (cohcarrier_iota_q e)
         (group_mul (general_linear_group real_ring)
           (cohcarrier_famt_delta l Y2) (cohcarrier_famt_delta l' X2))
        ==> Y1 = Y2 /\ X1 = X2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l':num`] COHCARRIER_FAMT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `X1:int^2^2->bool = X2` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(@y:int^2^2. y IN Y1) IN cohcarrier_gamma_h M H /\
      (@y:int^2^2. y IN Y2) IN cohcarrier_gamma_h M H /\
      (@y:int^2^2. y IN X1) IN cohcarrier_gamma_h M H /\
      (@y:int^2^2. y IN X2) IN cohcarrier_gamma_h M H`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `left_coset (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)) (@y:int^2^2. y IN X1)
        (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l') =
      left_coset (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)) (@y:int^2^2. y IN X2)
        (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l')`
    MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`;
      `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l'`;
      `@y:int^2^2. y IN X1`; `@y:int^2^2. y IN X2`]
      COHCARRIER_GAMMA_H_LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN X1))
       (@y:int^2^2. y IN X2) IN cohcarrier_gamma_h M H`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC COHCARRIER_ALPHA_Z_COMP_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`l:num`;
      `group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN Y1)`;
      `e:int^2^2`;
      `group_inv (special_linear_group integer_ring)
         (@y:int^2^2. y IN Y2)`] THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN
    SUBGOAL_THEN
     `!x:int^2^2. x IN cohcarrier_gamma_h M H
                  ==> ring_matrix_det integer_ring
                       (group_inv (special_linear_group integer_ring) x) =
                      &1 /\
                      ring_matrix_mul integer_ring
                       (group_inv (special_linear_group integer_ring) x) x =
                      ring_matrix_1 integer_ring`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:int^2^2) IN group_carrier(special_linear_group integer_ring)`
      ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                     `x:int^2^2`] GROUP_MUL_LINV) THEN
      MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                     `x:int^2^2`] GROUP_INV) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `cohcarrier_iota_q e`)) (concl th))) THEN
    REWRITE_TAC[cohcarrier_famt_delta; GSYM COHCARRIER_IOTA_Q_MUL;
                COHCARRIER_IOTA_Q_EQ] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `\m:int^2^2. ring_matrix_mul integer_ring m (@y:int^2^2. y IN X2)`) THEN
    REWRITE_TAC[] THEN
    SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_INTEGER_RING] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `X1:int^2^2->bool = X2`)) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_FAMT_DISTINCT) THEN
  ASM_REWRITE_TAC[hecke_family_distinct] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `e:int^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cohcarrier_famt_delta l Y1 IN
    group_carrier(general_linear_group real_ring) /\
    cohcarrier_famt_delta l Y2 IN
    group_carrier(general_linear_group real_ring) /\
    cohcarrier_famt_delta l' X2 IN
    group_carrier(general_linear_group real_ring) /\
    cohcarrier_iota_q e IN group_carrier(general_linear_group real_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
      COHCARRIER_FAMT_HECKE_FAMILY) THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l':num`]
      COHCARRIER_FAMT_HECKE_FAMILY) THEN
    ASM_REWRITE_TAC[hecke_family] THEN
    REPEAT(DISCH_THEN(STRIP_ASSUME_TAC)) THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COHCARRIER_IOTA_Q_IN_GL] THEN
    SUBGOAL_THEN
     `(e:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `general_linear_group real_ring:(real^2^2)group`
    GROUP_MUL_RCANCEL_IMP) THEN
  EXISTS_TAC `cohcarrier_famt_delta l' X2` THEN
  ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The two-sided reduction (with gamma2 = 1). For l prime, l' coprime to l   *)
(* and g = (a b; c d) in Gamma_H(M), c = M c': x is 1 if l divides a and 0   *)
(* otherwise, so that l does not divide A = a + x l' c (if l divided both a  *)
(* and A, it would divide l' c, hence c as l is prime and coprime to l', and *)
(* so a d - b c = 1); then m A + n l = 1, and with w = -(l' c m), B = b + x  *)
(* l' d, g1 = (w x + 1, -x; -w, 1) and g3 = (A, l B; c n, d - c m B), both   *)
(* in Gamma_H(M), alpha_l' g alpha_l = g1 alpha_l alpha_l' g3 (INT_RING with *)
(* m A + n l = 1).                                                           *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_TWO_SIDED_REDUCTION_OF_PRIME = prove
 (`!M (H:int->bool) l l' g.
        prime l /\ coprime(l,l') /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        g IN cohcarrier_gamma_h M H
        ==> ?g1 g3. g1 IN cohcarrier_gamma_h M H /\
                    g3 IN cohcarrier_gamma_h M H /\
                    ring_matrix_mul integer_ring
                     (ring_matrix_mul integer_ring (cohcarrier_alpha_z l') g)
                     (cohcarrier_alpha_z l) =
                    ring_matrix_mul integer_ring g1
                     (ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring (cohcarrier_alpha_z l)
                          (cohcarrier_alpha_z l')) g3)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA_H_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c':int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&M:int) divides c`)) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(l = 1) /\ coprime(&l:int,&l') /\ int_prime(&l)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime; INT_PRIME] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:int. ~((&l:int) divides (a + x * &l' * &M * c'))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(&l:int) divides a` THENL
     [EXISTS_TAC `&1:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&l:int) divides &1` MP_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_ONE]] THEN
      MP_TAC(SPECL [`&M * c':int`; `&l:int`] INT_PRIME_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [UNDISCH_TAC `(&l:int) divides &M * c'` THEN
        UNDISCH_TAC `(&l:int) divides a` THEN
        UNDISCH_TAC `a * d - b * (&M * c'):int = &1` THEN
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `coprime(&l:int,&M * c')` THEN
        UNDISCH_TAC `coprime(&l:int,&l')` THEN
        UNDISCH_TAC `(&l:int) divides a` THEN
        UNDISCH_TAC `(&l:int) divides (a + &1 * &l' * &M * c')` THEN
        CONV_TAC INTEGER_RULE];
      EXISTS_TAC `&0:int` THEN
      ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m n:int. m * (a + x * &l' * &M * c') + n * &l = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&l:int`; `a + x * &l' * &M * c':int`]
      INT_PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 (--(&l' * &M * c' * m) * x + &1) (--x) (&l' * &M * c' * m)
               (&1):int^2^2`;
    `ring_mat2 (a + x * &l' * &M * c') (&l * (b + x * &l' * d))
               (&M * c' * n)
               (d - &M * c' * m * (b + x * &l' * d)):int^2^2`] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; cohcarrier_alpha_z] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    CONV_TAC INTEGER_RULE;
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `m * (a + x * &l' * &M * c') + n * &l:int = &1` THEN
    UNDISCH_TAC `a * d - b * (&M * c'):int = &1` THEN CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN
     `(d - &M * c' * m * (b + x * &l' * d)) rem &M = d rem &M`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `m * (a + x * &l' * &M * c') + n * &l:int = &1` THEN
    CONV_TAC INT_RING;
    UNDISCH_TAC `m * (a + x * &l' * &M * c') + n * &l:int = &1` THEN
    CONV_TAC INT_RING;
    UNDISCH_TAC `m * (a + x * &l' * &M * c') + n * &l:int = &1` THEN
    CONV_TAC INT_RING;
    UNDISCH_TAC `m * (a + x * &l' * &M * c') + n * &l:int = &1` THEN
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* The same cosets.                                                          *)
(* RING_MATRIX_MUL_COMP_CHAIN: the reassociation of the integer matrices     *)
(* used below. COHCARRIER_FAMT_COMP_EXISTS: for Y a coset of l and X one of  *)
(* l', the two-sided reduction at r(X)^-1 and the covering                   *)
(* COHCARRIER_FAMT_COVER, first for alpha_l' (g3 r(Y)^-1) and then for       *)
(* alpha_l u1, give Y2, X2 and e with delta_l Y2 delta_l' X2 = iota(e)       *)
(* delta_l' X delta_l Y.                                                     *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_COMP_CHAIN = prove
 (`!(aL:int^2^2) (aL':int^2^2) (iX:int^2^2) (iY:int^2^2) (g1:int^2^2)
    (g3:int^2^2) (u1:int^2^2) (u2:int^2^2) (iX2:int^2^2) (iY2:int^2^2).
        ring_matrix_mul integer_ring (ring_matrix_mul integer_ring aL' iX) aL =
        ring_matrix_mul integer_ring g1
         (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring aL aL')
            g3) /\
        ring_matrix_mul integer_ring aL' (ring_matrix_mul integer_ring g3 iY) =
        ring_matrix_mul integer_ring u1
         (ring_matrix_mul integer_ring aL' iX2) /\
        ring_matrix_mul integer_ring aL u1 =
        ring_matrix_mul integer_ring u2 (ring_matrix_mul integer_ring aL iY2)
        ==> ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring aL' iX)
             (ring_matrix_mul integer_ring aL iY) =
            ring_matrix_mul integer_ring (ring_matrix_mul integer_ring g1 u2)
             (ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring aL iY2)
               (ring_matrix_mul integer_ring aL' iX2))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul integer_ring
     (ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring (aL':int^2^2) (iX:int^2^2))
       (aL:int^2^2))
     (iY:int^2^2)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul integer_ring (g1:int^2^2)
     (ring_matrix_mul integer_ring (aL:int^2^2)
       (ring_matrix_mul integer_ring (aL':int^2^2)
         (ring_matrix_mul integer_ring (g3:int^2^2) (iY:int^2^2))))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul integer_ring (g1:int^2^2)
     (ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring (aL:int^2^2) (u1:int^2^2))
       (ring_matrix_mul integer_ring (aL':int^2^2) (iX2:int^2^2)))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING]);;

let COHCARRIER_FAMT_COMP_EXISTS = prove
 (`!M (H:int->bool) l l' Y X.
        prime l /\ ~(l' = 0) /\ coprime(l,l') /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        Y IN cohcarrier_famt_cosets M H l /\
        X IN cohcarrier_famt_cosets M H l'
        ==> ?Y2 X2 e. Y2 IN cohcarrier_famt_cosets M H l /\
                      X2 IN cohcarrier_famt_cosets M H l' /\
                      e IN cohcarrier_gamma_h M H /\
                      group_mul (general_linear_group real_ring)
                        (cohcarrier_famt_delta l Y2)
                        (cohcarrier_famt_delta l' X2) =
                      group_mul (general_linear_group real_ring)
                        (cohcarrier_iota_q e)
                        (group_mul (general_linear_group real_ring)
                          (cohcarrier_famt_delta l' X)
                          (cohcarrier_famt_delta l Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(@y:int^2^2. y IN Y) IN cohcarrier_gamma_h M H /\
    (@y:int^2^2. y IN X) IN cohcarrier_gamma_h M H`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l':num`]
      COHCARRIER_FAMT_COSETS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`; `l':num`;
    `group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN X)`]
    COHCARRIER_TWO_SIDED_REDUCTION_OF_PRIME) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:int^2^2` (X_CHOOSE_THEN `g3:int^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l':num`;
    `group_mul (special_linear_group integer_ring) g3
       (group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN Y))`]
    COHCARRIER_FAMT_COVER) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `X2:int^2^2->bool` (X_CHOOSE_THEN `u1:int^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`; `u1:int^2^2`]
    COHCARRIER_FAMT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y2:int^2^2->bool` (X_CHOOSE_THEN `u2:int^2^2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`Y2:int^2^2->bool`; `X2:int^2^2->bool`;
    `group_inv (special_linear_group integer_ring)
      (group_mul (special_linear_group integer_ring) (g1:int^2^2) u2)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
     `group_mul (general_linear_group real_ring)
        (cohcarrier_famt_delta l' X) (cohcarrier_famt_delta l Y) =
      group_mul (general_linear_group real_ring)
        (cohcarrier_iota_q (group_mul (special_linear_group integer_ring)
           g1 u2))
        (group_mul (general_linear_group real_ring)
          (cohcarrier_famt_delta l Y2) (cohcarrier_famt_delta l' X2))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_famt_delta;
        GSYM COHCARRIER_IOTA_Q_MUL; COHCARRIER_IOTA_Q_EQ;
        SPECIAL_LINEAR_GROUP]) THEN
      REWRITE_TAC[cohcarrier_famt_delta; GSYM COHCARRIER_IOTA_Q_MUL;
                  COHCARRIER_IOTA_Q_EQ; SPECIAL_LINEAR_GROUP] THEN
      MATCH_MP_TAC RING_MATRIX_MUL_COMP_CHAIN THEN
      MAP_EVERY EXISTS_TAC [`g3:int^2^2`; `u1:int^2^2`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `group_mul (general_linear_group real_ring)
        (cohcarrier_famt_delta l' X) (cohcarrier_famt_delta l Y)`)) THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) (g1:int^2^2) u2 IN
      cohcarrier_gamma_h M H`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_IOTA_Q_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o CONJUNCT1) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `group_mul (special_linear_group integer_ring) (g1:int^2^2) u2`) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
      COHCARRIER_FAMT_HECKE_FAMILY) THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l':num`]
      COHCARRIER_FAMT_HECKE_FAMILY) THEN
    ASM_REWRITE_TAC[hecke_family] THEN
    REPEAT(DISCH_THEN(STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `cohcarrier_iota_q
       (group_mul (special_linear_group integer_ring) (g1:int^2^2) u2) IN
      group_carrier(general_linear_group real_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COHCARRIER_IOTA_Q_IN_GL] THEN
      SUBGOAL_THEN
       `group_mul (special_linear_group integer_ring) (g1:int^2^2) u2 IN
        group_carrier(special_linear_group integer_ring)`
      MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* For l prime, l' nonzero and coprime to l, and f in H1 of an O-module V,   *)
(* T_l (T_l' f) = T_l' (T_l f): both sides are restrictions to Gamma_H(M),   *)
(* at g in Gamma_H(M) they are the iterated operators of the two families    *)
(* (COHCARRIER_HECKE_T_EQ_FAMT, at g and at the points eta X g), and         *)
(* HECKE_FAMILY_T_COMM applies with the distinctness of both composites      *)
(* (COHCARRIER_FAMT_COMP_DISTINCT for (l,l') and (l',l)) and                 *)
(* COHCARRIER_FAMT_COMP_EXISTS; f is a homomorphism from Gamma_H(M) to the   *)
(* abelian group V (CARRIER_COHCARRIER_H1). Here V carries a module          *)
(* structure, as for cohcarrier_hecke_t elsewhere.                           *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_COMM_OF_PRIME = prove
 (`!r M (H:int->bool) l l' (V:B group) (e:R->B->B) f.
        prime l /\ ~(l' = 0) /\ coprime(l,l') /\
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_hecke_t M H l (V,e)
             (cohcarrier_hecke_t M H l' (V,e) f) =
            cohcarrier_hecke_t M H l' (V,e)
             (cohcarrier_hecke_t M H l (V,e) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l',l)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H),V) (f:int^2^2->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
   [ALL_TAC; ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l':num`] COHCARRIER_FAMT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_EQ_FAMT; FST] THEN
  SUBGOAL_THEN
   `hecke_family_t V (cohcarrier_famt_cosets M H l)
      (cohcarrier_famt_eta M H l)
      (cohcarrier_hecke_t M H l' (V,e:R->B->B) f) g =
    hecke_family_t V (cohcarrier_famt_cosets M H l)
      (cohcarrier_famt_eta M H l)
      (hecke_family_t V (cohcarrier_famt_cosets M H l')
        (cohcarrier_famt_eta M H l') (f:int^2^2->B)) g /\
    hecke_family_t V (cohcarrier_famt_cosets M H l')
      (cohcarrier_famt_eta M H l')
      (cohcarrier_hecke_t M H l (V,e) f) g =
    hecke_family_t V (cohcarrier_famt_cosets M H l')
      (cohcarrier_famt_eta M H l')
      (hecke_family_t V (cohcarrier_famt_cosets M H l)
        (cohcarrier_famt_eta M H l) f) g`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN REWRITE_TAC[hecke_family_t] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
    DISCH_TAC THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COHCARRIER_HECKE_T_EQ_FAMT o
      lhand o snd) THEN
    ASM_SIMP_TAC[FST; hecke_family_t];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M (H:int->bool)):(int^2^2)group`;
    `general_linear_group real_ring:(real^2^2)group`; `cohcarrier_iota_q`;
    `V:B group`; `cohcarrier_famt_cosets M (H:int->bool) l`;
    `cohcarrier_famt_delta l`; `cohcarrier_famt_act M (H:int->bool)`;
    `cohcarrier_famt_eta M (H:int->bool) l`;
    `cohcarrier_famt_cosets M (H:int->bool) l'`;
    `cohcarrier_famt_delta l'`; `cohcarrier_famt_act M (H:int->bool)`;
    `cohcarrier_famt_eta M (H:int->bool) l'`] HECKE_FAMILY_T_COMM) THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_Q_MONOMORPHISM; COHCARRIER_FAMT_HECKE_FAMILY;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k1:int^2^2->bool`; `k1':int^2^2->bool`;
                         `k2:int^2^2->bool`; `k2':int^2^2->bool`;
                         `u:int^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l':num`; `l:num`;
                  `k1':int^2^2->bool`; `k1:int^2^2->bool`;
                  `k2':int^2^2->bool`; `k2:int^2^2->bool`; `u:int^2^2`]
      COHCARRIER_FAMT_COMP_DISTINCT) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`k1:int^2^2->bool`; `k1':int^2^2->bool`;
                         `k2:int^2^2->bool`; `k2':int^2^2->bool`;
                         `u:int^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`; `l':num`;
                  `k1:int^2^2->bool`; `k1':int^2^2->bool`;
                  `k2:int^2^2->bool`; `k2':int^2^2->bool`; `u:int^2^2`]
      COHCARRIER_FAMT_COMP_DISTINCT) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_FAMT_COMP_EXISTS THEN
    ASM_REWRITE_TAC[]]);;
