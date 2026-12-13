(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE OPERATOR OF THE CENTRAL     *)
(* ELEMENT AT ONE PRIME ON THE CLASSES RAISED FROM THE LEVEL WITHOUT THE     *)
(* PRIME.                                                                    *)
(*                                                                           *)
(* For a prime q that does not divide M, a commutative ring k and a class y  *)
(* of Hom(Gamma_0(M), k) the class                                           *)
(*        up y = q i_1 y - i_q (T_q y) + i_(q^2) y                           *)
(* of Hom(Gamma_0(M q^2), k) is an eigenvector of the operator of the        *)
(* central element at q, with the eigenvalue #H (q + 1), H the subgroup of   *)
(* the units modulo q that the element is made of (ML_XI_PRIME_UP).          *)
(*                                                                           *)
(* How the proof goes. Gamma_0(M) is transitive on the lines modulo q, and   *)
(* the stabilizers of the two base lines are Gamma_0(M q) and Gamma_0(M)     *)
(* meet Gamma^0(q). There are crossed homomorphisms F1, F2 of Gamma_0(M) to  *)
(* the functions on the lines with F1(s)(line 1) = y(conj_lower q s) and     *)
(* F2(s)(line 2) = y(conj_upper q s) on the stabilizers; the sum of the      *)
(* values of either at g is the sum of a transfer, which is (T_q y)(g). The  *)
(* crossed homomorphism                                                      *)
(*        G(g)(L,L') = q F2(g)(L') - (T_q y)(g) + F1(g)(L)                   *)
(* to the functions on the pairs of distinct lines restricts to up y, and    *)
(* G(g) is the sum of a function a of the first line and a function b of     *)
(* the second line with sum a + sum b = 0: on such functions the central     *)
(* element is the scalar #H (q + 1), because on the functions on the lines   *)
(* it is fn |-> #H ((q + 1) fn + (q - 1) sum fn).                            *)
(* ========================================================================= *)

let ml_aut_xi_up_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_xi.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_recipes.ml";;

let ml_aut_xi_up_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE LINES MODULO q UNDER Gamma_0(M): the action, the two base lines,   *)
(* transitivity from either, the two stabilizers.                            *)
(* ========================================================================= *)

let MLXU_TRANSITIVE_BASE = prove
 (`!G:G group. !xs:P->bool. !a:G->P->P. !x0 x1.
     group_action G xs a /\ x0 IN xs /\ x1 IN xs /\
     (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y)
     ==> !y. y IN xs ==> ?t. t IN group_carrier G /\ a t x1 = y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `y:P` th) THEN MP_TAC(SPEC `x1:P` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:G` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:G` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_mul G t1 (group_inv G (t2:G))` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MP_TAC(ISPECL [`G:G group`; `xs:P->bool`; `a:G->P->P`; `t2:G`; `x1:P`;
                 `x0:P`] GROUP_ACTION_INV_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `group_action (G:G group) (xs:P->bool) a` THEN
  REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let MLXU_LINES_FACTS = prove
 (`!M q.
     ~(M = 0) /\ prime q /\ ~(q divides M)
     ==> group_carrier
          (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M
              (group_carrier(unit_group(integer_mod_ring M))))) =
         cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M))) /\
         group_action
          (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M
              (group_carrier(unit_group(integer_mod_ring M)))))
          (cuspidal_projline q)
          (\gg L. IMAGE
                   (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg))
                   L) /\
         FST(ml_line_pairs_base q) IN cuspidal_projline q /\
         SND(ml_line_pairs_base q) IN cuspidal_projline q /\
         (!L. L IN cuspidal_projline q
              ==> ?t. t IN cohcarrier_gamma_h M
                             (group_carrier(unit_group(integer_mod_ring M))) /\
                      IMAGE
                       (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_map (ring_of_int (integer_mod_ring q))
                           t))
                       (FST(ml_line_pairs_base q)) = L) /\
         (!L. L IN cuspidal_projline q
              ==> ?t. t IN cohcarrier_gamma_h M
                             (group_carrier(unit_group(integer_mod_ring M))) /\
                      IMAGE
                       (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_map (ring_of_int (integer_mod_ring q))
                           t))
                       (SND(ml_line_pairs_base q)) = L) /\
         {t | t IN cohcarrier_gamma_h M
                     (group_carrier(unit_group(integer_mod_ring M))) /\
              IMAGE
               (ring_matrix_vector_mul (integer_mod_ring q)
                 (ring_matrix_map (ring_of_int (integer_mod_ring q)) t))
               (FST(ml_line_pairs_base q)) = FST(ml_line_pairs_base q)} =
         cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M))) INTER
         congruence_subgroup_0 (q * M) /\
         {t | t IN cohcarrier_gamma_h M
                     (group_carrier(unit_group(integer_mod_ring M))) /\
              IMAGE
               (ring_matrix_vector_mul (integer_mod_ring q)
                 (ring_matrix_map (ring_of_int (integer_mod_ring q)) t))
               (SND(ml_line_pairs_base q)) = SND(ml_line_pairs_base q)} =
         cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M))) INTER
         cohcarrier_gamma0_upper q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ml_line_pairs_base; COHCARRIER_GAMMA_H_TOP] THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 M subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`]
      COHCARRIER_GAMMA_H_SUBGROUP) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                 `q:num`; `integer_ring`] MLSHAP_P1_FACTS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  ASM_SIMP_TAC[MLSHAP_PRE_H_TOP; COHCARRIER_GAMMA_H_TOP] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `q:num` MLSHAP_LINE2) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                 `q:num`; `1`] MLSHAP_GAMMA_UPPER_TRANSITIVE) THEN
  ASM_REWRITE_TAC[DIVIDES_ONE; COHCARRIER_GAMMA_H_TOP;
                  CARRIER_SUBGROUP_OF] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_1]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!L. L IN cuspidal_projline q
        ==> ?t. t IN congruence_subgroup_0 M /\
                IMAGE
                 (ring_matrix_vector_mul (integer_mod_ring q)
                   (ring_matrix_map (ring_of_int (integer_mod_ring q)) t))
                 {v:int^2 | ring_vector (integer_mod_ring q) v /\
                      v$2 = ring_0 (integer_mod_ring q)} = L`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (congruence_subgroup_0 M)`;
      `cuspidal_projline q`;
      `\(gg:int^2^2) L. IMAGE
               (ring_matrix_vector_mul (integer_mod_ring q)
                 (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg))
               (L:int^2->bool)`;
      `{v:int^2 | ring_vector (integer_mod_ring q) v /\
            v$2 = ring_0 (integer_mod_ring q)}`;
      `IMAGE
        (ring_matrix_vector_mul (integer_mod_ring q)
          (ring_matrix_map (ring_of_int (integer_mod_ring q))
            (ring_mat2 (&0) (-- &1) (&1) (&0))))
        {v:int^2 | ring_vector (integer_mod_ring q) v /\
             v$2 = ring_0 (integer_mod_ring q)}`]
     MLXU_TRANSITIVE_BASE) THEN
    ASM_REWRITE_TAC[];
    SUBST1_TAC(ARITH_RULE `q * M = M * q`) THEN ASM SET_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; cohcarrier_gamma0_upper] THEN
    X_GEN_TAC `t:int^2^2` THEN
    ASM_CASES_TAC `t IN congruence_subgroup_0 M` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(t:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MLSHAP_LINE2_FIX_EQ]]);;

(* ========================================================================= *)
(* 2. THE CROSSED HOMOMORPHISM OF A BASE LINE. For a line x0 whose           *)
(* stabilizer in Gamma_0(M) is h, and a homomorphism c of h to Gamma_0(M),   *)
(* there is a crossed homomorphism f of Gamma_0(M) to the functions on the   *)
(* lines with f(s)(x0) = y(c s) on h; the sum of the values of f(g) is the   *)
(* transfer of y o c from h to Gamma_0(M) at g.                              *)
(* ========================================================================= *)

let MLXU_LINE_COCYCLE = mlxi_prove
 (`!(k:A ring) M q x0 h c y.
     ~(M = 0) /\ prime q /\ ~(q divides M) /\
     x0 IN cuspidal_projline q /\
     (!L. L IN cuspidal_projline q
          ==> ?t. t IN cohcarrier_gamma_h M
                         (group_carrier(unit_group(integer_mod_ring M))) /\
                  IMAGE
                   (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q)) t))
                   x0 = L) /\
     {t | t IN cohcarrier_gamma_h M
                 (group_carrier(unit_group(integer_mod_ring M))) /\
          IMAGE
           (ring_matrix_vector_mul (integer_mod_ring q)
             (ring_matrix_map (ring_of_int (integer_mod_ring q)) t))
           x0 = x0} = h /\
     h subgroup_of
     subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M
         (group_carrier(unit_group(integer_mod_ring M)))) /\
     group_homomorphism
      (subgroup_generated (special_linear_group integer_ring) h,
       subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M)))))
      c /\
     y IN group_carrier(FST(cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M))) (ring_module k)))
     ==> ?f. f IN crossed_homomorphisms
                   (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M
                       (group_carrier(unit_group(integer_mod_ring M)))))
                   (product_module (cuspidal_projline q)
                     (\L:int^2->bool. ring_module k))
                   (ml_red_act q (cuspidal_ind q k)) /\
             (!s. s IN h ==> f s x0 = y (c s)) /\
             (!g. g IN cohcarrier_gamma_h M
                        (group_carrier(unit_group(integer_mod_ring M)))
                  ==> ring_sum k (cuspidal_projline q) (f g) =
                      cohcarrier_cores M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        h c (ring_module k) y g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLXU_LINES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "car" (CONJUNCT1 th) THEN
                       LABEL_TAC "act" (CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                 `q:num`; `k:A ring`] MLSHAP_P1_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "car" (fun c0 ->
    LABEL_TAC "af" (REWRITE_RULE[c0] (el 2 (CONJUNCTS th))))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `y:int^2^2->A` (concl th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`;
                 `group_carrier(unit_group(integer_mod_ring M))`;
                 `ring_module (k:A ring)`] CARRIER_COHCARRIER_H1) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M
        (group_carrier(unit_group(integer_mod_ring M))))`;
    `h:int^2^2->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated
       (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M)))))
       h,
      FST(ring_module (k:A ring)))
     (RESTRICTION h (\s. (y:int^2^2->A) (c s)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
    SUBGOAL_THEN
     `(\s. (y:int^2^2->A) (c s)) = y o (c:int^2^2->int^2^2)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M
         (group_carrier(unit_group(integer_mod_ring M))))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M
        (group_carrier(unit_group(integer_mod_ring M))))`;
    `cuspidal_projline q`;
    `\(gg:int^2^2) (L:int^2->bool).
        IMAGE
         (ring_matrix_vector_mul (integer_mod_ring q)
           (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg))
         L`;
    `x0:int^2->bool`;
    `ml_red_act q (cuspidal_ind q (k:A ring))`;
    `RESTRICTION (h:int^2^2->bool) (\s. (y:int^2^2->A) (c s))`]
   MLSHAP_PERM_EVAL_SURJECTIVE) THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->(int^2->bool)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
  EXISTS_TAC `f:int^2^2->(int^2->bool)->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_CORES_APPLY] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M
        (group_carrier(unit_group(integer_mod_ring M))))`;
    `cuspidal_projline q`;
    `\(gg:int^2^2) (L:int^2->bool).
        IMAGE
         (ring_matrix_vector_mul (integer_mod_ring q)
           (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg))
         L`;
    `x0:int^2->bool`;
    `ml_red_act q (cuspidal_ind q (k:A ring))`;
    `f:int^2^2->(int^2->bool)->A`; `g:int^2^2`]
   MLSHR_ORBIT_SUM_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CUSPIDAL_PROJLINE_FINITE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `xc:int^2^2->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M
        (group_carrier(unit_group(integer_mod_ring M))))`;
    `h:int^2^2->bool`; `g:int^2^2`; `xc:int^2^2->bool`]
   GROUP_TRANSFER_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The two base lines: F1 at the first with the lower conjugation, F2 at     *)
(* the second with the upper one; both sums are T_q y.                       *)

let MLXU_TWO_COCYCLES = mlxi_prove
 (`!(k:A ring) M q y.
     ~(M = 0) /\ prime q /\ ~(q divides M) /\
     y IN group_carrier(FST(cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M))) (ring_module k)))
     ==> ?f1 f2.
           f1 IN crossed_homomorphisms
                  (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M
                      (group_carrier(unit_group(integer_mod_ring M)))))
                  (product_module (cuspidal_projline q)
                    (\L:int^2->bool. ring_module k))
                  (ml_red_act q (cuspidal_ind q k)) /\
           f2 IN crossed_homomorphisms
                  (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M
                      (group_carrier(unit_group(integer_mod_ring M)))))
                  (product_module (cuspidal_projline q)
                    (\L:int^2->bool. ring_module k))
                  (ml_red_act q (cuspidal_ind q k)) /\
           (!s. s IN cohcarrier_gamma_h M
                       (group_carrier(unit_group(integer_mod_ring M))) INTER
                     congruence_subgroup_0 (q * M)
                ==> f1 s (FST(ml_line_pairs_base q)) =
                    y (cohcarrier_conj_lower q s)) /\
           (!s. s IN cohcarrier_gamma_h M
                       (group_carrier(unit_group(integer_mod_ring M))) INTER
                     cohcarrier_gamma0_upper q
                ==> f2 s (SND(ml_line_pairs_base q)) =
                    y (cohcarrier_conj_upper q s)) /\
           (!g. g IN cohcarrier_gamma_h M
                      (group_carrier(unit_group(integer_mod_ring M)))
                ==> ring_sum k (cuspidal_projline q) (f1 g) =
                    cohcarrier_hecke_t M
                      (group_carrier(unit_group(integer_mod_ring M))) q
                      (ring_module k) y g) /\
           (!g. g IN cohcarrier_gamma_h M
                      (group_carrier(unit_group(integer_mod_ring M)))
                ==> ring_sum k (cuspidal_projline q) (f2 g) =
                    cohcarrier_hecke_t M
                      (group_carrier(unit_group(integer_mod_ring M))) q
                      (ring_module k) y g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLXU_LINES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(unit_group(integer_mod_ring M)) subgroup_of
    unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `q:num`; `FST(ml_line_pairs_base q)`;
    `cohcarrier_gamma_h M
       (group_carrier(unit_group(integer_mod_ring M))) INTER
     congruence_subgroup_0 (q * M)`;
    `cohcarrier_conj_lower q`; `y:int^2^2->A`] MLXU_LINE_COCYCLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF;
                 COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:int^2^2->(int^2->bool)->A`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `q:num`; `SND(ml_line_pairs_base q)`;
    `cohcarrier_gamma_h M
       (group_carrier(unit_group(integer_mod_ring M))) INTER
     cohcarrier_gamma0_upper q`;
    `cohcarrier_conj_upper q`; `y:int^2^2->A`] MLXU_LINE_COCYCLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 COHCARRIER_CONJ_UPPER_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:int^2^2->(int^2->bool)->A`
    STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`f1:int^2^2->(int^2->bool)->A`; `f2:int^2^2->(int^2->bool)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THENL
   [REWRITE_TAC[GSYM cohcarrier_hecke_lower] THEN AP_THM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `q:num`; `ring_additive_group (k:A ring)`;
      `ring_mul (k:A ring)`; `y:int^2^2->A`]
     COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_PRIME) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COHCARRIER_HECKE_T_CORES]]);;

(* ========================================================================= *)
(* 3. THE CENTRAL ELEMENT ON THE FUNCTIONS THAT COME FROM THE LINES. The     *)
(* pull-backs along the two projections of the pairs of lines to the lines   *)
(* are maps of modules of GL2(Z/q); on a sum a(first line) + b(second line)  *)
(* with sum a + sum b = 0 the central element is the scalar #H (q + 1).      *)
(* ========================================================================= *)

let MLXU_PULLBACK_HOMS = prove
 (`!(k:A ring) q.
     prime q
     ==> group_module k (general_linear_group (integer_mod_ring q))
           (product_module (ml_line_pairs q)
             (\x:(int^2->bool)#(int^2->bool). ring_module k))
           (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) /\
         group_module_homomorphism k
           (general_linear_group (integer_mod_ring q))
           (product_module (cuspidal_projline q)
             (\L:int^2->bool. ring_module k),
            product_module (ml_line_pairs q)
             (\x:(int^2->bool)#(int^2->bool). ring_module k))
           (cuspidal_ind q k,
            mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
           (\fn. RESTRICTION (ml_line_pairs q) (\x. fn (FST x))) /\
         group_module_homomorphism k
           (general_linear_group (integer_mod_ring q))
           (product_module (cuspidal_projline q)
             (\L:int^2->bool. ring_module k),
            product_module (ml_line_pairs q)
             (\x:(int^2->bool)#(int^2->bool). ring_module k))
           (cuspidal_ind q k,
            mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
           (\fn. RESTRICTION (ml_line_pairs q) (\x. fn (SND x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_action (general_linear_group (integer_mod_ring q))
      (ml_line_pairs q) (mgs_pairs_act q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[mgs_pairs_act] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`;
                   `general_linear_group (integer_mod_ring q)
                    :(int^2^2)group`;
                   `\x:int^2^2. x`] MLSHAP_PAIRS_GROUP_ACTION) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`1`; `group_carrier(unit_group(integer_mod_ring 1))`; `q:num`;
      `ml_line_pairs q`; `mgs_pairs_act q`; `k:A ring`]
     MLSHP_GSET_FACTS) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `ml_line_pairs q`; `cuspidal_projline q`; `mgs_pairs_act q`;
      `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
       :int^2^2->((int^2->bool)#(int^2->bool)->A)
        ->((int^2->bool)#(int^2->bool)->A)`;
      `cuspidal_ind q (k:A ring)`;
      `FST:(int^2->bool)#(int^2->bool)->(int^2->bool)`]
     PERMUTATION_PULLBACK_HOMOMORPHISM);
    MP_TAC(ISPECL
     [`k:A ring`;
      `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `ml_line_pairs q`; `cuspidal_projline q`; `mgs_pairs_act q`;
      `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
       :int^2^2->((int^2->bool)#(int^2->bool)->A)
        ->((int^2->bool)#(int^2->bool)->A)`;
      `cuspidal_ind q (k:A ring)`;
      `SND:(int^2->bool)#(int^2->bool)->(int^2->bool)`]
     PERMUTATION_PULLBACK_HOMOMORPHISM)] THEN
  ASM_REWRITE_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[mgs_fun_act; cuspidal_ind; MLSHAP_GL_INV; mgs_pairs_act;
              ml_line_pairs; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let MLXU_ELT_PULLBACKS = prove
 (`!(k:A ring) p q fa fb.
     prime q /\
     fa IN group_carrier(FST(product_module (cuspidal_projline q)
                               (\L:int^2->bool. ring_module k))) /\
     fb IN group_carrier(FST(product_module (cuspidal_projline q)
                               (\L:int^2->bool. ring_module k))) /\
     ring_add k (ring_sum k (cuspidal_projline q) fa)
                (ring_sum k (cuspidal_projline q) fb) = ring_0 k
     ==> ml_xi_elt k p q
           (RESTRICTION (ml_line_pairs q)
             (\x. ring_add k (fa (FST x)) (fb (SND x)))) =
         RESTRICTION (ml_line_pairs q)
           (\x. ring_mul k
                 (ring_of_num k (CARD(ml_xi_units p q) * (q + 1)))
                 (ring_add k (fa (FST x)) (fb (SND x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] MLXU_PULLBACK_HOMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gm")
   (CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2"))) THEN
  SUBGOAL_THEN
   `field(integer_mod_ring q) /\ FINITE(ring_carrier(integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING] THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q`; `ml_xi_units p q`;
    `product_module (ml_line_pairs q)
       (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring))`;
    `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
     :int^2^2->((int^2->bool)#(int^2->bool)->A)
      ->((int^2->bool)#(int^2->bool)->A)`]
   GL2_AFFINE_SUM_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ML_XI_UNITS_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ml_xi_elt; group_module_homomorphism;
              MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
  DISCH_THEN(LABEL_TAC "add" o el 3 o CONJUNCTS o CONJUNCT1 o CONJUNCT1) THEN
  SUBGOAL_THEN
   `RESTRICTION (ml_line_pairs q) (\x. (fa:(int^2->bool)->A) (FST x)) IN
    group_carrier(FST(product_module (ml_line_pairs q)
       (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring)))) /\
    RESTRICTION (ml_line_pairs q) (\x. (fb:(int^2->bool)->A) (SND x)) IN
    group_carrier(FST(product_module (ml_line_pairs q)
       (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "h1" (MP_TAC o REWRITE_RULE
       [group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
        group_homomorphism; SUBSET; FORALL_IN_IMAGE]);
      USE_THEN "h2" (MP_TAC o REWRITE_RULE
       [group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
        group_homomorphism; SUBSET; FORALL_IN_IMAGE])] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q`; `ml_xi_units p q`;
    `product_module (cuspidal_projline q)
       (\L:int^2->bool. ring_module (k:A ring))`;
    `product_module (ml_line_pairs q)
       (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring))`;
    `cuspidal_ind q (k:A ring)`;
    `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
     :int^2^2->((int^2->bool)#(int^2->bool)->A)
      ->((int^2->bool)#(int^2->bool)->A)`;
    `\fn:(int^2->bool)->A. RESTRICTION (ml_line_pairs q) (\x. fn (FST x))`;
    `fa:(int^2->bool)->A`] GL2_AFFINE_SUM_NATURAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ML_XI_UNITS_SUBGROUP; GROUP_MODULE_CUSPIDAL_IND];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ml_xi_elt] THEN
  ASM_SIMP_TAC[GL2_AFFINE_SUM_PROJLINE; ML_XI_UNITS_SUBGROUP] THEN
  DISCH_THEN(LABEL_TAC "na" o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q`; `ml_xi_units p q`;
    `product_module (cuspidal_projline q)
       (\L:int^2->bool. ring_module (k:A ring))`;
    `product_module (ml_line_pairs q)
       (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring))`;
    `cuspidal_ind q (k:A ring)`;
    `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
     :int^2^2->((int^2->bool)#(int^2->bool)->A)
      ->((int^2->bool)#(int^2->bool)->A)`;
    `\fn:(int^2->bool)->A. RESTRICTION (ml_line_pairs q) (\x. fn (SND x))`;
    `fb:(int^2->bool)->A`] GL2_AFFINE_SUM_NATURAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ML_XI_UNITS_SUBGROUP; GROUP_MODULE_CUSPIDAL_IND];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ml_xi_elt] THEN
  ASM_SIMP_TAC[GL2_AFFINE_SUM_PROJLINE; ML_XI_UNITS_SUBGROUP] THEN
  DISCH_THEN(LABEL_TAC "nb" o SYM) THEN
  SUBGOAL_THEN
   `RESTRICTION (ml_line_pairs q)
      (\x. ring_add k ((fa:(int^2->bool)->A) (FST x)) (fb (SND x))) =
    group_mul (FST(product_module (ml_line_pairs q)
       (\x:(int^2->bool)#(int^2->bool). ring_module (k:A ring))))
     (RESTRICTION (ml_line_pairs q) (\x. fa (FST x)))
     (RESTRICTION (ml_line_pairs q) (\x. fb (SND x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2(CONJUNCT2 MLXI_FUN_CLAUSES)] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  USE_THEN "add" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 MLXI_FUN_CLAUSES);
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FST(x:(int^2->bool)#(int^2->bool)) IN cuspidal_projline q /\
    SND x IN cuspidal_projline q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:(int^2->bool)#(int^2->bool)) IN ml_line_pairs q` THEN
    REWRITE_TAC[ml_line_pairs; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; RING_OF_NUM_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `!(k:A ring) H Q1 Qm a b sa sb.
     H IN ring_carrier k /\ Q1 IN ring_carrier k /\ Qm IN ring_carrier k /\
     a IN ring_carrier k /\ b IN ring_carrier k /\
     sa IN ring_carrier k /\ sb IN ring_carrier k /\
     ring_add k sa sb = ring_0 k
     ==> ring_add k
          (ring_mul k H (ring_add k (ring_mul k Q1 a) (ring_mul k Qm sa)))
          (ring_mul k H (ring_add k (ring_mul k Q1 b) (ring_mul k Qm sb))) =
         ring_mul k (ring_mul k H Q1) (ring_add k a b)`) THEN
  ASM_REWRITE_TAC[RING_SUM; RING_OF_NUM; RING_OF_INT] THEN
  ASM_MESON_TAC[MLXI_FUN_CLAUSES]);;

(* ========================================================================= *)
(* 4. THE CROSSED HOMOMORPHISM TO THE FUNCTIONS ON THE PAIRS OF LINES.       *)
(* From crossed homomorphisms f1, f2 to the functions on the lines, a        *)
(* scalar c and a homomorphism t to the additive group of k:                 *)
(*        g |-> ((L,L') |-> f1(g)(L) + (c f2(g)(L') - t(g))).                *)
(* ========================================================================= *)

let MLXU_SUM_COCYCLE = prove
 (`!(k:A ring) M q f1 f2 (t:int^2^2->A) c.
     ~(M = 0) /\ prime q /\ ~(q divides M) /\
     f1 IN crossed_homomorphisms
            (subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M)))))
            (product_module (cuspidal_projline q)
              (\L:int^2->bool. ring_module k))
            (ml_red_act q (cuspidal_ind q k)) /\
     f2 IN crossed_homomorphisms
            (subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M)))))
            (product_module (cuspidal_projline q)
              (\L:int^2->bool. ring_module k))
            (ml_red_act q (cuspidal_ind q k)) /\
     c IN ring_carrier k /\
     (!g. g IN cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M)))
          ==> t g IN ring_carrier k) /\
     (!g h. g IN cohcarrier_gamma_h M
                  (group_carrier(unit_group(integer_mod_ring M))) /\
            h IN cohcarrier_gamma_h M
                  (group_carrier(unit_group(integer_mod_ring M)))
            ==> t (group_mul
                    (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h M
                        (group_carrier(unit_group(integer_mod_ring M)))))
                    g h) =
                ring_add k (t g) (t h))
     ==> RESTRICTION
          (cohcarrier_gamma_h M
            (group_carrier(unit_group(integer_mod_ring M))))
          (\g. RESTRICTION (ml_line_pairs q)
                (\x. ring_add k (f1 g (FST x))
                       (RESTRICTION (cuspidal_projline q)
                         (\L. ring_sub k (ring_mul k c (f2 g L)) (t g))
                         (SND x)))) IN
         crossed_homomorphisms
          (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M
              (group_carrier(unit_group(integer_mod_ring M)))))
          (product_module (ml_line_pairs q)
            (\x:(int^2->bool)#(int^2->bool). ring_module k))
          (ml_red_act q
            (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLXU_LINES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "car" (CONJUNCT1 th) THEN
    LABEL_TAC "act" (REWRITE_RULE[group_action; CONJUNCT1 th]
                      (CONJUNCT1(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                 `q:num`; `k:A ring`] MLSHAP_P1_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "car" (fun c0 ->
    LABEL_TAC "afl" (REWRITE_RULE[c0] (el 2 (CONJUNCTS th))))) THEN
  SUBGOAL_THEN
   `group_action (general_linear_group (integer_mod_ring q))
      (ml_line_pairs q) (mgs_pairs_act q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[mgs_pairs_act] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`;
                   `general_linear_group (integer_mod_ring q)
                    :(int^2^2)group`;
                   `\x:int^2^2. x`] MLSHAP_PAIRS_GROUP_ACTION) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`; `q:num`;
    `ml_line_pairs q`; `mgs_pairs_act q`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "car" (fun c0 ->
    LABEL_TAC "gax" (REWRITE_RULE[group_action; c0; mgs_pairs_act]
                      (CONJUNCT1 th)) THEN
    LABEL_TAC "afx" (REWRITE_RULE[c0] (CONJUNCT1(CONJUNCT2 th))))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `f2:int^2^2->(int^2->bool)->A` (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `f1:int^2^2->(int^2->bool)->A` (concl th))) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2 MLXI_FUN_CLAUSES)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "r1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "m2") (LABEL_TAC "r2"))) THEN
  SUBGOAL_THEN
   `(!g L. g IN cohcarrier_gamma_h M
                  (group_carrier(unit_group(integer_mod_ring M))) /\
           L IN cuspidal_projline q
           ==> (f1:int^2^2->(int^2->bool)->A) g L IN ring_carrier k) /\
    (!g L. g IN cohcarrier_gamma_h M
                  (group_carrier(unit_group(integer_mod_ring M))) /\
           L IN cuspidal_projline q
           ==> (f2:int^2^2->(int^2->bool)->A) g L IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MLXI_FUN_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ml_line_pairs q
        ==> FST x IN cuspidal_projline q /\ SND x IN cuspidal_projline q`
  (LABEL_TAC "fs") THENL
   [REWRITE_TAC[ml_line_pairs; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "car" (fun th ->
    REWRITE_TAC[th; RESTRICTION_IN_EXTENSIONAL]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 MLXI_FUN_CLAUSES)) THEN
    X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    USE_THEN "fs" (MP_TAC o SPEC `x:(int^2->bool)#(int^2->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_ADD; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M
        (group_carrier(unit_group(integer_mod_ring M))))`;
    `g:int^2^2`; `h:int^2^2`] GROUP_MUL) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M
        (group_carrier(unit_group(integer_mod_ring M))))`;
    `g:int^2^2`] GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "afx" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  USE_THEN "fs" (MP_TAC o SPEC `x:(int^2->bool)#(int^2->bool)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "act" (fun th ->
    MP_TAC(SPECL
     [`group_inv
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M
            (group_carrier(unit_group(integer_mod_ring M))))) g`;
      `FST(x:(int^2->bool)#(int^2->bool))`] (CONJUNCT1 th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "act" (fun th ->
    MP_TAC(SPECL
     [`group_inv
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M
            (group_carrier(unit_group(integer_mod_ring M))))) g`;
      `SND(x:(int^2->bool)#(int^2->bool))`] (CONJUNCT1 th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "gax" (fun th ->
    MP_TAC(SPECL
     [`group_inv
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M
            (group_carrier(unit_group(integer_mod_ring M))))) g`;
      `x:(int^2->bool)#(int^2->bool)`] (CONJUNCT1 th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; mgs_pairs_act] THEN
  MATCH_MP_TAC(RING_RULE
   `!(k:A ring) c a1 a2 b1 b2 t1 t2.
     c IN ring_carrier k /\ a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
     b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
     t1 IN ring_carrier k /\ t2 IN ring_carrier k
     ==> ring_add k (ring_add k a1 a2)
          (ring_sub k (ring_mul k c (ring_add k b1 b2)) (ring_add k t1 t2)) =
         ring_add k
          (ring_add k a1 (ring_sub k (ring_mul k c b1) t1))
          (ring_add k a2 (ring_sub k (ring_mul k c b2) t2))`) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 5. THE RAISED CLASS AS A RESTRICTION. The values of up y, and the         *)
(* crossed homomorphism of section 4 at c = q and t = T_q y, whose           *)
(* restriction to Gamma_0(M q^2) is up y.                                    *)
(* ========================================================================= *)

let MLXU_UP_APPLY = prove
 (`!(k:A ring) M q (y:int^2^2->A).
     mlrsq_up k M q (ring_module k) y =
     RESTRICTION
      (cohcarrier_gamma_h (M * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (M * q EXP 2)))))
      (\z. ring_add k
            (ring_add k
              (ring_mul k (ring_of_num k q) (y (cohcarrier_conj_lower 1 z)))
              (ring_neg k
                (cohcarrier_hecke_t M
                  (group_carrier(unit_group(integer_mod_ring M))) q
                  (ring_module k) y (cohcarrier_conj_lower q z))))
            (y (cohcarrier_conj_lower (q EXP 2) z)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mlrsq_up; cohcarrier_i_deg; ring_module; COHCARRIER_H1_OPS;
              group_div] THEN
  REWRITE_TAC[cohcarrier_h1; SUBGROUP_GENERATED; product_module;
              PRODUCT_GROUP; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION; o_THM]);;

let MLXU_H1_VALUES = prove
 (`!(k:A ring) M f.
     f IN group_carrier(FST(cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M))) (ring_module k)))
     ==> (!g. g IN cohcarrier_gamma_h M
                     (group_carrier(unit_group(integer_mod_ring M)))
              ==> f g IN ring_carrier k) /\
         (!g h. g IN cohcarrier_gamma_h M
                      (group_carrier(unit_group(integer_mod_ring M))) /\
                h IN cohcarrier_gamma_h M
                      (group_carrier(unit_group(integer_mod_ring M)))
                ==> f (group_mul
                        (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h M
                            (group_carrier(unit_group
                              (integer_mod_ring M)))))
                        g h) =
                    ring_add k (f g) (f h))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`;
                 `group_carrier(unit_group(integer_mod_ring M))`;
                 `ring_module (k:A ring)`] CARRIER_COHCARRIER_H1) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`]
    COHCARRIER_GAMMA_H_SUBGROUP) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  REWRITE_TAC[IN_ELIM_THM; group_homomorphism; ring_module;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MLXU_UP_RESTRICT = prove
 (`!(k:A ring) M q y f1 f2.
     ~(M = 0) /\ prime q /\ ~(q divides M) /\
     y IN group_carrier(FST(cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module k))) /\
     (!s. s IN cohcarrier_gamma_h M
                 (group_carrier(unit_group(integer_mod_ring M))) INTER
               congruence_subgroup_0 (q * M)
          ==> f1 s (FST(ml_line_pairs_base q)) =
              y (cohcarrier_conj_lower q s)) /\
     (!s. s IN cohcarrier_gamma_h M
                 (group_carrier(unit_group(integer_mod_ring M))) INTER
               cohcarrier_gamma0_upper q
          ==> f2 s (SND(ml_line_pairs_base q)) =
              y (cohcarrier_conj_upper q s))
     ==> ml_xi_restrict M q (ml_line_pairs_base q)
          (RESTRICTION
            (cohcarrier_gamma_h M
              (group_carrier(unit_group(integer_mod_ring M))))
            (\g. RESTRICTION (ml_line_pairs q)
                  (\x. ring_add k (f1 g (FST x))
                         (RESTRICTION (cuspidal_projline q)
                           (\L. ring_sub k
                                 (ring_mul k (ring_of_num k q) (f2 g L))
                                 (cohcarrier_hecke_t M
                                   (group_carrier(unit_group
                                     (integer_mod_ring M))) q
                                   (ring_module k) y g))
                           (SND x))))) =
         mlrsq_up k M q (ring_module k) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MLXU_UP_APPLY; ml_xi_restrict; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLRSQ_LEVEL_LE_SQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower 1 z IN
    cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))) /\
    cohcarrier_conj_lower q z IN
    cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))) /\
    cohcarrier_conj_lower (q EXP 2) z IN
    cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M)))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC
     [`M * q EXP 2`;
      `group_carrier(unit_group(integer_mod_ring (M * q EXP 2)))`] THEN
    ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; EXP_2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cq") ASSUME_TAC)) THEN
  USE_THEN "cq" (MP_TAC o REWRITE_RULE
   [COHCARRIER_GAMMA_H_TOP; congruence_subgroup_0; IN_ELIM_THM]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `q:num`; `q:num`;
    `group_carrier(unit_group(integer_mod_ring (M * q EXP 2)))`;
    `z:int^2^2`] MLXI_CONJ_LOWER_OFFDIAGONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower q z IN
    cohcarrier_gamma_h M
      (group_carrier(unit_group(integer_mod_ring M))) INTER
    congruence_subgroup_0 (q * M) /\
    cohcarrier_conj_lower q z IN
    cohcarrier_gamma_h M
      (group_carrier(unit_group(integer_mod_ring M))) INTER
    cohcarrier_gamma0_upper q`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER; congruence_subgroup_0; cohcarrier_gamma0_upper;
                    IN_ELIM_THM; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `coprime(a:int,b) /\ a divides x /\ b divides x
      ==> (a * b) divides x`) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&q divides (z:int^2^2)$2$1 /\ &(q * q) divides z$2$1`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `M * q EXP 2` (concl th) &&
      free_in `z:int^2^2` (concl th))) THEN
    REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; congruence_subgroup_0; IN_ELIM_THM;
                GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `y:int^2^2->A`] MLXU_H1_VALUES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `q:num`; `ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`;
    `y:int^2^2->A`] COHCARRIER_HECKE_T_IN_H1) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; CARRIER_SUBGROUP_OF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP MLXU_H1_VALUES) THEN
  MP_TAC(SPEC `q:num` MLSHAP_PAIRS_BASE_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLXU_LINES_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS)] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER;
               COHCARRIER_CONJ_LOWER_CONJ_LOWER_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `!(k:A ring) a b t c.
      a IN ring_carrier k /\ b IN ring_carrier k /\ t IN ring_carrier k /\
      c IN ring_carrier k
      ==> ring_add k a (ring_sub k (ring_mul k c b) t) =
          ring_add k (ring_add k (ring_mul k c b) (ring_neg k t)) a`) THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

(* ========================================================================= *)
(* 6. THE EIGENVECTOR. The central element at the values of the crossed      *)
(* homomorphism of section 5, and the operator at up y.                      *)
(* ========================================================================= *)

let MLXU_ELT_UP = prove
 (`!(k:A ring) p q fa fb t.
     prime q /\
     fa IN group_carrier(FST(product_module (cuspidal_projline q)
                               (\L:int^2->bool. ring_module k))) /\
     fb IN group_carrier(FST(product_module (cuspidal_projline q)
                               (\L:int^2->bool. ring_module k))) /\
     t IN ring_carrier k /\
     ring_sum k (cuspidal_projline q) fa = t /\
     ring_sum k (cuspidal_projline q) fb = t
     ==> ml_xi_elt k p q
           (RESTRICTION (ml_line_pairs q)
             (\x. ring_add k (fa (FST x))
                    (RESTRICTION (cuspidal_projline q)
                      (\L. ring_sub k (ring_mul k (ring_of_num k q) (fb L)) t)
                      (SND x)))) =
         RESTRICTION (ml_line_pairs q)
           (\x. ring_mul k
                 (ring_of_num k (CARD(ml_xi_units p q) * (q + 1)))
                 (ring_add k (fa (FST x))
                    (RESTRICTION (cuspidal_projline q)
                      (\L. ring_sub k (ring_mul k (ring_of_num k q) (fb L)) t)
                      (SND x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `q:num`; `fa:(int^2->bool)->A`;
    `RESTRICTION (cuspidal_projline q)
      (\L. ring_sub k (ring_mul k (ring_of_num k q)
                        ((fb:(int^2->bool)->A) L)) t)`]
   MLXU_ELT_PULLBACKS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!L. L IN cuspidal_projline q ==> (fb:(int^2->bool)->A) L IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[MLXI_FUN_CLAUSES]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 MLXI_FUN_CLAUSES)) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (cuspidal_projline q)
      (RESTRICTION (cuspidal_projline q)
        (\L. ring_sub k (ring_mul k (ring_of_num k q)
                          ((fb:(int^2->bool)->A) L)) t)) =
    ring_sub k (ring_mul k (ring_of_num k q) t)
               (ring_mul k (ring_add k (ring_of_num k q) (ring_1 k)) t)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (cuspidal_projline q)
        (\L. ring_sub k (ring_mul k (ring_of_num k q)
                          ((fb:(int^2->bool)->A) L)) t)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\L:int^2->bool. ring_mul k (ring_of_num k q)
                         ((fb:(int^2->bool)->A) L)`;
      `\L:int^2->bool. (t:A)`; `cuspidal_projline q`] RING_SUM_SUB) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CUSPIDAL_PROJLINE_FINITE; RING_MUL; RING_OF_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fb:(int^2->bool)->A`; `ring_of_num (k:A ring) q`;
      `cuspidal_projline q`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CUSPIDAL_PROJLINE_FINITE; RING_OF_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`; `cuspidal_projline q`]
      RING_SUM_CONST) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CUSPIDAL_PROJLINE_FINITE]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CUSPIDAL_PROJLINE_FINITE; RING_OF_NUM_ADD; RING_OF_NUM_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!(k:A ring) t c.
      t IN ring_carrier k /\ c IN ring_carrier k
      ==> ring_add k t
           (ring_sub k (ring_mul k c t)
                       (ring_mul k (ring_add k c (ring_1 k)) t)) =
          ring_0 k`) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let MLXU_RESTRICTION_IN = prove
 (`!s (f:B->C) x. x IN s ==> RESTRICTION s f x = f x`,
  SIMP_TAC[RESTRICTION]);;

let ML_XI_PRIME_UP = mlxi_prove
 (`!(k:A ring) p M q y.
     ~(M = 0) /\ prime q /\ ~(q divides M) /\
     y IN group_carrier(FST(cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M))) (ring_module k)))
     ==> ml_xi_prime k p M q (mlrsq_up k M q (ring_module k) y) =
         SND(cohcarrier_h1 (M * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
               (ring_module k))
           (ring_of_num k (CARD(ml_xi_units p q) * (q + 1)))
           (mlrsq_up k M q (ring_module k) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,M)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`; `y:int^2^2->A`]
    MLXU_TWO_COCYCLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:int^2^2->(int^2->bool)->A`
   (X_CHOOSE_THEN `f2:int^2^2->(int^2->bool)->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
       (CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2 (LABEL_TAC "e2")
         (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `q:num`; `ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`;
    `y:int^2^2->A`] COHCARRIER_HECKE_T_IN_H1) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; CARRIER_SUBGROUP_OF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MLXU_H1_VALUES) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `q:num`; `f1:int^2^2->(int^2->bool)->A`;
    `f2:int^2^2->(int^2->bool)->A`;
    `cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M))) q
       (ring_module (k:A ring)) y`;
    `ring_of_num (k:A ring) q`] MLXU_SUM_COCYCLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM]; DISCH_THEN(LABEL_TAC "gc")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `q:num`; `y:int^2^2->A`;
    `f1:int^2^2->(int^2->bool)->A`; `f2:int^2^2->(int^2->bool)->A`]
   MLXU_UP_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`M:num`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `k:A ring`; `ml_xi_elt (k:A ring) p q`]
   ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MG_S_PAIRS_TORUS; ML_XI_ELT_HOMOMORPHISM]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "gc" (fun g ->
    MP_TAC(CONJUNCT2(MATCH_MP (el 2 (CONJUNCTS th)) g)))) THEN
  REWRITE_TAC[ml_xi_prime] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(REWRITE_RULE[GSYM ring_module]
   (ISPECL [`M * q EXP 2`;
            `group_carrier(unit_group(integer_mod_ring (M * q EXP 2)))`;
            `ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`]
     COHCARRIER_H1_OPS)))] THEN
  REWRITE_TAC[ml_xi_restrict; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_conj_lower q z IN
    cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC
     [`M * q EXP 2`;
      `group_carrier(unit_group(integer_mod_ring (M * q EXP 2)))`] THEN
    ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MLSHAP_PAIRS_BASE_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`M:num`; `q:num`] MLXU_LINES_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "car" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `(f1:int^2^2->(int^2->bool)->A) (cohcarrier_conj_lower q z) IN
    group_carrier(FST(product_module (cuspidal_projline q)
                        (\L:int^2->bool. ring_module k))) /\
    (f2:int^2^2->(int^2->bool)->A) (cohcarrier_conj_lower q z) IN
    group_carrier(FST(product_module (cuspidal_projline q)
                        (\L:int^2->bool. ring_module k)))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "c1" (MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE
     [crossed_homomorphisms; IN_ELIM_THM]) THEN
    USE_THEN "c2" (MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE
     [crossed_homomorphisms; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `q:num`;
    `(f1:int^2^2->(int^2->bool)->A) (cohcarrier_conj_lower q z)`;
    `(f2:int^2^2->(int^2->bool)->A) (cohcarrier_conj_lower q z)`;
    `cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M))) q
       (ring_module (k:A ring)) y (cohcarrier_conj_lower q z)`]
   MLXU_ELT_UP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[MLXU_RESTRICTION_IN]);;

the_interface := ml_aut_xi_up_saved_interface;;
type_invention_error := ml_aut_xi_up_saved_tie;;
