(* ========================================================================= *)
(* Independence over the p-adic numbers of operators on the rational Tate    *)
(* module, from independence over the integers.                              *)
(*                                                                           *)
(* Let Xs be a finite set of elements of the Tate module of an abelian group *)
(* gr that are independent at level 1, and op i endomorphisms that act on Xs *)
(* by integer matrices N i. If the matrices N (t k), k in a finite set ks,   *)
(* are independent over the integers, then the operators y |-> op (t k) o y  *)
(* on the rational Tate module are independent over the p-adic numbers:      *)
(* RATIONAL_TATE_MODULE_OPERATORS_INDEPENDENT. The statement behind it is    *)
(* about any vector space over a field of characteristic 0:                  *)
(* MODULE_OPERATORS_INDEPENDENT_OF_INTEGER_MATRICES. This is the algebraic   *)
(* half of the statement that elements of a Hecke algebra which are          *)
(* independent over the integers as endomorphisms of a Jacobian stay         *)
(* independent on its rational Tate module.                                  *)
(* ========================================================================= *)

let mg_lat_indep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_tate.ml";;
type_invention_error := true;;

let mg_lat_indep_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms with integer matrices on an independent set: if the         *)
(* matrices are independent over the integers, the endomorphisms are         *)
(* independent over the field (characteristic 0).                            *)
(* ------------------------------------------------------------------------- *)

let MODULE_OPERATORS_INDEPENDENT_OF_INTEGER_MATRICES = prove
 (`!(l:L ring) (V:B group) (e:L->B->B) (Xs:B->bool) (ks:K->bool)
    (ps:K->B->B) (n:K->B->B->int).
        (field l /\ ring_char l = 0 /\ module l (V,e) /\ FINITE Xs /\
         module_independent l (V,e) Xs /\ FINITE ks /\
         (!k x. k IN ks /\ x IN Xs
                ==> ps k x =
                    group_sum V Xs (\y. e (ring_of_int l (n k x y)) y))) /\
        (!a:K->int.
            (!x y. x IN Xs /\ y IN Xs
                   ==> isum ks (\k. a k * n k x y) = &0)
            ==> !k. k IN ks ==> a k = &0)
        ==> !c:K->L.
              (!k. k IN ks ==> c k IN ring_carrier l) /\
              (!x. x IN Xs
                   ==> group_sum V ks (\k. e (c k) (ps k x)) = group_id V)
              ==> !k. k IN ks ==> c k = ring_0 l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun ii ->
    X_GEN_TAC `c:K->L` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    SUBGOAL_THEN
     `!x y. x IN Xs /\ y IN Xs
            ==> ring_sum l ks
                 (\k:K. ring_mul l (c k)
                          (ring_of_int l ((n:K->B->B->int) k x y))) =
                ring_0 (l:L ring)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`Xs:B->bool`;
        `\y:B. ring_sum (l:L ring) ks
                (\k:K. ring_mul l (c k)
                         (ring_of_int l ((n:K->B->B->int) k x y)))`] o
        CONJUNCT2 o GEN_REWRITE_RULE I [module_independent]) THEN
      ASM_REWRITE_TAC[SUBSET_REFL; RING_SUM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REMOVE_THEN "rel" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `group_sum V ks
         (\k:K. (e:L->B->B) (c k)
            (group_sum V Xs
              (\y:B. e (ring_of_int l ((n:K->B->B->int) k x y)) y)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:L ring`; `V:B group`; `e:L->B->B`; `ks:K->bool`; `Xs:B->bool`;
        `c:K->L`;
        `\(k:K) (y:B). ring_of_int (l:L ring) ((n:K->B->B->int) k x y)`;
        `\y:B. y`] MODULE_GROUP_SUM_SMUL_EXPAND) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INT] THEN ASM SET_TAC[];
        DISCH_THEN(ACCEPT_TAC o CONV_RULE(DEPTH_CONV BETA_CONV))];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `(Xs:B->bool) CROSS Xs`]
     (INST_TYPE [`:B#B`,`:D`] INT_INDEPENDENT_IMP_FIELD_INDEPENDENT)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ks:K->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\(k:K) (d:B#B). (n:K->B->B->int) k (FST d) (SND d)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    ANTS_TAC THENL [ACCEPT_TAC ii; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:K->L`) THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The same for the rational Tate module: operators op (t k) with integer    *)
(* matrices N (t k) on a Tate basis Xs.                                      *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_INTEGER_MATRIX = prove
 (`!(gr:A group) p (Xs:(num->A)->bool) (f:A->A) (x:num->A)
    (v:(num->A)->int).
        prime p /\ abelian_group gr /\ FINITE Xs /\
        Xs SUBSET group_carrier (tate_module gr p) /\
        (!m. f (x m) = group_sum gr Xs (\y. group_zpow gr (y m) (v y)))
        ==> (\m. f (x m)) =
            group_sum (FST(rational_tate_module gr p)) Xs
             (\y. SND(rational_tate_module gr p)
                    (ring_of_int (padic_number_field p) (v y)) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module (padic_number_field p) (rational_tate_module (gr:A group) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RATIONAL_TATE_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN Xs
        ==> (y:num->A) IN group_carrier (FST(rational_tate_module gr p))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `y:num->A`]
      TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `FST(rational_tate_module (gr:A group) p)`;
    `SND(rational_tate_module (gr:A group) p)`] MODULE_OF_INT_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(rational_tate_module gr p)) Xs
     (\y:num->A. group_zpow (FST(rational_tate_module gr p)) y
                   ((v:(num->A)->int) y)) m` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    AP_THM_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `Xs:(num->A)->bool`;
    `\y:num->A. group_zpow (FST(rational_tate_module gr p)) y
                  ((v:(num->A)->int) y)`; `m:num`]
   RATIONAL_TATE_MODULE_GROUP_SUM_COMPONENT) THEN
  ASM_SIMP_TAC[GROUP_ZPOW] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RATIONAL_TATE_MODULE_ZPOW]);;

let RATIONAL_TATE_MODULE_OPERATORS_INDEPENDENT = prove
 (`!(gr:A group) p (II:I->bool) (op:I->A->A) (Xs:(num->A)->bool)
    (N:I->(num->A)->(num->A)->int) (ks:K->bool) (t:K->I).
        (prime p /\ abelian_group gr /\ FINITE Xs /\
         Xs SUBSET group_carrier (tate_module gr p) /\
         (!c. (!x. x IN Xs ==> c x < p) /\
              group_sum gr Xs (\x. group_pow gr (x 1) (c x)) = group_id gr
              ==> !x. x IN Xs ==> c x = 0) /\
         FINITE ks /\ (!k. k IN ks ==> t k IN II) /\
         (!i x m. i IN II /\ x IN Xs
                  ==> op i (x m) =
                      group_sum gr Xs
                       (\y. group_zpow gr (y m) (N i x y)))) /\
        (!a:K->int.
            (!x y. x IN Xs /\ y IN Xs
                   ==> isum ks (\k. a k * N (t k) x y) = &0)
            ==> !k. k IN ks ==> a k = &0)
        ==> !c. (!k. k IN ks
                     ==> c k IN ring_carrier (padic_number_field p)) /\
                (!y. y IN group_carrier (FST(rational_tate_module gr p))
                     ==> group_sum (FST(rational_tate_module gr p)) ks
                          (\k. SND(rational_tate_module gr p) (c k)
                                 (\m. op (t k) (y m))) =
                         group_id (FST(rational_tate_module gr p)))
                ==> !k. k IN ks ==> c k = ring_0 (padic_number_field p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    MP_TAC) THEN
  SUBGOAL_THEN
   `field (padic_number_field p) /\ ring_char (padic_number_field p) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
      ASM_REWRITE_TAC[field_of_fractions] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      MATCH_MP_TAC PADIC_NUMBER_FIELD_CHAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (padic_number_field p) (rational_tate_module (gr:A group) p) /\
    module_independent (padic_number_field p)
      (rational_tate_module (gr:A group) p) Xs`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_RATIONAL_TATE_MODULE;
      MATCH_MP_TAC RATIONAL_TATE_MODULE_INDEPENDENT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN Xs
        ==> (x:num->A) IN group_carrier (FST(rational_tate_module gr p))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`]
      TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `Xs SUBSET group_carrier (tate_module (gr:A group) p)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:num->A`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. k IN ks /\ x IN Xs
          ==> (\m. (op:I->A->A) ((t:K->I) k) (x m)) =
              group_sum (FST(rational_tate_module gr p)) Xs
               (\y. SND(rational_tate_module gr p)
                      (ring_of_int (padic_number_field p)
                         ((N:I->(num->A)->(num->A)->int) (t k) x y)) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`gr:A group`; `p:num`; `Xs:(num->A)->bool`;
      `(op:I->A->A) ((t:K->I) k)`; `x:num->A`;
      `(N:I->(num->A)->(num->A)->int) ((t:K->I) k) x`]
     RATIONAL_TATE_MODULE_INTEGER_MATRIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun ii ->
    MP_TAC(ISPECL
     [`padic_number_field p`; `FST(rational_tate_module (gr:A group) p)`;
      `SND(rational_tate_module (gr:A group) p)`; `Xs:(num->A)->bool`;
      `ks:K->bool`;
      `\(k:K) (y:num->A) (m:num). (op:I->A->A) (t k) (y m)`;
      `\k:K. (N:I->(num->A)->(num->A)->int) (t k)`]
     MODULE_OPERATORS_INDEPENDENT_OF_INTEGER_MATRICES) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIR] THEN ACCEPT_TAC ii; ALL_TAC]) THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_lat_indep_saved_interface;;
type_invention_error := mg_lat_indep_saved_tie;;
