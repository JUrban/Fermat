(* ========================================================================= *)
(* Carrier Hecke operators as the modular-forms side Hecke operators.        *)
(*                                                                           *)
(* Theorems:                                                                 *)
(* - MAT2_MUL_RING_MAT2: a helper (group_mul of special_linear_group         *)
(* integer_ring).                                                            *)
(* - COHCARRIER_HECKE_T_EQ_COHOM1_HECKET.                                    *)
(* - COHOM1_HECKE_COMP_COEFF: the mf-side twin of                            *)
(* COHCARRIER_HECKE_T_COMP_COEFF (FLT/heckeopcomm.ml).                       *)
(* - COHCARRIER_HECKE_T_INT_BRIDGE: the coefficient bridge, Z-valued         *)
(* homomorphisms to O and to C; a helper.                                    *)
(*                                                                           *)
(* Local lemmas: the proof of COHCARRIER_HECKE_T_EQ_COHOM1_HECKET uses       *)
(* INDENTED local lets CHM_<X> (not exported).                               *)
(* CHM_H12: mat2 and int^2^2 facts; CHM_H3: reindexing a finite sum in an    *)
(* abelian group.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 7 theorems of this file are kept.    *)

needs "FLT/mf_heckecoh.ml";;
needs "FLT/heckeopcomm.ml";;
needs "FLT/mf_parlattice.ml";;
needs "FLT/mf_heckealgebra.ml";;
needs "FLT/cohparabolic.ml";;
needs "FLT/mf_unitroot.ml";;

(* ------------------------------------------------------------------------- *)
(* A. The matrices of congruence_subgroup_0 M written out by their entries,  *)
(* and their products. Helpers.                                              *)
(* ------------------------------------------------------------------------- *)

let MAT2_MUL_RING_MAT2 =
  prove
   (`!(x:mat2) (y:mat2). ring_matrix_mul integer_ring x y =
          group_mul (special_linear_group integer_ring) x y`,
    REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT;
                SPECIAL_LINEAR_GROUP_INTEGER_MAT2; GSYM RING_MAT2_EXPAND]);;

(* ------------------------------------------------------------------------- *)
(* B. The carrier Hecke operator cohcarrier_hecke_t at a prime l not         *)
(* dividing M (H = all units) is the modular-forms side cohom1_heckeT,       *)
(* through the dictionary of A.                                              *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_EQ_COHOM1_HECKET =
  let CHM_H8 = prove
   (`!l (m:int^2^2). ~(l = 0) /\ &l divides m$1$2
       ==> ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                    m =
           ring_matrix_mul integer_ring
               (cohcarrier_conj_upper l m)
                    (ring_mat2 (&1) (&0) (&0) (&l):mat2)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `q:int`)) THEN
    SUBST1_TAC(ISPEC `m:int^2^2` RING_MAT2_EXPAND) THEN
    ASM_SIMP_TAC[cohcarrier_conj_upper; RING_MAT2_COMPONENT;
                 INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
                 INT_DIV_MUL; INT_OF_NUM_EQ] THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING) in
  let CHM_H1 = prove
   (`!x1 x2 x3 x4 y1 y2 y3 y4 a b d.
       ~(a = 0) /\ ~(d = 0) /\
       ring_matrix_mul integer_ring (ring_mat2 x1 x2 x3 x4)
           (ring_mat2 (&a) (&b) (&0) (&d):mat2) =
       ring_matrix_mul integer_ring (ring_mat2 y1 y2 y3 y4)
           (ring_mat2 (&a) (&b) (&0) (&d):mat2)
       ==> ring_mat2 x1 x2 x3 x4 = ring_mat2 y1 y2 y3 y4`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; INT_MUL_RZERO; INT_ADD_RID;
                INT_EQ_MUL_RCANCEL; INT_OF_NUM_EQ] THEN
    ASM_CASES_TAC `(a:num) = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(d:num) = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x1:int) = y1` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x3:int) = y3` THEN
    ASM_REWRITE_TAC[INT_EQ_ADD_LCANCEL; INT_EQ_MUL_RCANCEL; INT_OF_NUM_EQ]) in
  let CHM_H1G = prove
   (`!(X:mat2) Y a b d.
       ~(a = 0) /\ ~(d = 0) /\
       ring_matrix_mul integer_ring X (ring_mat2 (&a) (&b) (&0) (&d):mat2) =
       ring_matrix_mul integer_ring Y (ring_mat2 (&a) (&b) (&0) (&d):mat2)
       ==> X = Y`,
    REWRITE_TAC[FORALL_MAT2] THEN MATCH_ACCEPT_TAC CHM_H1) in
  let CHM_H2 = prove
   (`!N n A M M' c.
       ~(n = 0) /\ A IN group_carrier modular_group /\ M IN hecke_matrices n /\
           M' IN hecke_matrices n /\
       c IN congruence_subgroup_0 N /\
           ring_matrix_mul integer_ring M A = ring_matrix_mul integer_ring c M'
       ==> hact n A M = M' /\ hcoc N n A M = c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `hact n A M = (M':mat2)` ASSUME_TAC THENL
     [REWRITE_TAC[hact] THEN MATCH_MP_TAC HNFREP_UNIQUE THEN
      EXISTS_TAC `c:mat2` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(c:mat2) IN congruence_subgroup_0 N` THEN
      SIMP_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `A:mat2`; `M:mat2`] HCOC) THEN
    ANTS_TAC THENL [EXISTS_TAC `c:mat2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `(M':mat2) IN hecke_matrices n` THEN
    REWRITE_TAC[IN_HECKE_MATRICES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((a:num) = 0) /\ ~((d:num) = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM MULT_EQ_0] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CHM_H1G THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `d:num`] THEN ASM_REWRITE_TAC[]) in
  let CHM_H3 = prove
   (`!(A:B group) (C:K->bool) (S:N->bool) (Psi:K->N) (p:K->K) (b:K->B)
      (L:K->B) (q:N->B).
       abelian_group A /\ FINITE C /\
       IMAGE Psi C = S /\
       (!X X'. X IN C /\ X' IN C /\ Psi X = Psi X' ==> X = X') /\
       IMAGE p C = C /\
       (!X X'. X IN C /\ X' IN C /\ p X = p X' ==> X = X') /\
       (!X. X IN C ==> b X IN group_carrier A /\ L X IN group_carrier A) /\
       (!X. X IN C
            ==> q(Psi(p X)) =
                group_mul A (group_inv A (b(p X))) (group_mul A (L X) (b X)))
       ==> group_sum A S q = group_sum A C L`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!X. X IN C ==> (p:K->K) X IN C` ASSUME_TAC THENL
     [X_GEN_TAC `X:K` THEN DISCH_TAC THEN
      UNDISCH_TAC `IMAGE (p:K->K) C = C` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `(p:K->K) X`) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXISTS_TAC `X:K` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_sum (A:B group) (S:N->bool) (q:N->B) =
                  group_sum A (C:K->bool) (\X. q((Psi:K->N)((p:K->K) X)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`A:B group`; `p:K->K`; `(q:N->B) o (Psi:K->N)`;
                     `C:K->bool`] GROUP_SUM_IMAGE) THEN
      MP_TAC(ISPECL [`A:B group`; `Psi:K->N`; `q:N->B`; `C:K->bool`]
        GROUP_SUM_IMAGE) THEN
      ASM_REWRITE_TAC[o_DEF] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_sum (A:B group) (C:K->bool)
      (\X. group_mul A (group_inv A ((b:K->B)((p:K->K) X)))
                       (group_mul A ((L:K->B) X) (b X)))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`A:B group`; `C:K->bool`;
      `\X. group_mul (A:B group) (group_inv A ((b:K->B)((p:K->K) X)))
                       (group_mul A ((L:K->B) X) (b X))`;
      `\X. group_inv (A:B group) ((b:K->B)((p:K->K) X))`;
      `\X:K. group_mul (A:B group) ((L:K->B) X) ((b:K->B) X)`]
      GROUP_SUM_ABELIAN_MUL_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; DISCH_THEN SUBST1_TAC]
        THEN
    MP_TAC(ISPECL [`A:B group`; `C:K->bool`;
      `\X:K. group_mul (A:B group) ((L:K->B) X) ((b:K->B) X)`;
      `L:K->B`; `b:K->B`] GROUP_SUM_ABELIAN_MUL_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `group_sum (A:B group) (C:K->bool)
                    (\X. group_inv A ((b:K->B)((p:K->K) X))) =
                  group_inv A (group_sum A C b)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`A:B group`; `C:K->bool`; `\X:K. (b:K->B)((p:K->K) X)`]
        GROUP_SUM_INV) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT] THEN REWRITE_TAC[pairwise] THEN
        REPEAT STRIP_TAC THEN UNDISCH_TAC `abelian_group (A:B group)` THEN
        REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`A:B group`; `p:K->K`; `b:K->B`; `C:K->bool`]
        GROUP_SUM_IMAGE) THEN
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (A:B group) (group_sum A (C:K->bool) (L:K->B))
                    (group_sum A C (b:K->B)) =
                  group_mul A (group_sum A C b) (group_sum A C L)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `abelian_group (A:B group)` THEN REWRITE_TAC[abelian_group]
         THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GROUP_SUM];
      ALL_TAC] THEN
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_SUM; GROUP_MUL_LINV;
             GROUP_MUL_LID]) in
  let CHM_H5 = prove
   (`!M l a b c d.
       prime l /\ ~(l divides M) /\ a * d - b * c = &1 /\ &M divides c
       ==> ?h N. h IN congruence_subgroup_0 M /\ N IN hecke_matrices l /\
                 ring_matrix_mul integer_ring
                     (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                     (ring_mat2 d (--b) (--c) a) =
                 ring_matrix_mul integer_ring h N`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN ASM_REWRITE_TAC[PRIME_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(M:num,l)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MP_TAC(SPECL
           [`l:num`; `ring_matrix_mul integer_ring
            (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                              (ring_mat2 (d:int) (--b) (--c) a)`] HNFREP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
      UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    ABBREV_TAC `Nh =
        hnfrep l
            (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                                       (ring_mat2 (d:int) (--b) (--c) a))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`h:mat2`; `Nh:mat2`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(Nh:mat2) IN hecke_matrices l` THEN
    REWRITE_TAC[IN_HECKE_MATRICES] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:num` (X_CHOOSE_THEN `b1:num`
      (X_CHOOSE_THEN `d1:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
    MP_TAC(ISPEC `h:mat2` (cases "mat2")) THEN
    DISCH_THEN(X_CHOOSE_THEN `h1:int` (X_CHOOSE_THEN `h2:int`
      (X_CHOOSE_THEN `h3:int` (X_CHOOSE_THEN `h4:int` SUBST_ALL_TAC)))) THEN
    SUBGOAL_THEN `coprime(&M:int,&a1)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM num_coprime] THEN MATCH_MP_TAC COPRIME_DIVISORS THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `l:num`] THEN
      ASM_REWRITE_TAC[DIVIDES_REFL] THEN UNDISCH_TAC `(a1:num) * d1 = l` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(rator(lhs(concl th))) =
      `(ring_matrix_mul integer_ring:mat2->mat2->mat2)`)) THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; INT_MUL_LZERO; INT_MUL_RZERO;
                INT_ADD_LID;
                INT_ADD_RID] THEN STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!m a h c l:int. coprime(m,a) /\ m divides c /\ l * --c = h * a
                      ==> m divides h`) THEN
    MAP_EVERY EXISTS_TAC [`&a1:int`; `c:int`; `&l:int`] THEN
    ASM_REWRITE_TAC[]) in
  let CHM_H6 = prove
   (`!(l:num) (a:int) (b:int) (c:int) (d:int) (a':int) (b':int) (c':int)
       (d':int)
      (h:mat2) (h':mat2) (N:mat2).
       a' * d' - b' * c' = &1 /\ ring_matrix_det integer_ring h' = &1 /\
       ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
           (ring_mat2 d (--b) (--c) a) =
       ring_matrix_mul integer_ring h N /\
       ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
           (ring_mat2 d' (--b') (--c') a') =
       ring_matrix_mul integer_ring h' N
       ==> &l divides (d * b' + --b * d')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!(D:mat2) (X:mat2) (Y:mat2) (U:mat2) (V:mat2) (W:mat2).
        ring_matrix_det integer_ring Y = &1 /\
            ring_matrix_det integer_ring V = &1 /\
        ring_matrix_mul integer_ring D (mat2_adj X) =
            ring_matrix_mul integer_ring U W /\
        ring_matrix_mul integer_ring D (mat2_adj Y) =
            ring_matrix_mul integer_ring V W
        ==> ring_matrix_mul integer_ring D
            (ring_matrix_mul integer_ring (mat2_adj X) Y) =
            ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring U (mat2_adj V)) D`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "hx") (LABEL_TAC "hy")))) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (U:mat2) (W:mat2)) (Y:mat2)` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "hx" (fun th -> REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC; th]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(W:mat2) =
           ring_matrix_mul integer_ring (mat2_adj V)
               (ring_matrix_mul integer_ring D (mat2_adj Y))`
      SUBST1_TAC THENL
       [REMOVE_THEN "hy" (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                     INTEGER_MATRIX_MUL_LID];
        REMOVE_THEN "hx" (K ALL_TAC) THEN REMOVE_THEN "hy" (K ALL_TAC) THEN
        ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                     INTEGER_MATRIX_MUL_RID]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(ring_mat2 (&1) (&0) (&0) (&l):mat2)`; `ring_mat2 (a:int) (b:int)
      (c:int) (d:int)`;
      `ring_mat2 (a':int) (b':int) (c':int) (d':int)`; `h:mat2`; `h':mat2`;
      `N:mat2`]) THEN
    ASM_REWRITE_TAC[mat2_adj; INTEGER_MATRIX_DET_MAT2] THEN
    SPEC_TAC(`ring_matrix_mul integer_ring (h:mat2) (mat2_adj h')`,`g:mat2`)
    THEN
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`g1:int`; `g2:int`; `g3:int`; `g4:int`] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `g2:int` THEN MP_TAC th) THEN
    CONV_TAC INT_RING) in
  let CHM_H7 = prove
   (`!(M:num) (l:num) (N:mat2).
       prime l /\ ~(l divides M) /\ N IN hecke_matrices l
       ==> ?(a:int) (b:int) (c:int) (d:int) (h:mat2).
             a * d - b * c = &1 /\ &M divides c /\
                 h IN congruence_subgroup_0 M /\
             ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                 (ring_mat2 d (--b) (--c) a) =
             ring_matrix_mul integer_ring h N`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `w:num`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          SUBST1_TAC))))))) THEN
    SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN ASM_REWRITE_TAC[PRIME_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:num) divides l` ASSUME_TAC THENL
     [REWRITE_TAC[divides] THEN EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:num) = 1 /\ (w:num) = l \/ (u:num) = l /\ (w:num) = 1`
    MP_TAC THENL
     [ASM_CASES_TAC `(l:num) divides u` THENL
       [DISJ2_TAC THEN
        SUBGOAL_THEN `(u:num) = l` SUBST_ALL_TAC THENL
         [ASM_REWRITE_TAC[GSYM DIVIDES_ANTISYM]; ALL_TAC] THEN
        UNDISCH_TAC `(l:num) * (w:num) = l` THEN
        REWRITE_TAC[ARITH_RULE `(l:num) * (w:num) = l <=> l * w = l * 1`] THEN
        ASM_REWRITE_TAC[EQ_MULT_LCANCEL];
        SUBGOAL_THEN `(u:num) = 1` SUBST_ALL_TAC THENL
         [SUBGOAL_THEN `coprime((l:num),(u:num))` MP_TAC THENL
           [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
          UNDISCH_TAC `(u:num) divides l` THEN
          REWRITE_TAC[GSYM DIVIDES_ONE] THEN CONV_TAC NUMBER_RULE;
          DISJ1_TAC THEN UNDISCH_TAC `1 * (w:num) = l` THEN ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
     [MAP_EVERY EXISTS_TAC
       [`&1:int`; `--(&v):int`; `&0:int`; `&1:int`;
        `(ring_matrix_1 integer_ring:mat2)`] THEN
      REWRITE_TAC[INTEGER_MATRIX_1_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
        INTEGER_RULE `!m:int. m divides &0 /\ m divides m /\ m divides --m`]
            THEN
      REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
      SUBGOAL_THEN `(v:num) = 0` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `(v:num) < 1` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `coprime((l:num),(M:num))` MP_TAC THENL
       [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
      REWRITE_TAC[num_coprime; int_coprime] THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:int` (X_CHOOSE_TAC `y0:int`)) THEN
      MAP_EVERY EXISTS_TAC
       [`&1:int`; `y0:int`; `--(&M):int`; `&l * (x0:int)`;
        `(ring_mat2 (x0:int) (--(y0:int)) (&M) (&l):mat2)`] THEN
      REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2;
                  MAT2_EQ;
        INTEGER_RULE `!m:int. m divides &0 /\ m divides m /\ m divides --m`]
            THEN
      REPEAT CONJ_TAC THEN
      UNDISCH_TAC `&l * (x0:int) + &M * (y0:int) = &1` THEN CONV_TAC INT_RING])
          in
  let CHM_H9 = prove
   (`!(D:mat2) (x:mat2) (y:mat2) (t:mat2) (Q:mat2) (G:mat2) (c:mat2)
      (c':mat2) (N:mat2) (N':mat2).
       ring_matrix_det integer_ring x = &1 /\
           ring_matrix_det integer_ring y = &1 /\
               ring_matrix_det integer_ring c' = &1 /\
       ring_matrix_mul integer_ring D (mat2_adj x) =
           ring_matrix_mul integer_ring c N /\
       ring_matrix_mul integer_ring D (mat2_adj y) =
           ring_matrix_mul integer_ring c' N' /\
       ring_matrix_mul integer_ring y t = ring_matrix_mul integer_ring G x /\
       ring_matrix_mul integer_ring D t = ring_matrix_mul integer_ring Q D
       ==> ring_matrix_mul integer_ring N' G =
           ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring (mat2_adj c')
                (ring_matrix_mul integer_ring Q c)) N`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(G:mat2) =
        ring_matrix_mul integer_ring (ring_matrix_mul integer_ring y (t:mat2))
            (mat2_adj x)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_RIGHT;
                   INTEGER_MATRIX_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(N':mat2) =
        ring_matrix_mul integer_ring (mat2_adj c')
            (ring_matrix_mul integer_ring D (mat2_adj y))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                   INTEGER_MATRIX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!Z:mat2. ring_matrix_mul integer_ring (mat2_adj y)
        (ring_matrix_mul integer_ring y Z) = Z`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                   INTEGER_MATRIX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!W:mat2. ring_matrix_mul integer_ring (D:mat2)
        (ring_matrix_mul integer_ring t W) =
            ring_matrix_mul integer_ring Q (ring_matrix_mul integer_ring D
        W)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC]; ALL_TAC] THEN
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[]) in
  let CHM_H10 = prove
   (`!(D:mat2) (x:mat2) (k:mat2) (h:mat2) (N:mat2) (Q:mat2).
       ring_matrix_mul integer_ring D (mat2_adj x) =
           ring_matrix_mul integer_ring h N /\
       ring_matrix_mul integer_ring D (mat2_adj k) =
           ring_matrix_mul integer_ring Q D
       ==> ring_matrix_mul integer_ring D
           (mat2_adj (ring_matrix_mul integer_ring x k)) =
               ring_matrix_mul integer_ring (ring_matrix_mul integer_ring Q h)
                   N`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[MAT2_ADJ_MUL] THEN REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_REWRITE_TAC[]) in
  let CHM_H11 = prove
   (`!(M:num) (x:int^2^2).
       x IN congruence_subgroup_0 M
       ==> x IN
           congruence_subgroup_0 M /\
           group_inv (special_linear_group integer_ring) x =
           mat2_adj x`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM;
                IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT;
                 IN_CONGRUENCE_SUBGROUP_0_MAT2; mat2_adj]) in
  let CHM_H12 = prove
   (`!(u:int^2^2) (v:int^2^2).
       group_mul (special_linear_group integer_ring) u v =
       ring_matrix_mul integer_ring u v`,
    REWRITE_TAC[FORALL_RING_MAT2; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                RING_MAT2_COMPONENT; INTEGER_MATRIX_MUL_MAT2]) in
  let CHM_CA = prove
   (`!(M:num) (l:num) (A:B group#(R->B->B)) (f:int^2^2->B) (g:int^2^2).
       g IN congruence_subgroup_0 M
       ==> cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M)))
             l A f g =
           group_sum (FST A)
            {left_coset
               (subgroup_generated (special_linear_group integer_ring)
                  (congruence_subgroup_0 M)) x
               (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l) |x|
             x IN congruence_subgroup_0 M}
            (\X. f(cohcarrier_conj_upper l
                    (group_transfer_element
                      (subgroup_generated (special_linear_group integer_ring)
                         (congruence_subgroup_0 M)) g X))) /\
           cohom1_heckeT M l (FST A) f g =
           group_sum (FST A) (hecke_matrices l)
            (\N. f(hcoc M l g N))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                     `l:num`; `A:B group#(R->B->B)`; `f:int^2^2->B`;
                     `g:int^2^2`] COHCARRIER_HECKE_T_APPLY) THEN
      ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP];
      REWRITE_TAC[cohom1_heckeT; cohom1_hecke] THEN
      ASM_SIMP_TAC[RESTRICTION; CHM_H11]]) in
  let CHM_CK = prove
   (`!(M:num) (l:num).
       (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l) subgroup_of
           (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M)) /\
       group_carrier (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M)) = congruence_subgroup_0 M`,
    REPEAT GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                     `l:num`] COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
      REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0]]) in
  let CHM_CB = prove
   (`!(M:num) (l:num) (X:int^2^2->bool).
       X IN {left_coset (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M)) x (congruence_subgroup_0 M INTER
           cohcarrier_gamma0_upper l) | x | x IN congruence_subgroup_0 M}
       ==> (@y. y IN X) IN X /\ (@y. y IN X) IN congruence_subgroup_0 M /\
           X = left_coset (subgroup_generated (special_linear_group
               integer_ring) (congruence_subgroup_0 M)) (@y. y IN X)
               (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
    SUBGOAL_THEN `(x:int^2^2) IN (left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
        (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l))` ASSUME_TAC
        THENL
     [MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[CHM_CK]; ALL_TAC]
         THEN
    SUBGOAL_THEN `(@y:int^2^2. y IN (left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
        (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l))) IN
        (left_coset (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 M)) x (congruence_subgroup_0 M INTER
        cohcarrier_gamma0_upper l))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\y:int^2^2. y IN (left_coset (subgroup_generated
         (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
         (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l))`;
         `x:int^2^2`] SELECT_AX) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!U:int^2^2. U IN (left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
        (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l)) ==> U IN
        congruence_subgroup_0 M /\ (left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
        (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l)) = left_coset
        (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 M)) U (congruence_subgroup_0 M INTER
        cohcarrier_gamma0_upper l)`
     (MP_TAC o SPEC `@y:int^2^2. y IN (left_coset (subgroup_generated
         (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
         (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l))`) THENL
     [X_GEN_TAC `U:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(U:int^2^2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
       [UNDISCH_TAC `(U:int^2^2) IN (left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
           (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l))` THEN
        REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT2(SPEC_ALL CHM_CK))] THEN
        MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[CHM_CK] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(subgroup_generated (special_linear_group integer_ring)
          (congruence_subgroup_0 M))`; `(congruence_subgroup_0 M INTER
          cohcarrier_gamma0_upper l)`; `x:int^2^2`; `U:int^2^2`] LEFT_COSETS_EQ)
          THEN
      ASM_REWRITE_TAC[CHM_CK] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(U:int^2^2) IN left_coset (subgroup_generated
          (special_linear_group integer_ring) (congruence_subgroup_0 M)) U
          (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l)` MP_TAC
          THENL
       [MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[CHM_CK];
        ASM SET_TAC[]];
      ASM_REWRITE_TAC[]]) in
  let CHM_CC = prove
   (`!(M:num) (l:num).
       prime l /\ ~(l divides M)
       ==> ?cc Psi. !X. X IN {left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
           (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l) | x | x IN
           congruence_subgroup_0 M}
                        ==> cc X IN congruence_subgroup_0 M /\
                            Psi X IN hecke_matrices l /\
                            ring_matrix_mul integer_ring
                                (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                                    (mat2_adj (@y:int^2^2. y IN X)) =
                            ring_matrix_mul integer_ring (cc X) (Psi X)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!X. ?c N. X IN {left_coset (subgroup_generated (special_linear_group
         integer_ring) (congruence_subgroup_0 M)) x (congruence_subgroup_0 M
         INTER cohcarrier_gamma0_upper l) | x | x IN congruence_subgroup_0 M}
                ==> c IN congruence_subgroup_0 M /\ N IN hecke_matrices l /\
                    ring_matrix_mul integer_ring
                        (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                            (mat2_adj (@y:int^2^2. y IN X))
                        = ring_matrix_mul integer_ring c N`
    MP_TAC THENL [ALL_TAC; REWRITE_TAC[SKOLEM_THM]] THEN
    X_GEN_TAC `X:int^2^2->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP CHM_CB) THEN
    SPEC_TAC(`(@y:int^2^2. y IN X)`, `x:int^2^2`) THEN X_GEN_TAC `x:int^2^2`
        THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
    `(x:int^2^2) IN congruence_subgroup_0 M` MP_TAC THENL
     [ASM_SIMP_TAC[CHM_H11]; ALL_TAC] THEN
    SUBST1_TAC(ISPEC `x:int^2^2` RING_MAT2_EXPAND) THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `(x:int^2^2)$1$1`; `(x:int^2^2)$1$2`;
                  `(x:int^2^2)$2$1`; `(x:int^2^2)$2$2`] CHM_H5) THEN
    ASM_REWRITE_TAC[mat2_adj]) in
  let CHM_CI = prove
   (`!(M:num) (l:num) (x:int^2^2) (y:int^2^2) (h:mat2) (h':mat2) (N:mat2).
       x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M /\ h' IN
           congruence_subgroup_0 M /\
       ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
           (mat2_adj (x:int^2^2)) =
               ring_matrix_mul integer_ring h
           N /\
       ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
           (mat2_adj (y:int^2^2)) =
               ring_matrix_mul integer_ring h'
           N
       ==> group_mul (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M)) (group_inv (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 M)) x) y
           IN (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:int^2^2) IN group_carrier (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M)) /\
        (y:int^2^2) IN group_carrier (subgroup_generated (special_linear_group
        integer_ring) (congruence_subgroup_0 M))`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[CHM_CK]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (subgroup_generated (special_linear_group
        integer_ring) (congruence_subgroup_0 M)) (group_inv (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M)) x)
        (y:int^2^2) IN group_carrier (subgroup_generated (special_linear_group
        integer_ring) (congruence_subgroup_0 M))`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[CHM_CK; CONJUNCT2 SUBGROUP_GENERATED] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `group_mul (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring) x) (y:int^2^2) IN
             congruence_subgroup_0 M` THEN
      SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `x:int^2^2`] CHM_H11) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(AP_TERM `\(A:mat2). A$1$2` (SPECL
     [`group_inv (special_linear_group integer_ring) (x:int^2^2)`; `y:int^2^2`]
     CHM_H12)) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
     [`x:int^2^2`; `y:int^2^2`] THEN
    REWRITE_TAC[mat2_adj; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC CHM_H6 THEN
    MAP_EVERY EXISTS_TAC
     [`(x:int^2^2)$1$1`; `(x:int^2^2)$2$1`; `(y:int^2^2)$1$1`;
         `(y:int^2^2)$2$1`;
      `h:mat2`; `h':mat2`; `N:mat2`] THEN
    SUBGOAL_THEN
    `(y:int^2^2) IN congruence_subgroup_0 M` MP_TAC THENL
     [ASM_SIMP_TAC[CHM_H11];
      SUBST1_TAC(ISPEC `y:int^2^2` RING_MAT2_EXPAND) THEN
      REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `(h':mat2) IN group_carrier modular_group` MP_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
      REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]]
         THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[mat2_adj; RING_MAT2_COMPONENT] o
      SUBS[ISPEC `x:int^2^2` RING_MAT2_EXPAND;
           ISPEC `y:int^2^2` RING_MAT2_EXPAND]) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT]) in
  let CHM_CD1 = prove
   (`!(M:num) (l:num) (cc:(int^2^2->bool)->mat2) (Psi:(int^2^2->bool)->mat2).
       (!X. X IN {left_coset (subgroup_generated (special_linear_group
           integer_ring) (congruence_subgroup_0 M)) x (congruence_subgroup_0 M
           INTER cohcarrier_gamma0_upper l) | x | x IN congruence_subgroup_0 M}
              ==> cc X IN congruence_subgroup_0 M /\
                  Psi X IN hecke_matrices l /\
                  ring_matrix_mul integer_ring
                      (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                      (mat2_adj (@y:int^2^2. y IN X)) =
                      ring_matrix_mul integer_ring (cc X) (Psi X))
       ==> !X Y. X IN {left_coset (subgroup_generated (special_linear_group
           integer_ring) (congruence_subgroup_0 M)) x (congruence_subgroup_0 M
           INTER cohcarrier_gamma0_upper l) | x | x IN congruence_subgroup_0 M}
           /\ Y IN {left_coset (subgroup_generated (special_linear_group
           integer_ring) (congruence_subgroup_0 M)) x (congruence_subgroup_0 M
           INTER cohcarrier_gamma0_upper l) | x | x IN congruence_subgroup_0 M}
           /\ Psi X = Psi Y ==> X = Y`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `Y:int^2^2->bool`] THEN STRIP_TAC
        THEN
    FIRST_ASSUM(MP_TAC o SPEC `X:int^2^2->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Y:int^2^2->bool`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `X:int^2^2->bool`] CHM_CB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `Y:int^2^2->bool`] CHM_CB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`(subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 M))`; `(congruence_subgroup_0 M INTER
        cohcarrier_gamma0_upper l)`; `@y:int^2^2. y IN X`; `@y:int^2^2. y IN Y`]
      LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[CHM_CK] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CHM_CI THEN
    MAP_EVERY EXISTS_TAC [`(cc:(int^2^2->bool)->mat2) X`;
        `(cc:(int^2^2->bool)->mat2) Y`;
                          `(Psi:(int^2^2->bool)->mat2) X`] THEN
    ASM_REWRITE_TAC[]) in
  let CHM_CJ = prove
   (`!(M:num) (l:num) (x0:int^2^2) (z:int^2^2) (h:mat2) (N:mat2) (c:mat2)
       (N':mat2).
       prime l /\ x0 IN congruence_subgroup_0 M /\ z IN congruence_subgroup_0 M
           /\ z IN left_coset (subgroup_generated (special_linear_group
           integer_ring) (congruence_subgroup_0 M)) x0 (congruence_subgroup_0 M
           INTER cohcarrier_gamma0_upper l) /\
       N IN hecke_matrices l /\ h IN congruence_subgroup_0 M /\
       ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
           (mat2_adj (x0:int^2^2)) =
               ring_matrix_mul integer_ring
           h N /\
       c IN congruence_subgroup_0 M /\ N' IN hecke_matrices l /\
       ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
           (mat2_adj (z:int^2^2)) =
               ring_matrix_mul integer_ring c
           N'
       ==> N' = N`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC]
        THEN
    SUBGOAL_THEN `!A:mat2. A IN congruence_subgroup_0 M
        ==> ring_matrix_det integer_ring A = &1` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` MP_TAC THENL
       [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
        REWRITE_TAC[MODULAR_GROUP_CARRIER;
           IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x0:int^2^2) IN group_carrier (special_linear_group
        integer_ring) /\ (z:int^2^2) IN group_carrier (special_linear_group
        integer_ring)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(x0:int^2^2) IN congruence_subgroup_0 M`;
         `(z:int^2^2) IN congruence_subgroup_0 M`] THEN
      SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 M))`; `(congruence_subgroup_0 M INTER
        cohcarrier_gamma0_upper l)`; `z:int^2^2`; `x0:int^2^2`] IN_LEFT_COSET)
        THEN
    ASM_REWRITE_TAC[CHM_CK; CONJUNCT2 SUBGROUP_GENERATED; INTER_SUBSET] THEN
    ABBREV_TAC `k = group_mul (special_linear_group integer_ring) (group_inv
        (special_linear_group integer_ring) x0) (z:int^2^2)` THEN
    REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `z = group_mul (special_linear_group integer_ring) x0
        (k:int^2^2)` SUBST_ALL_TAC THENL
     [EXPAND_TAC "k" THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CHM_H12]) THEN
    SUBGOAL_THEN `&l divides (group_inv (special_linear_group integer_ring)
        (k:int^2^2))$1$2` ASSUME_TAC THENL
     [MP_TAC(AP_TERM `\(A:mat2). A$1$2`
             (CONJUNCT2(MP (SPECL [`M:num`; `k:int^2^2`]
         CHM_H11)
        (ASSUME `(k:int^2^2) IN congruence_subgroup_0 M`)))) THEN
      SUBST1_TAC(ISPEC `k:int^2^2` RING_MAT2_EXPAND) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; mat2_adj] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[INT_DIVIDES_RNEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_inv (special_linear_group integer_ring) (k:int^2^2) IN
        congruence_subgroup_0 M` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(subgroup_generated (special_linear_group integer_ring)
         (congruence_subgroup_0 M))`; `k:int^2^2`] GROUP_INV) THEN
      REWRITE_TAC[CHM_CK; CONJUNCT2 SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `cohcarrier_conj_upper l (group_inv
(special_linear_group integer_ring) k) IN
    congruence_subgroup_0 M` ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `(cohcarrier_conj_upper l (group_inv
         (special_linear_group integer_ring) k))`] CHM_H11) THEN ANTS_TAC THENL
       [MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                       `l:num`; `group_inv (special_linear_group integer_ring)
                           (k:int^2^2)`]
          COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
        REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM; GROUP_INV];
        SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `group_inv (special_linear_group integer_ring)
        (k:int^2^2)`] CHM_H8) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL
           [`((ring_mat2 (&1) (&0) (&0) (&l):mat2))`;
            `(x0:int^2^2)`; `(k:int^2^2)`; `h:mat2`; `N:mat2`;
        `cohcarrier_conj_upper
l (group_inv (special_linear_group integer_ring) k)`] CHM_H10) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [SUBST1_TAC(SYM(CONJUNCT2(MP (SPECL [`M:num`; `k:int^2^2`] CHM_H11)
        (ASSUME `(k:int^2^2) IN congruence_subgroup_0 M`)))) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MATCH_MP_TAC HNF_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
    [`l:num`; `ring_matrix_mul integer_ring
     (mat2_adj (ring_matrix_mul integer_ring (cohcarrier_conj_upper l
                                 (group_inv (special_linear_group integer_ring)
                               k)) h)) (c:mat2)`]
        THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring
        (cohcarrier_conj_upper l (group_inv
(special_linear_group integer_ring) k)) = &1 /\
            ring_matrix_det integer_ring (h:mat2) = &1 /\
                ring_matrix_det integer_ring
        (c:mat2) = &1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MUL]
      THEN
      SUBGOAL_THEN `!A:mat2. ring_matrix_det integer_ring(mat2_adj A) =
          ring_matrix_det integer_ring A`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_DET_MAT2] THEN
        INT_ARITH_TAC;
        ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_LID]];
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
      SUBGOAL_THEN `ring_matrix_det integer_ring
          (ring_matrix_mul integer_ring (cohcarrier_conj_upper l
(group_inv (special_linear_group integer_ring) k)) h) = &1`
       (fun th -> SIMP_TAC[th; MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_LID]) THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_LID]]) in
  let CHM_CO = prove
   (`!(M:num) (l:num) (cc:(int^2^2->bool)->mat2) (Psi:(int^2^2->bool)->mat2).
       prime l /\ ~(l divides M) /\ (!X. X IN {left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
           (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l) | x | x IN
           congruence_subgroup_0 M}
              ==> cc X IN congruence_subgroup_0 M /\
                  Psi X IN hecke_matrices l /\
                  ring_matrix_mul integer_ring
                      (ring_mat2 (&1) (&0) (&0) (&l):mat2)
                      (mat2_adj (@y:int^2^2. y IN X)) =
                      ring_matrix_mul integer_ring (cc X) (Psi X))
       ==> !N. N IN hecke_matrices l
           ==> ?X. X IN {left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 M)) x
           (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper l) | x | x IN
           congruence_subgroup_0 M} /\ Psi X = N`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `N:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `N:mat2`] CHM_H7) THEN ASM_REWRITE_TAC[]
        THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `h:mat2`] THEN
    STRIP_TAC THEN EXISTS_TAC `(left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M))
        (ring_mat2 (a:int) (b:int) (c:int) (d:int)) (congruence_subgroup_0 M
        INTER cohcarrier_gamma0_upper l))` THEN
    SUBGOAL_THEN `(ring_mat2 (a:int) (b:int) (c:int) (d:int)) IN
        congruence_subgroup_0 M` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM;
                      IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                          RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(left_coset (subgroup_generated (special_linear_group
        integer_ring) (congruence_subgroup_0 M)) (ring_mat2 (a:int) (b:int)
        (c:int) (d:int)) (congruence_subgroup_0 M INTER cohcarrier_gamma0_upper
        l)) IN {left_coset (subgroup_generated (special_linear_group
        integer_ring) (congruence_subgroup_0 M)) x (congruence_subgroup_0 M
        INTER cohcarrier_gamma0_upper l) | x | x IN congruence_subgroup_0 M}`
        ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(ring_mat2 (a:int) (b:int)
         (c:int) (d:int))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M))
        (ring_mat2 (a:int) (b:int) (c:int) (d:int)) (congruence_subgroup_0 M
        INTER cohcarrier_gamma0_upper l))`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `(left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M))
        (ring_mat2 (a:int) (b:int) (c:int) (d:int)) (congruence_subgroup_0 M
        INTER cohcarrier_gamma0_upper l))`] CHM_CB) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K
        ALL_TAC))) THEN
    MATCH_MP_TAC CHM_CJ THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `l:num`; `(ring_mat2 (a:int) (b:int) (c:int)
        (d:int))`; `@y:int^2^2. y IN (left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 M))
        (ring_mat2 (a:int) (b:int) (c:int) (d:int)) (congruence_subgroup_0 M
        INTER cohcarrier_gamma0_upper l))`; `h:mat2`;
                          `(cc:(int^2^2->bool)->mat2) (left_coset
                              (subgroup_generated (special_linear_group
                              integer_ring) (congruence_subgroup_0 M))
                              (ring_mat2 (a:int) (b:int) (c:int) (d:int))
                              (congruence_subgroup_0 M INTER
                              cohcarrier_gamma0_upper l))`] THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; mat2_adj]) in
  let CHM_CE = prove
   (`!(M:num) (l:num) (g:int^2^2).
       g IN congruence_subgroup_0 M
       ==> IMAGE (left_coset (subgroup_generated (special_linear_group
           integer_ring) (congruence_subgroup_0 (M:num))) g) {left_coset
           (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 (M:num))) x (congruence_subgroup_0 (M:num)
           INTER cohcarrier_gamma0_upper (l:num)) | x | x IN
           congruence_subgroup_0 (M:num)} = {left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 (M:num)))
           x (congruence_subgroup_0 (M:num) INTER cohcarrier_gamma0_upper
           (l:num)) | x | x IN congruence_subgroup_0 (M:num)} /\
           (!(X:int^2^2->bool) (Y:int^2^2->bool). X IN {left_coset
               (subgroup_generated (special_linear_group integer_ring)
               (congruence_subgroup_0 (M:num))) x (congruence_subgroup_0 (M:num)
               INTER cohcarrier_gamma0_upper (l:num)) | x | x IN
               congruence_subgroup_0 (M:num)} /\ Y IN {left_coset
               (subgroup_generated (special_linear_group integer_ring)
               (congruence_subgroup_0 (M:num))) x (congruence_subgroup_0 (M:num)
               INTER cohcarrier_gamma0_upper (l:num)) | x | x IN
               congruence_subgroup_0 (M:num)} /\
              left_coset (subgroup_generated (special_linear_group integer_ring)
                  (congruence_subgroup_0 (M:num))) g X = left_coset
                  (subgroup_generated (special_linear_group integer_ring)
                  (congruence_subgroup_0 (M:num))) g Y ==> X = Y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `l:num`] CHM_CK) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num)))`; `(congruence_subgroup_0 (M:num) INTER
        cohcarrier_gamma0_upper (l:num))`; `g:int^2^2`] LEFT_COSETS_LEFT_MUL)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
        in
  let CHM_CF = prove
   (`!(M:num) (l:num) (cc:(int^2^2->bool)->mat2) (Psi:(int^2^2->bool)->mat2)
       (g:int^2^2) (X:int^2^2->bool).
       prime l /\ ~(l divides M) /\
       (!X:int^2^2->bool. X IN {left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 (M:num)))
           x (congruence_subgroup_0 (M:num) INTER cohcarrier_gamma0_upper
           (l:num)) | x | x IN congruence_subgroup_0 (M:num)}
               ==> cc X IN congruence_subgroup_0
           M /\ Psi X IN hecke_matrices l /\
          ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&l):mat2)
              (mat2_adj (@y:int^2^2. y IN
  X)) =
                  ring_matrix_mul integer_ring (cc X) (Psi X)) /\
       g IN congruence_subgroup_0 M /\ X IN {left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 (M:num)))
           x (congruence_subgroup_0 (M:num) INTER cohcarrier_gamma0_upper
           (l:num)) | x | x IN congruence_subgroup_0 (M:num)}
       ==> hcoc M l
           (g:int^2^2) (Psi (left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 (M:num)))
           g X)) =
               ring_matrix_mul integer_ring
                   (mat2_adj (cc (left_coset (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 (M:num)))
           g X)))
               (ring_matrix_mul integer_ring
                (cohcarrier_conj_upper l
(group_transfer_element (subgroup_generated (special_linear_group
integer_ring) (congruence_subgroup_0 (M:num))) g X)) (cc X))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "skp") STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL [`M:num`; `l:num`] CHM_CK) THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC]
        THEN
    SUBGOAL_THEN `!m:mat2. m IN congruence_subgroup_0 M
        ==> ring_matrix_det integer_ring m = &1` ASSUME_TAC THENL
     [MP_TAC(SPEC `M:num` GAMMA0_SUBSET_SL2Z) THEN
      REWRITE_TAC[SUBSET; MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
      SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
    `(!a b:mat2. a IN congruence_subgroup_0 M /\ b IN congruence_subgroup_0 M
      ==> ring_matrix_mul integer_ring a b IN
        congruence_subgroup_0 M) /\
                  (!a:mat2. a IN congruence_subgroup_0 M
                   ==> mat2_adj a IN congruence_subgroup_0 M)`
                      STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
      REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num)))`; `(congruence_subgroup_0 (M:num) INTER
        cohcarrier_gamma0_upper (l:num))`; `g:int^2^2`; `X:int^2^2->bool`]
        GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN STRIP_TAC THEN
    SUBGOAL_THEN `cohcarrier_conj_upper l (group_transfer_element
        (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num))) g X) IN congruence_subgroup_0 M`
        ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
         `l:num`]
        COHCARRIER_HECKE_T_COSETS) THEN
      ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; CARRIER_SUBGROUP_OF] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
    SUBGOAL_THEN
    `(@y:int^2^2. y IN X) IN
            congruence_subgroup_0 M /\
        (@y:int^2^2. y IN left_coset (subgroup_generated
(special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) g
X) IN congruence_subgroup_0 M /\
            cohcarrier_conj_upper l
(group_transfer_element (subgroup_generated (special_linear_group
integer_ring) (congruence_subgroup_0 (M:num))) g X) IN
            congruence_subgroup_0 M
        /\ (g:int^2^2) IN congruence_subgroup_0 M`
     STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[CHM_H11];
         ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring
        (@y:int^2^2. y IN left_coset
(subgroup_generated (special_linear_group integer_ring)
(congruence_subgroup_0 (M:num))) g X)
    (group_transfer_element (subgroup_generated (special_linear_group
                             integer_ring) (congruence_subgroup_0 (M:num))) g
                                 X) =
            ring_matrix_mul integer_ring (g:int^2^2)
            (@y:int^2^2. y IN X)`
        ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CHM_H12] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(&(l:num):int) divides ((group_transfer_element
        (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num))) g X))$1$2` ASSUME_TAC THENL
     [UNDISCH_TAC `(group_transfer_element (subgroup_generated
         (special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) g
         X) IN (congruence_subgroup_0 (M:num) INTER cohcarrier_gamma0_upper
         (l:num))` THEN SIMP_TAC[IN_INTER; cohcarrier_gamma0_upper;
         IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `(group_transfer_element (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) g
        X)`] CHM_H8) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "skp" (fun th -> MP_TAC(MP (SPEC `X:int^2^2->bool` th) (ASSUME
        `(X:int^2^2->bool) IN {left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) x
        (congruence_subgroup_0 (M:num) INTER cohcarrier_gamma0_upper (l:num)) |
        x | x IN congruence_subgroup_0 (M:num)}`))) THEN
    STRIP_TAC THEN
    USE_THEN "skp" (fun th -> MP_TAC(MP (SPEC `(left_coset (subgroup_generated
        (special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) g
        X)` th) (ASSUME `(left_coset (subgroup_generated (special_linear_group
        integer_ring) (congruence_subgroup_0 (M:num))) g X) IN {left_coset
        (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num))) x (congruence_subgroup_0 (M:num) INTER
        cohcarrier_gamma0_upper (l:num)) | x | x IN congruence_subgroup_0
        (M:num)}`))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL
           [`((ring_mat2 (&1) (&0) (&0) (&l):mat2))`;
            `(@y:int^2^2. y IN
X)`; `(@y:int^2^2. y IN left_coset
(subgroup_generated (special_linear_group integer_ring)
(congruence_subgroup_0 (M:num))) g X)`; `group_transfer_element
    (subgroup_generated (special_linear_group
                             integer_ring) (congruence_subgroup_0 (M:num))) g
                                 X`; `cohcarrier_conj_upper l
                                     (group_transfer_element
                                      (subgroup_generated
         (special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) g
         X)`;
        `(g:int^2^2)`; `(cc:(int^2^2->bool)->mat2) X`;
      `(cc:(int^2^2->bool)->mat2) (left_coset (subgroup_generated
          (special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) g
          X)`; `(Psi:(int^2^2->bool)->mat2) X`;
      `(Psi:(int^2^2->bool)->mat2) (left_coset (subgroup_generated
          (special_linear_group integer_ring) (congruence_subgroup_0 (M:num))) g
          X)`] CHM_H9) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL
           [`M:num`; `l:num`; `(g:int^2^2)`; `(Psi:(int^2^2->bool)->mat2)
        (left_coset (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num))) g X)`;
      `(Psi:(int^2^2->bool)->mat2) X`;
      `ring_matrix_mul integer_ring
          (mat2_adj ((cc:(int^2^2->bool)->mat2) (left_coset
          (subgroup_generated (special_linear_group integer_ring)
          (congruence_subgroup_0 (M:num))) g X)))
              (ring_matrix_mul integer_ring
               (cohcarrier_conj_upper l
                (group_transfer_element (subgroup_generated
           (special_linear_group integer_ring) (congruence_subgroup_0 (M:num)))
               g
           X)) ((cc:(int^2^2->bool)->mat2) X))`]
      CHM_H2) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) in
  let CHM_CH = prove
   (`!(M:num) (A:B group) (f:int^2^2->B).
       group_homomorphism ((subgroup_generated (special_linear_group
           integer_ring) (congruence_subgroup_0 (M:num))), A) f
       ==> group_homomorphism
           (subgroup_generated modular_group (congruence_subgroup_0 M), A) f`,
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`M:num`; `1`] CHM_CK) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
        SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
      CONJUNCT2 SUBGROUP_GENERATED; SL2Z_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[MAT2_MUL_RING_MAT2]) in
  prove
   (`!M l (A:B group#(R->B->B)) f g.
          prime l /\ ~(l divides M) /\ abelian_group(FST A) /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 M),FST A) f /\
          g IN congruence_subgroup_0 M
          ==> cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring
              M))) l A f g =
              cohom1_heckeT M l (FST A) f g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_0];
        ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `l:num`] CHM_CK) THEN STRIP_TAC THEN
    REWRITE_TAC[MP (SPECL [`M:num`; `l:num`; `A:B group#(R->B->B)`;
        `f:int^2^2->B`; `g:int^2^2`] CHM_CA)
      (ASSUME `(g:int^2^2) IN congruence_subgroup_0 M`)] THEN
    MP_TAC(SPECL [`M:num`; `l:num`] CHM_CC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cc:(int^2^2->bool)->mat2`
      (X_CHOOSE_THEN `Psi:(int^2^2->bool)->mat2` (LABEL_TAC "skp"))) THEN
    MP_TAC(SPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
        `l:num`]
      COHCARRIER_HECKE_T_COSETS) THEN
    ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; CARRIER_SUBGROUP_OF] THEN STRIP_TAC
        THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `g:int^2^2`] CHM_CE) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cinj" o EQT_INTRO)) THEN
    SUBGOAL_THEN `!x:int^2^2. x IN congruence_subgroup_0 M ==> (f:int^2^2->B) x
        IN group_carrier (FST (A:B group#(R->B->B)))`
     ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism ((subgroup_generated (special_linear_group
         integer_ring) (congruence_subgroup_0 (M:num))), (FST (A:B
         group#(R->B->B)))) (f:int^2^2->B)` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!a:mat2. a IN congruence_subgroup_0 M
       ==> (f:int^2^2->B)a IN
           group_carrier (FST (A:B
         group#(R->B->B)))) /\
      (!a b:mat2. a IN congruence_subgroup_0 M /\ b IN congruence_subgroup_0 M
         ==>
         (f:int^2^2->B)(ring_matrix_mul integer_ring a b) =
                               group_mul
             (FST (A:B group#(R->B->B))) (f a) (f b)) /\
      (!a:mat2. a IN congruence_subgroup_0 M
       ==> (f:int^2^2->B)(mat2_adj a) =
          group_inv (FST (A:B group#(R->B->B))) (f a))`
     STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CHM_CH) THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV th) THEN
          MP_TAC th) THEN
      SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
          SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
        CONJUNCT2 SUBGROUP_GENERATED; SL2Z_GROUP; SUBSET; FORALL_IN_IMAGE;
        REWRITE_RULE[SUBSET] (SPEC `M:num` GAMMA0_SUBSET_SL2Z)];
            ALL_TAC] THEN
    SUBGOAL_THEN
    `(!a b:mat2. a IN congruence_subgroup_0 M /\ b IN congruence_subgroup_0 M
      ==> ring_matrix_mul integer_ring a b IN
        congruence_subgroup_0 M) /\
                  (!a:mat2. a IN congruence_subgroup_0 M
                   ==> mat2_adj a IN congruence_subgroup_0 M)`
                      STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
      REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(FST (A:B group#(R->B->B)))`; `{left_coset
        (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num))) x (congruence_subgroup_0 (M:num) INTER
        cohcarrier_gamma0_upper (l:num)) | x | x IN congruence_subgroup_0
        (M:num)}`; `hecke_matrices l`; `Psi:(int^2^2->bool)->mat2`; `left_coset
        (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (M:num))) (g:int^2^2)`;
      `(\X:int^2^2->bool.
        (f:int^2^2->B)((cc:(int^2^2->bool)->mat2) X))`;
      `(\X:int^2^2->bool.
          (f:int^2^2->B)(cohcarrier_conj_upper l (group_transfer_element
          (subgroup_generated (special_linear_group integer_ring)
          (congruence_subgroup_0 (M:num))) g X)))`; `(\N:mat2.
          (f:int^2^2->B)(hcoc M l (g:int^2^2) N))`]
                                                              CHM_H3) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `N:mat2` THEN EQ_TAC
            THENL
         [DISCH_THEN(X_CHOOSE_THEN `Y:int^2^2->bool` STRIP_ASSUME_TAC) THEN
             ASM_REWRITE_TAC[] THEN
          USE_THEN "skp" (fun th -> REWRITE_TAC[MP (SPEC `Y:int^2^2->bool` th)
            (ASSUME `(Y:int^2^2->bool) IN {left_coset (subgroup_generated
                (special_linear_group integer_ring) (congruence_subgroup_0
                (M:num))) x (congruence_subgroup_0 (M:num) INTER
                cohcarrier_gamma0_upper (l:num)) | x | x IN
                congruence_subgroup_0 (M:num)}`)]);
          DISCH_TAC THEN MP_TAC(SPECL [`M:num`; `l:num`;
              `cc:(int^2^2->bool)->mat2`;
            `Psi:(int^2^2->bool)->mat2`] CHM_CO) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `N:mat2`) THEN
              ASM_REWRITE_TAC[] THEN
          MESON_TAC[]];
        USE_THEN "skp" (ACCEPT_TAC o MATCH_MP CHM_CD1);
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cinj" (ACCEPT_TAC o EQT_ELIM);
        X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN
        USE_THEN "skp" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `X:int^2^2->bool`
            th)
          (ASSUME `(X:int^2^2->bool) IN {left_coset (subgroup_generated
              (special_linear_group integer_ring) (congruence_subgroup_0
              (M:num))) x (congruence_subgroup_0 (M:num) INTER
              cohcarrier_gamma0_upper (l:num)) | x | x IN congruence_subgroup_0
              (M:num)}`))) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(left_coset (subgroup_generated (special_linear_group
            integer_ring) (congruence_subgroup_0 (M:num))) g X) IN {left_coset
            (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 (M:num))) x (congruence_subgroup_0 (M:num)
            INTER cohcarrier_gamma0_upper (l:num)) | x | x IN
            congruence_subgroup_0 (M:num)}` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`left_coset (subgroup_generated (special_linear_group
             integer_ring) (congruence_subgroup_0 (M:num))) (g:int^2^2)`;
             `{left_coset (subgroup_generated (special_linear_group
             integer_ring) (congruence_subgroup_0 (M:num))) x
             (congruence_subgroup_0 (M:num) INTER cohcarrier_gamma0_upper
             (l:num)) | x | x IN congruence_subgroup_0 (M:num)}`;
             `X:int^2^2->bool`] FUN_IN_IMAGE) THEN
          ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "skp" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `X:int^2^2->bool`
            th)
          (ASSUME `(X:int^2^2->bool) IN {left_coset (subgroup_generated
              (special_linear_group integer_ring) (congruence_subgroup_0
              (M:num))) x (congruence_subgroup_0 (M:num) INTER
              cohcarrier_gamma0_upper (l:num)) | x | x IN congruence_subgroup_0
              (M:num)}`))) THEN
        USE_THEN "skp" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `(left_coset
            (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 (M:num))) g X)` th) (ASSUME `(left_coset
            (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 (M:num))) g X) IN {left_coset
            (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 (M:num))) x (congruence_subgroup_0 (M:num)
            INTER cohcarrier_gamma0_upper (l:num)) | x | x IN
            congruence_subgroup_0 (M:num)}`))) THEN
        SUBGOAL_THEN
        `cohcarrier_conj_upper l (group_transfer_element
(subgroup_generated (special_linear_group integer_ring)
(congruence_subgroup_0 (M:num))) g X) IN
                congruence_subgroup_0
            M` ASSUME_TAC THENL [ASM_SIMP_TAC[CHM_H11]; ALL_TAC] THEN
        MP_TAC(SPECL [`M:num`; `l:num`; `cc:(int^2^2->bool)->mat2`;
            `Psi:(int^2^2->bool)->mat2`;
          `g:int^2^2`; `X:int^2^2->bool`] CHM_CF) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* B2. A point of the Hecke algebra from a parabolic eigenvector: a nonzero  *)
(* parabolic homomorphism z with values in an integral domain O of           *)
(* characteristic zero that is an eigenvector of the Hecke operators at the  *)
(* primes l outside S (S containing the primes dividing M) with eigenvalues  *)
(* lam l in O gives a ring homomorphism psi from gamma0_hecke_algebra M S to *)
(* O with psi (heckerest M (hecke l 2)) = lam l (no new constant: psi x is   *)
(* the scalar of any integer representation of x on the periods). Uses the   *)
(* genus hypothesis gamma0_genus_formula_le_dim_s2 M. The proof uses         *)
(* INDENTED local lets E4C_<X> (not exported).                               *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_POINT_OF_PARABOLIC_EIGENVECTOR =
  let E4C_ZCONV = prove
   (`!M (O:R ring) z w.
       z IN period_parabolic_homs
         (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
         (ring_module O) /\
       (!m. w m = z m)
       ==> (!m. m IN congruence_subgroup_0 M ==> w m IN ring_carrier O) /\
           (!A B. A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M
                  ==> w(ring_matrix_mul integer_ring A B) =
                      ring_add O (w A) (w B)) /\
           (!P. P IN congruence_subgroup_0 M /\ sl2z_parabolic P
            ==> w P = ring_0 O)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN
    REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
                ring_module] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!m. m IN congruence_subgroup_0 M
                      ==> m
                          IN congruence_subgroup_0 M`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_MAT2_EXPAND];
      ALL_TAC] THEN
    SUBGOAL_THEN `congruence_subgroup_0 M subgroup_of
                  special_linear_group integer_ring` ASSUME_TAC THENL
     [MESON_TAC[COHCARRIER_GAMMA_H_SUBGROUP; COHCARRIER_GAMMA_H_TOP;
                CARRIER_SUBGROUP_OF];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
     [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th; SUBGROUP_GENERATED;
      group_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP])) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      REWRITE_TAC[MAT2_MUL_RING_MAT2] THEN ASM_MESON_TAC[];
      REWRITE_TAC[sl2z_parabolic] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBST1_TAC(ISPEC `P:int^2^2` RING_MAT2_EXPAND) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_INTEGER_MAT2] THEN
      ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
      INT_ARITH_TAC]) in
  let E4C_REALSOL = prove
   (`!M (e:mat2->mat2->int) (y:mat2->real).
       ~(M = 0) /\
       (!A B. A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M
              ==> sum (gamma0gens M)
                   (\j.
                    real_of_int(e (ring_matrix_mul integer_ring A B) j -
                                e A j - e B j) * y j) =
                  &0) /\
       (!P. P IN congruence_subgroup_0 M /\ sl2z_parabolic P
            ==> sum (gamma0gens M) (\j. real_of_int(e P j) * y j) = &0) /\
       (!g. g IN gamma0gens M
            ==> sum (gamma0gens M)
                 (\j. real_of_int(e g j - (if j = g then &1 else &0)) * y j) =
                &0)
       ==> sl2z_parabolic_hom (congruence_subgroup_0 M)
             (\A. Cx(sum (gamma0gens M) (\j. real_of_int(e A j) * y j))) /\
           (!g. g IN gamma0gens M
                ==> sum (gamma0gens M) (\j. real_of_int(e g j) * y j) = y g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAMMA0GENS) THEN
    REWRITE_TAC[sl2z_parabolic_hom; GSYM CX_ADD; CX_INJ] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`A:mat2`; `B:mat2`]) THEN
      ASM_SIMP_TAC[int_sub_th; int_of_num_th; REAL_SUB_RDISTRIB; SUM_SUB] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `g:mat2`) THEN
      ASM_SIMP_TAC[int_sub_th; REAL_SUB_RDISTRIB; SUM_SUB] THEN
      SUBGOAL_THEN `sum (gamma0gens M)
                     (\j. real_of_int(if j = g then &1 else &0) * y j) = y g`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; REAL_MUL_LID;
                    REAL_MUL_LZERO] THEN
        REWRITE_TAC[MESON[] `(if (j:mat2) = g then (y:mat2->real) j else &0) =
                             (if j = g then y g else &0)`] THEN
        ASM_REWRITE_TAC[SUM_DELTA];
        REWRITE_TAC[REAL_SUB_0] THEN SIMP_TAC[]]]) in
  let E4C_REALKILL = prove
   (`!M (e:mat2->mat2->int) (b:mat2->int) (y:mat2->real).
       ~(M = 0) /\ gamma0_genus_formula_le_dim_s2 M /\
       (!f. cusp_form 2 (congruence_subgroup_0 M) f
            ==> vsum (gamma0gens M) (\j. Cx(real_of_int(b j)) * eperiod f j) =
                Cx(&0)) /\
       (!A B. A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M
              ==> sum (gamma0gens M)
                   (\j.
                    real_of_int(e (ring_matrix_mul integer_ring A B) j -
                                e A j - e B j) * y j) =
                  &0) /\
       (!P. P IN congruence_subgroup_0 M /\ sl2z_parabolic P
            ==> sum (gamma0gens M) (\j. real_of_int(e P j) * y j) = &0) /\
       (!g. g IN gamma0gens M
            ==> sum (gamma0gens M)
                 (\j. real_of_int(e g j - (if j = g then &1 else &0)) * y j) =
                &0)
       ==> sum (gamma0gens M) (\j. real_of_int(b j) * y j) = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAMMA0GENS) THEN
    MP_TAC(SPECL [`M:num`; `e:mat2->mat2->int`; `y:mat2->real`]
      E4C_REALSOL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "RS")) THEN
    MP_TAC(SPECL [`M:num`;
      `\A. Cx(sum (gamma0gens M) (\j. real_of_int((e:mat2->mat2->int) A j) *
                                     (y:mat2->real) j))`]
      GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` (X_CHOOSE_THEN
     `g:complex->complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ES"))))) THEN
    SUBGOAL_THEN `!j. j IN gamma0gens M
                      ==> Cx((y:mat2->real) j) = eperiod f j + cnj(eperiod g j)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
      USE_THEN "RS" (fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(j:mat2) IN gamma0gens M`))]) THEN
      USE_THEN "ES" (MP_TAC o SPEC `j:mat2`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM CX_INJ] THEN REWRITE_TAC[GSYM VSUM_CX; CX_MUL] THEN
    TRANS_TAC EQ_TRANS
     `vsum (gamma0gens M)
       (\j. Cx(real_of_int(b j)) * (eperiod f j + cnj(eperiod g j)))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB; VSUM_ADD; COMPLEX_ADD_LID] THEN
    SUBGOAL_THEN
     `vsum (gamma0gens M) (\j. Cx(real_of_int(b j)) * cnj(eperiod g j)) =
      cnj(vsum (gamma0gens M) (\j. Cx(real_of_int(b j)) * eperiod g j))`
     SUBST1_TAC THENL
     [ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL; CNJ_CX]; ASM_SIMP_TAC[CNJ_CX]]) in
  let E4C_RINGSOL = prove
   (`!M (O:R ring) (e:mat2->mat2->int) (w:mat2->R).
       ~(M = 0) /\
       (!A. A IN congruence_subgroup_0 M
            ==> w A = ring_sum O (gamma0gens M)
                       (\j. ring_mul O (ring_of_int O (e A j)) (w j))) /\
       (!m. m IN congruence_subgroup_0 M ==> w m IN ring_carrier O) /\
       (!A B. A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M
              ==> w(ring_matrix_mul integer_ring A B) = ring_add O (w A) (w B))
                  /\
       (!P. P IN congruence_subgroup_0 M /\ sl2z_parabolic P
        ==> w P = ring_0 O)
       ==> (!A B. A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M
                  ==> ring_sum O (gamma0gens M)
                       (\j. ring_mul O
                             (ring_of_int O
                              (e (ring_matrix_mul integer_ring A B) j - e A j -
                               e B
                               j))
                             (w j)) = ring_0 O) /\
           (!P. P IN congruence_subgroup_0 M /\ sl2z_parabolic P
                ==> ring_sum O (gamma0gens M)
                     (\j. ring_mul O (ring_of_int O (e P j)) (w j)) = ring_0 O)
                       /\
           (!g. g IN gamma0gens M
                ==> ring_sum O (gamma0gens M)
                     (\j. ring_mul O
                           (ring_of_int O (e g j - (if j = g then &1 else &0)))
                           (w j)) = ring_0 O)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rep" o GSYM)
       (CONJUNCTS_THEN2 (LABEL_TAC "car")
         (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "par"))))) THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    SUBGOAL_THEN `!j. j IN gamma0gens M ==> (w:mat2->R) j IN ring_carrier O`
    (LABEL_TAC "gcar") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
      UNDISCH_TAC `(j:mat2) IN gamma0gens M` THEN
      UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c1 c2:mat2->int.
        ring_sum O (gamma0gens M)
          (\j. ring_mul O (ring_of_int O (c1 j - c2 j)) ((w:mat2->R) j)) =
        ring_sub O
         (ring_sum O (gamma0gens M) (\j. ring_mul O (ring_of_int O (c1 j)) (w
           j)))
         (ring_sum O (gamma0gens M) (\j. ring_mul O (ring_of_int O (c2 j)) (w
           j)))`
    (LABEL_TAC "lin") THENL
     [REPEAT GEN_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum O (gamma0gens M)
          (\j. ring_sub O (ring_mul O (ring_of_int O (c1 j)) ((w:mat2->R) j))
                          (ring_mul O (ring_of_int O (c2 j)) (w j)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
        REWRITE_TAC[RING_OF_INT_SUB] THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN
        ASM_SIMP_TAC[RING_OF_INT];
        MATCH_MP_TAC RING_SUM_SUB THEN ASM_SIMP_TAC[RING_MUL; RING_OF_INT]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`A:mat2`; `B:mat2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring (A:mat2) B IN
          congruence_subgroup_0 M` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GAMMA0_MUL]; ALL_TAC] THEN
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "rep" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `A IN congruence_subgroup_0 M`);
                    MATCH_MP th (ASSUME `B IN congruence_subgroup_0 M`);
                    MATCH_MP th
                    (ASSUME `ring_matrix_mul integer_ring (A:mat2) B IN
                     congruence_subgroup_0 M`)]) THEN
      USE_THEN "add" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `A IN congruence_subgroup_0 M`)
         (ASSUME `B IN congruence_subgroup_0 M`))]) THEN
      USE_THEN "car"
      (fun th -> MP_TAC(MATCH_MP th (ASSUME `A IN congruence_subgroup_0 M`))
        THEN
                                MP_TAC(MATCH_MP th
                                       (ASSUME `B IN
                                        congruence_subgroup_0 M`)))
                                  THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      X_GEN_TAC `P:mat2` THEN STRIP_TAC THEN
      USE_THEN "rep" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `P IN congruence_subgroup_0 M`)]) THEN
      USE_THEN "par" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
       [UNDISCH_TAC `(g:mat2) IN gamma0gens M` THEN
        UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN
        SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "rep" (fun th ->
        REWRITE_TAC[MATCH_MP th
                    (ASSUME `(g:mat2) IN congruence_subgroup_0 M`)]) THEN
      SUBGOAL_THEN
       `ring_sum O (gamma0gens M)
          (\j. ring_mul O (ring_of_int O (if j = g then &1 else &0))
                          ((w:mat2->R) j)) = w g`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum O (gamma0gens M)
            (\j. if j = g then (w:mat2->R) g else ring_0 O)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
          BETA_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0;
                       RING_MUL_LID; RING_MUL_LZERO];
          ASM_SIMP_TAC[RING_SUM_DELTA]];
        ALL_TAC] THEN
      USE_THEN "car"
      (fun th -> MP_TAC(MATCH_MP th (ASSUME `(g:mat2) IN congruence_subgroup_0
        M`))) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC]) in
  let E4C_KILL = prove
   (`!M (O:R ring) z (w:mat2->R) (b:mat2->int).
       ~(M = 0) /\ gamma0_genus_formula_le_dim_s2 M /\
       integral_domain O /\ ring_char O = 0 /\
       z IN period_parabolic_homs
         (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
         (ring_module O) /\
       (!m. w m = z m) /\
       (!f. cusp_form 2 (congruence_subgroup_0 M) f
            ==> vsum (gamma0gens M) (\j. Cx(real_of_int(b j)) * eperiod f j) =
                Cx(&0))
       ==> ring_sum O (gamma0gens M)
            (\j. ring_mul O (ring_of_int O (b j)) (w j)) = ring_0 O`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "z")
     (CONJUNCTS_THEN2 (LABEL_TAC "wdef") ASSUME_TAC)))))) THEN
    SUBGOAL_THEN
     `(!m. m IN congruence_subgroup_0 M ==> (w:mat2->R) m IN ring_carrier O) /\
      (!A B. A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M
             ==> w(ring_matrix_mul integer_ring A B) = ring_add O (w A) (w B))
                 /\
      (!P. P IN congruence_subgroup_0 M /\ sl2z_parabolic P
       ==> w P = ring_0 O)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC E4C_ZCONV THEN
      USE_THEN "z" (fun th -> EXISTS_TAC(lhand(concl th)) THEN REWRITE_TAC[th])
        THEN
      USE_THEN "wdef" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "wdef" (K ALL_TAC) THEN REMOVE_THEN "z" (K ALL_TAC) THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    SUBGOAL_THEN `!j. j IN gamma0gens M ==> (w:mat2->R) j IN ring_carrier O`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
        UNDISCH_TAC `(j:mat2) IN gamma0gens M` THEN
        UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN
        SET_TAC[]);
      ALL_TAC] THEN
    MP_TAC(SPEC `M:num` GAMMA0_HOM_COORDS_RING) THEN
    ASM_REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:mat2->mat2->int`) THEN
    SUBGOAL_THEN
     `!A. A IN congruence_subgroup_0 M
          ==> (w:mat2->R) A = ring_sum O (gamma0gens M)
                                (\j. ring_mul O (ring_of_int O (e A j)) (w j))`
    ASSUME_TAC THENL
     [X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `A:mat2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `O:R ring`; `e:mat2->mat2->int`; `w:mat2->R`]
      E4C_RINGSOL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`gamma0gens M`;
      `{(\j. (e:mat2->mat2->int) (ring_matrix_mul integer_ring A B) j - e A j -
         e B j) |
        A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M} UNION
       {(e:mat2->mat2->int) P | P IN congruence_subgroup_0 M /\
        sl2z_parabolic P} UNION
       {(\j. (e:mat2->mat2->int) g j - (if j = g then &1 else &0)) |
        g IN gamma0gens M}`] INTEGER_LINEAR_SYSTEM_RING_DESCENT) THEN
    ASM_REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y:mat2->real` THEN STRIP_TAC THEN
    MATCH_MP_TAC E4C_REALKILL THEN EXISTS_TAC `e:mat2->mat2->int` THEN
    ASM_REWRITE_TAC[]) in
  let E4C_COMPSUM = prove
   (`!(O:R ring) (G:mat2->bool) (w:mat2->R) (x:mat2->complex)
      (b1:mat2->int) (b2:mat2->mat2->int).
       FINITE G /\ (!j. j IN G ==> w j IN ring_carrier O)
       ==> vsum G (\j. Cx(real_of_int(b1 j)) *
                       vsum G (\k. Cx(real_of_int(b2 j k)) * x k)) =
           vsum G (\k. Cx(real_of_int(isum G (\j. b1 j * b2 j k))) * x k) /\
           ring_sum O G (\j. ring_mul O (ring_of_int O (b1 j))
                       (ring_sum O G (\k. ring_mul O (ring_of_int O (b2 j k)) (w
                         k)))) =
           ring_sum O G (\k. ring_mul O (ring_of_int O (isum G (\j. b1 j * b2 j
             k)))
                                       (w k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:mat2` THEN DISCH_TAC THEN
      BETA_TAC THEN
      ASM_SIMP_TAC[int_isum; GSYM VSUM_CX; GSYM VSUM_COMPLEX_RMUL] THEN
      REWRITE_TAC[int_mul_th; CX_MUL; COMPLEX_MUL_ASSOC];
      TRANS_TAC EQ_TRANS
       `ring_sum O G (\j. ring_sum O G (\k. ring_mul O (ring_of_int O (b1 j))
          (ring_mul O (ring_of_int O (b2 j k)) ((w:mat2->R) k))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
        BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
        ASM_SIMP_TAC[RING_OF_INT; RING_MUL];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_INT; RING_MUL]; DISCH_THEN
        SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:mat2` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[RING_OF_INT_ISUM; RING_OF_INT_MUL] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_INT; RING_MUL];
                      DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:mat2` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT; RING_MUL]]) in
  let E4C_REPIND = prove
   (`!M S (O:R ring) (w:mat2->R).
     ~(M = 0) /\ (!q. prime q /\ q divides M ==> q IN S) /\
     (!j. j IN gamma0gens M ==> w j IN ring_carrier O) /\
     (!l. prime l /\ ~(l divides M) /\ ~(l IN S)
          ==> ?b c. c IN ring_carrier O /\
               (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\
                m IN gamma0gens M
                      ==> eperiod (hecke l 2 f) m =
                          vsum (gamma0gens M) (\j. Cx(real_of_int(b m j)) *
                            eperiod f j)) /\
               (!m. m IN gamma0gens M
                    ==> ring_mul O c (w m) =
                        ring_sum O (gamma0gens M)
                         (\j. ring_mul O (ring_of_int O (b m j)) (w j))))
     ==> !s. gamma0_hecke_algebra_ops M S s
             ==> ?b c. c IN ring_carrier O /\
               (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\
                m IN gamma0gens M
                      ==> eperiod (s f) m =
                          vsum (gamma0gens M) (\j. Cx(real_of_int(b m j)) *
                            eperiod f j)) /\
               (!m. m IN gamma0gens M
                    ==> ring_mul O c (w m) =
                        ring_sum O (gamma0gens M)
                         (\j. ring_mul O (ring_of_int O (b m j)) (w j)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    MATCH_MP_TAC(derive_strong_induction(gamma0_hecke_algebra_ops_RULES,
                                         gamma0_hecke_algebra_ops_INDUCT)) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`\m j:mat2. if j = m then &1 else &0:int`; `ring_1
       O:R`] THEN
      REWRITE_TAC[RING_1] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; COMPLEX_MUL_LID;
                    COMPLEX_MUL_LZERO] THEN
        ONCE_REWRITE_TAC[MESON[] `!j. (if j = m then (eperiod f j:complex) else
          Cx(&0)) =
                                       (if j = m then eperiod f m else Cx(&0))`]
                                         THEN
        ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA];
        ASM_SIMP_TAC[RING_MUL_LID] THEN CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS
         `ring_sum O (gamma0gens M) (\j. if j = m then (w:mat2->R) m else ring_0
           O)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
          BETA_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0;
                       RING_MUL_LID; RING_MUL_LZERO];
          ASM_SIMP_TAC[RING_SUM_DELTA]]];
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                           `s2:(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b1:mat2->mat2->int`
          (X_CHOOSE_THEN `c1:R` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b2:mat2->mat2->int`
          (X_CHOOSE_THEN `c2:R` STRIP_ASSUME_TAC)))) THEN
      MAP_EVERY EXISTS_TAC [`\m j:mat2. (b1:mat2->mat2->int) m j - b2 m j`;
                            `ring_sub O c1 c2:R`] THEN
      ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [SUBGOAL_THEN
         `cusp_form 2 (congruence_subgroup_0 M)
             ((s1:(complex->complex)->complex->complex) f)
           /\
          cusp_form 2 (congruence_subgroup_0 M)
              ((s2:(complex->complex)->complex->complex) f)
            /\
          (m:mat2) IN congruence_subgroup_0 M` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[HECKEOPS_CUSP; GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS;
           SUBSET];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`M:num`; `(s1:(complex->complex)->complex->complex) f`;
                       `(s2:(complex->complex)->complex->complex) f`; `m:mat2`]
                      EPERIOD_SUB_CUSP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[int_sub_th; CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB];
        SUBGOAL_THEN `(w:mat2->R) m IN ring_carrier O` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS `ring_sub O (ring_mul O c1 ((w:mat2->R) m)) (ring_mul
          O c2 (w m))` THEN
        CONJ_TAC THENL [MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS
         `ring_sum O (gamma0gens M)
           (\j. ring_sub O (ring_mul O (ring_of_int O ((b1:mat2->mat2->int) m
             j)) ((w:mat2->R) j))
                           (ring_mul O (ring_of_int O (b2 m j)) (w j)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
          BETA_TAC THEN REWRITE_TAC[RING_OF_INT_SUB] THEN
          MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[RING_OF_INT];
          MATCH_MP_TAC RING_SUM_SUB THEN ASM_SIMP_TAC[RING_MUL; RING_OF_INT]]];
      MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                           `s2:(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b1:mat2->mat2->int`
          (X_CHOOSE_THEN `c1:R` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b2:mat2->mat2->int`
          (X_CHOOSE_THEN `c2:R` STRIP_ASSUME_TAC)))) THEN
      MAP_EVERY EXISTS_TAC
       [`\m k:mat2. isum (gamma0gens M) (\j. (b1:mat2->mat2->int) m j * b2 j
         k)`;
        `ring_mul O c1 c2:R`] THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 M)
         ((s2:(complex->complex)->complex->complex) f)`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[HECKEOPS_CUSP; GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS];
           ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `vsum (gamma0gens M) (\j. Cx(real_of_int((b1:mat2->mat2->int) m j)) *
            vsum (gamma0gens M) (\k. Cx(real_of_int(b2 j k)) * eperiod f k))`
              THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:mat2` THEN
          DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
          MP_TAC(ISPECL [`O:R ring`; `gamma0gens M`; `w:mat2->R`; `eperiod f`;
                         `(b1:mat2->mat2->int) m`; `b2:mat2->mat2->int`]
                           E4C_COMPSUM) THEN
          ASM_REWRITE_TAC[] THEN SMT_TAC[]];
        SUBGOAL_THEN `(w:mat2->R) m IN ring_carrier O` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`O:R ring`; `gamma0gens M`; `w:mat2->R`; `\k:mat2.
          Cx(&0)`;
                       `(b1:mat2->mat2->int) m`; `b2:mat2->mat2->int`]
                         E4C_COMPSUM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
        TRANS_TAC EQ_TRANS
         `ring_sum O (gamma0gens M) (\j. ring_mul O c2
            (ring_mul O (ring_of_int O ((b1:mat2->mat2->int) m j)) ((w:mat2->R)
              j)))` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_SUM_LMUL; RING_MUL; RING_OF_INT] THEN
          SUBGOAL_THEN
           `ring_mul O c1 ((w:mat2->R) m) =
            ring_sum O (gamma0gens M)
             (\j. ring_mul O (ring_of_int O ((b1:mat2->mat2->int) m j)) (w j))`
          (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          UNDISCH_TAC `(w:mat2->R) m IN ring_carrier O` THEN
          UNDISCH_TAC `(c1:R) IN ring_carrier O` THEN
          UNDISCH_TAC `(c2:R) IN ring_carrier O` THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
          MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
          BETA_TAC THEN
          SUBGOAL_THEN
           `ring_mul O c2 ((w:mat2->R) j) =
            ring_sum O (gamma0gens M)
             (\k. ring_mul O (ring_of_int O ((b2:mat2->mat2->int) j k)) (w k))`
          (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(w:mat2->R) j IN ring_carrier O` MP_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          MP_TAC(ISPECL [`O:R ring`; `(b1:mat2->mat2->int) m j`] RING_OF_INT)
            THEN
          UNDISCH_TAC `(c2:R) IN ring_carrier O` THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC]]]) in
  let E4C_HECKEC = prove
   (`!M l (e:mat2->mat2->int) f m.
       (!A fhom:mat2->complex.
          A IN congruence_subgroup_0 M /\
          (!x y. x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M
                 ==> fhom(ring_matrix_mul integer_ring x y) = fhom x + fhom y)
          ==> fhom A = vsum (gamma0gens M) (\g. Cx(real_of_int(e A g)) * fhom
            g))
       ==> ~(M = 0) /\ prime l /\ ~(l divides M) /\
           cusp_form 2 (congruence_subgroup_0 M) f /\
           m IN congruence_subgroup_0 M
           ==> eperiod (hecke l 2 f) m =
               vsum (gamma0gens M)
                (\j.
                 Cx(real_of_int(isum (hecke_matrices l)
                                (\K. e (hcoc M l m K) j))) *
                     eperiod f j)`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun eth -> STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l,M)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(gamma0gens M)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0GENS]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(hecke_matrices l) /\
        (!K. K IN hecke_matrices l ==> hcoc M l m K IN congruence_subgroup_0
      M)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `l:num`; `hecke_matrices l`]
             GAMMA0_HECKE_DATUM_PROPS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GAMMA0_HECKE_DATUM_HNF]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `l:num`; `f:complex->complex`]
      EPERIOD_COHOM1_HECKET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `m:mat2`) THEN
    ASM_REWRITE_TAC[RESTRICTION; cohom1_heckeT; cohom1_hecke] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_SUM_CADD] THEN
    TRANS_TAC EQ_TRANS
     `vsum (hecke_matrices l) (\K. vsum (gamma0gens M)
         (\j. Cx(real_of_int(e (hcoc M l m K) j)) *
          eperiod (f:complex->complex)
           j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `K:mat2` THEN DISCH_TAC THEN BETA_TAC
       THEN
      SUBGOAL_THEN `hcoc M l m K IN congruence_subgroup_0 M` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC eth THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`M:num`; `f:complex->complex`] EPERIOD_PARABOLIC_HOM) THEN
      ASM_REWRITE_TAC[sl2z_parabolic_hom] THEN MESON_TAC[];
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN BETA_TAC
        THEN
      REWRITE_TAC[int_isum; GSYM VSUM_CX] THEN
        ASM_SIMP_TAC[VSUM_COMPLEX_RMUL]])) in
  let E4C_HECKER = prove
   (`!M l (O:R ring) (z:int^2^2->R) (w:mat2->R) lam (e:mat2->mat2->int) m.
       (!A fhom:mat2->R.
          A IN congruence_subgroup_0 M /\
          (!x. x IN congruence_subgroup_0 M ==> fhom x IN ring_carrier O) /\
          (!x y. x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M
                 ==> fhom(ring_matrix_mul integer_ring x y) =
                     ring_add O (fhom x) (fhom y))
          ==> fhom A = ring_sum O (gamma0gens M)
                        (\g. ring_mul O (ring_of_int O (e A g)) (fhom g)))
       ==> ~(M = 0) /\ prime l /\ ~(l divides M) /\
           z IN period_parabolic_homs
             (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring
               M))))
             (ring_module O) /\
           (!m. w m = z m)
             /\
           (!g. g IN cohcarrier_gamma_h M
             (group_carrier(unit_group(integer_mod_ring M)))
                ==> cohcarrier_hecke_t M
                  (group_carrier(unit_group(integer_mod_ring M)))
                      l (ring_module O) z g = ring_mul O lam (z g)) /\
           m IN congruence_subgroup_0 M
           ==> ring_mul O lam (w m) =
               ring_sum O (gamma0gens M)
                (\j. ring_mul O
                 (ring_of_int O (isum (hecke_matrices l) (\K. e (hcoc M l m
                  K) j)))
                                (w j))`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun eth -> STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l,M)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(gamma0gens M) /\
        gamma0gens M SUBSET congruence_subgroup_0 M`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[GAMMA0GENS]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(hecke_matrices l) /\
        (!K. K IN hecke_matrices l ==> hcoc M l m K IN congruence_subgroup_0
      M)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `l:num`; `hecke_matrices l`]
             GAMMA0_HECKE_DATUM_PROPS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GAMMA0_HECKE_DATUM_HNF]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`] E4C_ZCONV)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `!j. j IN gamma0gens M ==> (w:mat2->R) j IN ring_carrier O`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!(m:mat2). m = m`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT]; ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group(FST(ring_module(O:R ring)))` ASSUME_TAC THENL
     [REWRITE_TAC[ring_module; FST; ABELIAN_RING_ADDITIVE_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(m:mat2) IN
        cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(m:mat2) IN
        congruence_subgroup_0 M /\
      group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (congruence_subgroup_0 M),
        FST(ring_module(O:R ring))) z`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_TOP] THEN
      UNDISCH_TAC
       `(z:int^2^2->R) IN period_parabolic_homs
         (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
         (ring_module(O:R ring))` THEN
      ASM_SIMP_TAC[period_parabolic_homs; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul O lam ((w:mat2->R) m) =
      cohom1_heckeT M l (FST(ring_module(O:R ring))) w m`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `(m:mat2)` o
        check (fun th ->
          can (find_term (fun t ->
            is_const t && fst(dest_const t) = "cohcarrier_hecke_t"))
              (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `w = (z:int^2^2->R)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`M:num`; `l:num`; `ring_module(O:R ring)`; `z:int^2^2->R`;
                     `(m:mat2)`]
             COHCARRIER_HECKE_T_EQ_COHOM1_HECKET) THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    UNDISCH_THEN
     `!m. (w:mat2->R) m = z m`
     (K ALL_TAC) THEN
    ASM_REWRITE_TAC[cohom1_heckeT; cohom1_hecke; RESTRICTION; ring_module; FST]
      THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum O (hecke_matrices l) (\K. ring_sum O (gamma0gens M)
        (\j. ring_mul O (ring_of_int O (e (hcoc M l m K) j)) ((w:mat2->R) j)))`
          THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `K:mat2` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC eth THEN ASM_SMT_TAC[];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_INT]; DISCH_THEN
        SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
      BETA_TAC THEN
      ASM_SIMP_TAC[RING_OF_INT_ISUM; GSYM RING_SUM_RMUL; RING_OF_INT]])) in
  let E4C_REP = prove
   (`!M S (O:R ring) (z:int^2^2->R) (w:mat2->R) lam.
     ~(M = 0) /\ (!q. prime q /\ q divides M ==> q IN S) /\
     z IN period_parabolic_homs
       (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
       (ring_module O) /\
     (!m. w m = z m) /\
     (!l. prime l /\ ~(l divides M) /\ ~(l IN S)
          ==> lam l IN ring_carrier O /\
              !g. g IN cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M)))
                  ==> cohcarrier_hecke_t M
                    (group_carrier(unit_group(integer_mod_ring M))) l
                        (ring_module O) z g = ring_mul O (lam l) (z g))
     ==> (!l. prime l /\ ~(l divides M) /\ ~(l IN S)
              ==> ?b. lam l IN ring_carrier O /\
                 (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\
                  m IN gamma0gens M
                        ==> eperiod (hecke l 2 f) m =
                            vsum (gamma0gens M) (\j. Cx(real_of_int(b m j)) *
                              eperiod f j)) /\
                 (!m. m IN gamma0gens M
                      ==> ring_mul O (lam l) (w m) =
                          ring_sum O (gamma0gens M)
                           (\j. ring_mul O (ring_of_int O (b m j)) (w j)))) /\
         !s. gamma0_hecke_algebra_ops M S s
             ==> ?b c. c IN ring_carrier O /\
               (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\
                m IN gamma0gens M
                      ==> eperiod (s f) m =
                          vsum (gamma0gens M) (\j. Cx(real_of_int(b m j)) *
                            eperiod f j)) /\
               (!m. m IN gamma0gens M
                    ==> ring_mul O c (w m) =
                        ring_sum O (gamma0gens M)
                         (\j. ring_mul O (ring_of_int O (b m j)) (w j)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
       "eig"))))) THEN
    MP_TAC(ISPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`] E4C_ZCONV)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wc")
     (CONJUNCTS_THEN2 (LABEL_TAC "wa") (LABEL_TAC "wp"))) THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    MP_TAC(REWRITE_RULE[ASSUME `~(M = 0)`; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
            (SPEC `M:num` GAMMA0_HOM_COORDS_RING)) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:mat2->mat2->int` (fun eth ->
      SUBGOAL_THEN
       `(!A fhom:mat2->complex.
           A IN congruence_subgroup_0 M /\
           (!x y. x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M
                  ==> fhom(ring_matrix_mul integer_ring x y) = fhom x + fhom y)
           ==> fhom A = vsum (gamma0gens M) (\g. Cx(real_of_int(e A g)) * fhom
             g)) /\
        (!A fhom:mat2->R.
           A IN congruence_subgroup_0 M /\
           (!x. x IN congruence_subgroup_0 M ==> fhom x IN ring_carrier O) /\
           (!x y. x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M
                  ==> fhom(ring_matrix_mul integer_ring x y) =
                      ring_add O (fhom x) (fhom y))
           ==> fhom A = ring_sum O (gamma0gens M)
                         (\g. ring_mul O (ring_of_int O (e A g)) (fhom g)))`
       (CONJUNCTS_THEN2 (LABEL_TAC "hc" o MATCH_MP E4C_HECKEC)
                        (LABEL_TAC "hr" o MATCH_MP E4C_HECKER))
      THENL [MP_TAC eth THEN SMT_TAC[]; ALL_TAC])) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      EXISTS_TAC `\m j:mat2. isum (hecke_matrices l)
          (\K. (e:mat2->mat2->int) (hcoc M l m
        K) j)` THEN
      REWRITE_TAC[] THEN USE_THEN "eig" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
          THEN
        UNDISCH_TAC `(m:mat2) IN gamma0gens M` THEN
        UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN
        SET_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "hr" MATCH_MP_TAC THEN
        EXISTS_TAC `z:int^2^2->R` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(m:mat2) IN gamma0gens M` THEN
        UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN
        SET_TAC[]];
      DISCH_THEN(LABEL_TAC "hk")] THEN
    MATCH_MP_TAC E4C_REPIND THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN USE_THEN "wc" MATCH_MP_TAC THEN
      UNDISCH_TAC `(j:mat2) IN gamma0gens M` THEN
      UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN SET_TAC[];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN USE_THEN "hk" (MP_TAC o SPEC
        `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SMT_TAC[]]]) in
  let E4C_HREP = prove
   (`!M (O:R ring) (w:mat2->R) s (b:mat2->mat2->int) c.
       ~(M = 0) /\ heckeops M s /\ c IN ring_carrier O /\
       (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
              ==> eperiod (s f) m =
                  vsum (gamma0gens M) (\j. Cx(real_of_int(b m j)) * eperiod f
                    j)) /\
       (!m. m IN gamma0gens M
            ==> ring_mul O c (w m) =
                ring_sum O (gamma0gens M)
                 (\j. ring_mul O (ring_of_int O (b m j)) (w j)))
       ==> c IN ring_carrier O /\
           (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
                  ==> eperiod (heckerest M s f) m =
                      vsum (gamma0gens M) (\j. Cx(real_of_int(b m j)) * eperiod
                        f j)) /\
           (!m. m IN gamma0gens M
                ==> ring_mul O c (w m) =
                    ring_sum O (gamma0gens M)
                     (\j. ring_mul O (ring_of_int O (b m j)) (w j)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(m:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [UNDISCH_TAC `(m:mat2) IN gamma0gens M` THEN
      UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN SET_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `eperiod ((s:(complex->complex)->complex->complex) f) m`
      THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EPERIOD_UHP_EQ THEN
      MP_TAC(ISPECL [`M:num`; `heckerest M s f`; `m:mat2`]
        CUSP_FORM_GAMMA0_PARTS) THEN
      ASM_SIMP_TAC[HECKEREST_CUSP; HECKEREST_UHP] THEN MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let E4C_UNIQ = prove
   (`!M (O:R ring) z (w:mat2->R) x (b1:mat2->mat2->int) b2 c1 c2 m0.
       ~(M = 0) /\ gamma0_genus_formula_le_dim_s2 M /\
       integral_domain O /\ ring_char O = 0 /\
       z IN period_parabolic_homs
         (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
         (ring_module O) /\
       (!m. w m = z m) /\
       m0 IN gamma0gens M /\ ~(w m0 = ring_0 O) /\
       c1 IN ring_carrier O /\
       (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
              ==> eperiod (x f) m =
                  vsum (gamma0gens M) (\j. Cx(real_of_int(b1 m j)) * eperiod f
                    j)) /\
       (!m. m IN gamma0gens M
            ==> ring_mul O c1 (w m) =
                ring_sum O (gamma0gens M)
                 (\j. ring_mul O (ring_of_int O (b1 m j)) (w j))) /\
       c2 IN ring_carrier O /\
       (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
              ==> eperiod (x f) m =
                  vsum (gamma0gens M) (\j. Cx(real_of_int(b2 m j)) * eperiod f
                    j)) /\
       (!m. m IN gamma0gens M
            ==> ring_mul O c2 (w m) =
                ring_sum O (gamma0gens M)
                 (\j. ring_mul O (ring_of_int O (b2 m j)) (w j)))
       ==> c1 = c2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    SUBGOAL_THEN `!j. j IN gamma0gens M ==> (w:mat2->R) j IN ring_carrier O`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`]
       E4C_ZCONV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      UNDISCH_TAC `gamma0gens M SUBSET congruence_subgroup_0 M` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`;
                   `\j. (b1:mat2->mat2->int) m0 j - b2 m0 j`] E4C_KILL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[int_sub_th; CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
      ASM_SIMP_TAC[VSUM_SUB; COMPLEX_SUB_0] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_THEN
     `!m. (w:mat2->R) m = z m`
     (K ALL_TAC) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum (O:R ring) (gamma0gens M)
        (\j. ring_mul O (ring_of_int O ((b1:mat2->mat2->int) m0 j - b2 m0 j))
                         ((w:mat2->R) j)) =
      ring_sub O
       (ring_sum O (gamma0gens M) (\j. ring_mul O (ring_of_int O (b1 m0 j)) (w
         j)))
       (ring_sum O (gamma0gens M) (\j. ring_mul O (ring_of_int O (b2 m0 j)) (w
         j)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_SUM_SUB; RING_MUL; RING_OF_INT] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[RING_OF_INT_SUB; RING_SUB_RDISTRIB; RING_OF_INT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUM] THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`O:R ring`; `(w:mat2->R) m0`] THEN ASM_SIMP_TAC[]) in
  let E4C_WNZ = prove
   (`!M (O:R ring) z (w:mat2->R).
       ~(M = 0) /\
       z IN period_parabolic_homs
         (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
         (ring_module O) /\
       (!m. w m = z m) /\
       (?g. g IN cohcarrier_gamma_h M
                   (group_carrier(unit_group(integer_mod_ring M))) /\
            ~(z g = ring_0 O))
       ==> ?m0. m0 IN gamma0gens M /\ ~(w m0 = ring_0 O)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    MP_TAC(SPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`]
           E4C_ZCONV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((w:mat2->R) A = ring_0 O)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_THEN
     `!m. (w:mat2->R) m =
          z m`
     (K ALL_TAC) THEN
    MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_HOM_COORDS_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:mat2->int`
     (MP_TAC o SPECL [`O:R ring`; `w:mat2->R`] o CONJUNCT2)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    ASM_CASES_TAC `!m0. m0 IN gamma0gens M ==> (w:mat2->R) m0 = ring_0 O` THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    UNDISCH_TAC `~((w:mat2->R) A = ring_0 O)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]) in
  let E4C_RADD = prove
   (`!M (O:R ring) (w:mat2->R) (x:(complex->complex)->complex->complex) y
      (b1:mat2->mat2->int) b2 c1 c2.
       ~(M = 0) /\
       (!m. m IN gamma0gens M ==> w m IN ring_carrier O) /\
       (!f. cusp_form 2 (congruence_subgroup_0 M) f
            ==> cusp_form 2 (congruence_subgroup_0 M) (x f) /\
                cusp_form 2 (congruence_subgroup_0 M) (y f)) /\
       c1 IN ring_carrier O /\
       (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
              ==> eperiod (x f) m =
                  vsum (gamma0gens M) (\j. Cx(real_of_int(b1 m j)) * eperiod f
                    j)) /\
       (!m. m IN gamma0gens M
            ==> ring_mul O c1 (w m) =
                ring_sum O (gamma0gens M)
                 (\j. ring_mul O (ring_of_int O (b1 m j)) (w j))) /\
       c2 IN ring_carrier O /\
       (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
              ==> eperiod (y f) m =
                  vsum (gamma0gens M) (\j. Cx(real_of_int(b2 m j)) * eperiod f
                    j)) /\
       (!m. m IN gamma0gens M
            ==> ring_mul O c2 (w m) =
                ring_sum O (gamma0gens M)
                 (\j. ring_mul O (ring_of_int O (b2 m j)) (w j)))
       ==> ring_add O c1 c2 IN ring_carrier O /\
           (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
                  ==> eperiod (\z. x f z + y f z) m =
                      vsum (gamma0gens M)
                       (\j. Cx(real_of_int(b1 m j + b2 m j)) * eperiod f j)) /\
           (!m. m IN gamma0gens M
                ==> ring_mul O (ring_add O c1 c2) (w m) =
                    ring_sum O (gamma0gens M)
                     (\j. ring_mul O (ring_of_int O (b1 m j + b2 m j))
                      (w j)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN
       `cusp_form 2 (congruence_subgroup_0 M)
           ((x:(complex->complex)->complex->complex) f) /\
        cusp_form 2 (congruence_subgroup_0 M)
            ((y:(complex->complex)->complex->complex) f) /\
        (m:mat2) IN congruence_subgroup_0 M` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\z. (x:(complex->complex)->complex->complex) f z + y f z) =
        (\z. Cx(&1) * x f z + Cx(&1) * y f z)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MP_TAC(SPECL [`(x:(complex->complex)->complex->complex) f`;
                    `(y:(complex->complex)->complex->complex) f`;
                    `Cx(&1)`; `Cx(&1)`; `m:mat2`] EPERIOD_LINEAR) THEN
      ANTS_TAC THENL
       [MP_TAC(SPECL [`M:num`; `(x:(complex->complex)->complex->complex) f`;
                      `m:mat2`] CUSP_FORM_GAMMA0_PARTS) THEN
        MP_TAC(SPECL [`M:num`; `(y:(complex->complex)->complex->complex) f`;
                      `m:mat2`] CUSP_FORM_GAMMA0_PARTS) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LID; int_add_th; CX_ADD; COMPLEX_ADD_RDISTRIB;
                   VSUM_ADD];
      SUBGOAL_THEN `(w:mat2->R) m IN ring_carrier O` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_add O (ring_mul O c1 ((w:mat2->R) m)) (ring_mul O c2 (w m))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `ring_sum O (gamma0gens M)
         (\j. ring_add O
               (ring_mul O (ring_of_int O ((b1:mat2->mat2->int) m j))
                           ((w:mat2->R) j))
               (ring_mul O (ring_of_int O (b2 m j)) (w j)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
        BETA_TAC THEN REWRITE_TAC[RING_OF_INT_ADD] THEN
        MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[RING_OF_INT];
        MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[RING_MUL; RING_OF_INT]]]) in
  let E4C_RMUL = prove
   (`!M (O:R ring) (w:mat2->R) (x:(complex->complex)->complex->complex) y
      (b1:mat2->mat2->int) b2 c1 c2.
       ~(M = 0) /\
       (!m. m IN gamma0gens M ==> w m IN ring_carrier O) /\
       (!f. cusp_form 2 (congruence_subgroup_0 M) f
            ==> cusp_form 2 (congruence_subgroup_0 M) (x f) /\
                cusp_form 2 (congruence_subgroup_0 M) (y f)) /\
       c1 IN ring_carrier O /\
       (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
              ==> eperiod (x f) m =
                  vsum (gamma0gens M) (\j. Cx(real_of_int(b1 m j)) * eperiod f
                    j)) /\
       (!m. m IN gamma0gens M
            ==> ring_mul O c1 (w m) =
                ring_sum O (gamma0gens M)
                 (\j. ring_mul O (ring_of_int O (b1 m j)) (w j))) /\
       c2 IN ring_carrier O /\
       (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
              ==> eperiod (y f) m =
                  vsum (gamma0gens M) (\j. Cx(real_of_int(b2 m j)) * eperiod f
                    j)) /\
       (!m. m IN gamma0gens M
            ==> ring_mul O c2 (w m) =
                ring_sum O (gamma0gens M)
                 (\j. ring_mul O (ring_of_int O (b2 m j)) (w j)))
       ==> ring_mul O c1 c2 IN ring_carrier O /\
           (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
                  ==> eperiod (x (y f)) m =
                      vsum (gamma0gens M)
                       (\k. Cx(real_of_int(isum (gamma0gens M)
                                               (\j. b1 m j * b2 j k))) *
                            eperiod f k)) /\
           (!m. m IN gamma0gens M
                ==> ring_mul O (ring_mul O c1 c2) (w m) =
                    ring_sum O (gamma0gens M)
                     (\k. ring_mul O
                           (ring_of_int O (isum (gamma0gens M)
                                                (\j. b1 m j * b2 j k)))
                           (w k)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 M)
         ((y:(complex->complex)->complex->complex) f)`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `vsum (gamma0gens M) (\j. Cx(real_of_int((b1:mat2->mat2->int) m j)) *
            vsum (gamma0gens M) (\k. Cx(real_of_int(b2 j k)) * eperiod f k))`
              THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:mat2` THEN
          DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
          MP_TAC(ISPECL [`O:R ring`; `gamma0gens M`; `w:mat2->R`; `eperiod f`;
                         `(b1:mat2->mat2->int) m`; `b2:mat2->mat2->int`]
                           E4C_COMPSUM) THEN
          ASM_REWRITE_TAC[] THEN SMT_TAC[]];
        SUBGOAL_THEN `(w:mat2->R) m IN ring_carrier O` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`O:R ring`; `gamma0gens M`; `w:mat2->R`; `\k:mat2.
          Cx(&0)`;
                       `(b1:mat2->mat2->int) m`; `b2:mat2->mat2->int`]
                         E4C_COMPSUM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
        TRANS_TAC EQ_TRANS
         `ring_sum O (gamma0gens M) (\j. ring_mul O c2
            (ring_mul O (ring_of_int O ((b1:mat2->mat2->int) m j)) ((w:mat2->R)
              j)))` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_SUM_LMUL; RING_MUL; RING_OF_INT] THEN
          SUBGOAL_THEN
           `ring_mul O c1 ((w:mat2->R) m) =
            ring_sum O (gamma0gens M)
             (\j. ring_mul O (ring_of_int O ((b1:mat2->mat2->int) m j)) (w j))`
          (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          UNDISCH_TAC `(w:mat2->R) m IN ring_carrier O` THEN
          UNDISCH_TAC `(c1:R) IN ring_carrier O` THEN
          UNDISCH_TAC `(c2:R) IN ring_carrier O` THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
          MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
          BETA_TAC THEN
          SUBGOAL_THEN
           `ring_mul O c2 ((w:mat2->R) j) =
            ring_sum O (gamma0gens M)
             (\k. ring_mul O (ring_of_int O ((b2:mat2->mat2->int) j k)) (w k))`
          (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(w:mat2->R) j IN ring_carrier O` MP_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          MP_TAC(ISPECL [`O:R ring`; `(b1:mat2->mat2->int) m j`] RING_OF_INT)
            THEN
          UNDISCH_TAC `(c2:R) IN ring_carrier O` THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC]]) in
  let E4C_RONE = prove
   (`!M (O:R ring) (w:mat2->R).
       ~(M = 0) /\ (!m. m IN gamma0gens M ==> w m IN ring_carrier O)
       ==> ring_1 O IN ring_carrier O /\
           (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
                  ==> eperiod (heckerest M (\f. f) f) m =
                      vsum (gamma0gens M)
                       (\j. Cx(real_of_int(if j = m then &1 else &0)) *
                            eperiod f j)) /\
           (!m. m IN gamma0gens M
                ==> ring_mul O (ring_1 O) (w m) =
                    ring_sum O (gamma0gens M)
                     (\j. ring_mul O (ring_of_int O (if j = m then &1 else &0))
                                     (w j)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    MP_TAC(ISPECL [`M:num`; `O:R ring`; `w:mat2->R`; `\f:complex->complex. f`;
                   `\m j:mat2. if j = m then &1 else &0:int`; `ring_1 O:R`]
                  E4C_HREP) THEN
    BETA_TAC THEN REWRITE_TAC[HECKEOPS_ID; RING_1] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; COMPLEX_MUL_LID;
                    COMPLEX_MUL_LZERO] THEN
        ONCE_REWRITE_TAC[MESON[] `!j. (if j = m then (eperiod f j:complex) else
          Cx(&0)) =
                                       (if j = m then eperiod f m else Cx(&0))`]
                                         THEN
        ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA];
        ASM_SIMP_TAC[RING_MUL_LID] THEN CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS
         `ring_sum O (gamma0gens M) (\j. if j = m then (w:mat2->R) m else ring_0
           O)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:mat2` THEN DISCH_TAC THEN
          BETA_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0;
                       RING_MUL_LID; RING_MUL_LZERO];
          ASM_SIMP_TAC[RING_SUM_DELTA]]]) in
  prove
   (`!M S (O:R ring) z lam.
      ~(M = 0) /\ (!q. prime q /\ q divides M ==> q IN S) /\
      gamma0_genus_formula_le_dim_s2 M /\ integral_domain O /\ ring_char O = 0
        /\
      z IN period_parabolic_homs
             (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring
               M)))) (ring_module O) /\
      (?g. g IN cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring
        M))) /\ ~(z g = ring_0 O)) /\
      (!l. prime l /\ ~(l divides M) /\ ~(l IN S)
           ==> lam l IN ring_carrier O /\
               !g. g IN cohcarrier_gamma_h M
                 (group_carrier(unit_group(integer_mod_ring M)))
                   ==> cohcarrier_hecke_t M
                     (group_carrier(unit_group(integer_mod_ring M))) l
                         (ring_module O) z g = ring_mul O (lam l) (z g))
      ==> ?psi. ring_homomorphism (gamma0_hecke_algebra M S,O) psi /\
                !l. prime l /\ ~(l divides M) /\ ~(l IN S)
                    ==> psi (heckerest M (hecke l 2)) = lam l`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `w = \m:mat2. (z:int^2^2->R) m` THEN
    SUBGOAL_THEN
     `!m. (w:mat2->R) m = z m`
    (LABEL_TAC "wdef") THENL [EXPAND_TAC "w" THEN REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> let th' = MATCH_MP GAMMA0GENS th in
      ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
    MP_TAC(ISPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`] E4C_ZCONV)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`] E4C_WNZ)
      THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `m0:mat2` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`M:num`; `S:num->bool`; `O:R ring`; `z:int^2^2->R`;
                   `w:mat2->R`; `lam:num->R`] E4C_REP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "ops"))] THEN
    SUBGOAL_THEN
     `!(x:(complex->complex)->complex->complex) (b1:mat2->mat2->int) b2 (c1:R)
       c2.
        (c1 IN ring_carrier O /\
        (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
               ==> eperiod (x f) m =
                   vsum (gamma0gens M)
                    (\j. Cx(real_of_int(b1 m j)) * eperiod f j)) /\
        (!m. m IN gamma0gens M
             ==> ring_mul O c1 ((w:mat2->R) m) =
                 ring_sum O (gamma0gens M)
                  (\j. ring_mul O (ring_of_int O (b1 m j)) (w j)))) /\
        (c2 IN ring_carrier O /\
        (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
               ==> eperiod (x f) m =
                   vsum (gamma0gens M)
                    (\j. Cx(real_of_int(b2 m j)) * eperiod f j)) /\
        (!m. m IN gamma0gens M
             ==> ring_mul O c2 ((w:mat2->R) m) =
                 ring_sum O (gamma0gens M)
                  (\j. ring_mul O (ring_of_int O (b2 m j)) (w j))))
        ==> c1 = c2`
    (LABEL_TAC "uniq") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`M:num`; `O:R ring`; `z:int^2^2->R`; `w:mat2->R`;
                     `(x:(complex->complex)->complex->complex)`;
                       `b1:mat2->mat2->int`;
                     `b2:mat2->mat2->int`; `c1:R`; `c2:R`; `m0:mat2`] E4C_UNIQ)
                       THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "wdef" (K ALL_TAC) THEN
    SUBGOAL_THEN `!m. m IN gamma0gens M ==> (w:mat2->R) m IN ring_carrier O`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(x:(complex->complex)->complex->complex) f. x IN
       ring_carrier(gamma0_hecke_algebra M S)
            ==> cusp_form 2 (congruence_subgroup_0 M) (x f)`
    (LABEL_TAC "cusp") THENL
     [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      ASM_MESON_TAC[HECKEREST_CUSP; GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS];
      ALL_TAC] THEN
    ABBREV_TAC
     `(psi:((complex->complex)->complex->complex)->R) =
      \x. @c. ?b:mat2->mat2->int. c IN ring_carrier O /\
           (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
                  ==> eperiod (x f) m =
                      vsum (gamma0gens M)
                       (\j. Cx(real_of_int(b m j)) * eperiod f j)) /\
           (!m. m IN gamma0gens M
                ==> ring_mul O c ((w:mat2->R) m) =
                    ring_sum O (gamma0gens M)
                     (\j. ring_mul O (ring_of_int O (b m j)) (w j)))` THEN
    SUBGOAL_THEN
     `!(x:(complex->complex)->complex->complex). x IN
       ring_carrier(gamma0_hecke_algebra M S)
          ==> ?b:mat2->mat2->int. (psi x) IN ring_carrier O /\
              (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\
               m IN gamma0gens M
                     ==> eperiod (x f) m =
                         vsum (gamma0gens M)
                          (\j. Cx(real_of_int(b m j)) * eperiod f j)) /\
              (!m. m IN gamma0gens M
                   ==> ring_mul O (psi x) ((w:mat2->R) m) =
                       ring_sum O (gamma0gens M)
                        (\j. ring_mul O (ring_of_int O (b m j)) (w j)))`
    (LABEL_TAC "ex") THENL
     [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
      X_GEN_TAC `(x:(complex->complex)->complex->complex)` THEN
      DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXPAND_TAC "psi" THEN BETA_TAC THEN
      CONV_TAC SELECT_CONV THEN
      REMOVE_THEN "ops" (MP_TAC o SPEC `s:(complex->complex)->complex->complex`)
        THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:mat2->mat2->int` (X_CHOOSE_THEN `c:R`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`c:R`; `b:mat2->mat2->int`] THEN
      MATCH_MP_TAC E4C_HREP THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(x:(complex->complex)->complex->complex) (b:mat2->mat2->int) (c:R).
        x IN ring_carrier(gamma0_hecke_algebra M S) /\
        (c IN ring_carrier O /\
        (!f m. cusp_form 2 (congruence_subgroup_0 M) f /\ m IN gamma0gens M
               ==> eperiod (x f) m =
                   vsum (gamma0gens M)
                    (\j. Cx(real_of_int(b m j)) * eperiod f j)) /\
        (!m. m IN gamma0gens M
             ==> ring_mul O c ((w:mat2->R) m) =
                 ring_sum O (gamma0gens M)
                  (\j. ring_mul O (ring_of_int O (b m j)) (w j))))
        ==> (psi:((complex->complex)->complex->complex)->R) x = c`
    (LABEL_TAC "uq") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "ex" (MP_TAC o SPEC `(x:(complex->complex)->complex->complex)`)
        THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `b':mat2->mat2->int`) THEN
      USE_THEN "uniq" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`(x:(complex->complex)->complex->complex)`;
        `b':mat2->mat2->int`; `b:mat2->mat2->int`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(psi:((complex->complex)->complex->complex)->R)` THEN CONJ_TAC
      THENL
     [REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `(x:(complex->complex)->complex->complex)` THEN DISCH_TAC THEN
        USE_THEN "ex" (MP_TAC o SPEC `(x:(complex->complex)->complex->complex)`)
          THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "uq" MATCH_MP_TAC THEN
        EXISTS_TAC `\m j:mat2. if j = m then &1 else &0:int` THEN
        CONJ_TAC THENL [REWRITE_TAC[RING_1]; ALL_TAC] THEN
        REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN BETA_TAC THEN
        MATCH_MP_TAC E4C_RONE THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`(x:(complex->complex)->complex->complex)`;
          `(y:(complex->complex)->complex->complex)`] THEN
        STRIP_TAC THEN
        USE_THEN "ex" (MP_TAC o SPEC `(x:(complex->complex)->complex->complex)`)
          THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `b1:mat2->mat2->int` STRIP_ASSUME_TAC) THEN
        USE_THEN "ex" (MP_TAC o SPEC `(y:(complex->complex)->complex->complex)`)
          THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `b2:mat2->mat2->int` STRIP_ASSUME_TAC) THEN
        USE_THEN "uq" MATCH_MP_TAC THEN
        EXISTS_TAC `\m j:mat2. (b1:mat2->mat2->int) m j + b2 m j` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
        REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN BETA_TAC THEN
        MATCH_MP_TAC E4C_RADD THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        MAP_EVERY X_GEN_TAC [`(x:(complex->complex)->complex->complex)`;
          `(y:(complex->complex)->complex->complex)`] THEN
        STRIP_TAC THEN
        USE_THEN "ex" (MP_TAC o SPEC `(x:(complex->complex)->complex->complex)`)
          THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `b1:mat2->mat2->int` STRIP_ASSUME_TAC) THEN
        USE_THEN "ex" (MP_TAC o SPEC `(y:(complex->complex)->complex->complex)`)
          THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `b2:mat2->mat2->int` STRIP_ASSUME_TAC) THEN
        USE_THEN "uq" MATCH_MP_TAC THEN
        EXISTS_TAC `\m k:mat2. isum (gamma0gens M)
                        (\j. (b1:mat2->mat2->int) m j * b2 j k)` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
        REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN BETA_TAC THEN
        MATCH_MP_TAC E4C_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      USE_THEN "uq" MATCH_MP_TAC THEN
      REMOVE_THEN "hk" (MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:mat2->mat2->int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:mat2->mat2->int` THEN CONJ_TAC THENL
       [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
        ASM_SMT_TAC[gamma0_hecke_algebra_ops_RULES];
        MATCH_MP_TAC E4C_HREP THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[gamma0_hecke_algebra_ops_RULES;
                      GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS]]]);;
