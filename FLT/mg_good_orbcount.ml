(* ========================================================================= *)
(* Classes of torsion elements against cosets of Gamma_H(M), and the double  *)
(* cosets of SL2(Z) by the powers of S and of S T.                           *)
(*                                                                           *)
(* Let G be an abelian group whose M-torsion has a basis (P,Q): every R      *)
(* with R^M = 1 is P^a Q^b for exactly one pair a, b < M (the shape of       *)
(* ec_torsion_basis). Let hp be a set of exponents closed under products     *)
(* and under inverses and negatives modulo M (the residues +-h, h in a       *)
(* subgroup H of the units modulo M). The classes {T^u | u in hp} of the     *)
(* elements T of order M correspond to the right cosets of gammaH M hp in    *)
(* SL2(Z): the coset of a matrix with bottom row (c,d) goes to the class of  *)
(* P^c Q^d; an endomorphism phi of G with phi P = P^a Q^b, phi Q = P^c Q^d   *)
(* and a d - b c = 1 corresponds to the right multiplication by the matrix   *)
(* (a b; c d). Hence the number of the classes is the index of gammaH M hp   *)
(* (TORSION_CLASSES_CARD_INDEX), and the classes fixed by an endomorphism    *)
(* with phi P = Q, phi Q = P^-1 (or P^-1 Q^-1) are counted by the cosets     *)
(* fixed by S (or S T).                                                      *)
(*                                                                           *)
(* For a subgroup G0 of SL2(Z) and Gp = {x | x in G0 or -x in G0}: a double  *)
(* coset G0 x <S> is the union of the two cosets Gp x and Gp x S, a double   *)
(* coset G0 x <S T> the union of three, so that by counting the orbits of a  *)
(* permutation of order 2 or 3                                               *)
(*   2 * #(G0 \ SL2(Z) / <S>)   = #cosets(Gp) + #(cosets fixed by S),        *)
(*   3 * #(G0 \ SL2(Z) / <S T>) = #cosets(Gp) + 2 * #(cosets fixed by S T)   *)
(* (SL2Z_DOUBLE_COSETS_S_COUNT, SL2Z_DOUBLE_COSETS_ST_COUNT). Together:      *)
(* TORSION_CLASSES_FIXED_S_COUNT and TORSION_CLASSES_FIXED_ST_COUNT, the     *)
(* double coset numbers of gammaH M H from the classes fixed by phi.         *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_good_orbcount_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ram_classes.ml";;
prioritize_int();; prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/coprimelift.ml";;
type_invention_error := true;;

let mg_good_orbcount_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The orbits of a permutation of order 2 or 3 of a finite set, counted      *)
(* with its fixed points.                                                    *)
(* ------------------------------------------------------------------------- *)

let CARD_INVOLUTION_PAIRS = prove
 (`!(f:A->A) s.
     FINITE s /\ (!x. x IN s ==> f x IN s) /\ (!x. x IN s ==> f (f x) = x)
     ==> 2 * CARD {{x, f x} | x IN s} =
         CARD s + CARD {x | x IN s /\ f x = x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:A. y IN s
          ==> nsum {x | x IN s /\ {x, f x} = {y, (f:A->A) y}}
                   (\x. if f x = x then 2 else 1) = 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN s /\ {x, f x} = {y, (f:A->A) y}} = {y, (f:A->A) y}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `z:A` THEN EQ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `z:A` o REWRITE_RULE[EXTENSION] o
                   CONJUNCT2) THEN
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY];
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN SET_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(f:A->A) y = y` THENL
     [ASM_SIMP_TAC[INSERT_INSERT; NSUM_SING]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->A) (f y) = y /\ ~(y = f y)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  TRANS_TAC EQ_TRANS `nsum s (\x:A. if f x = x then 2 else 1)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x:A. {x, f x}`; `\x:A. if f x = x then 2 else 1`;
                   `s:A->bool`] NSUM_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS `nsum (IMAGE (\x:A. {x, f x}) s) (\y. 2)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NSUM_CONST; FINITE_IMAGE] THEN ARITH_TAC;
      MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET;
                 GSYM NSUM_ADD] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ARITH_TAC]);;

let CARD_ORDER3_TRIPLES = prove
 (`!(f:A->A) s.
     FINITE s /\ (!x. x IN s ==> f x IN s) /\
     (!x. x IN s ==> f (f (f x)) = x)
     ==> 3 * CARD {{x, f x, f (f x)} | x IN s} =
         CARD s + 2 * CARD {x | x IN s /\ f x = x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:A. y IN s
          ==> nsum {x | x IN s /\
                        {x, f x, f (f x)} = {y, (f:A->A) y, f (f y)}}
                   (\x. if f x = x then 3 else 1) = 3`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN s /\ {x, f x, f (f x)} = {y, (f:A->A) y, f (f y)}} =
      {y, (f:A->A) y, f (f y)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `z:A` THEN EQ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `z:A` o REWRITE_RULE[EXTENSION] o
                   CONJUNCT2) THEN
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY];
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN SET_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(f:A->A) y = y` THENL
     [ASM_SIMP_TAC[INSERT_INSERT; NSUM_SING]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->A) (f (f y)) = y` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((f:A->A) (f y) = y) /\ ~(f (f y) = f y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `(f:A->A) (f (f y)) = y` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y = (f:A->A) y) /\ ~(y = f (f y)) /\ ~(f y = f (f y))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  TRANS_TAC EQ_TRANS `nsum s (\x:A. if f x = x then 3 else 1)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x:A. {x, f x, f (f x)}`;
                   `\x:A. if f x = x then 3 else 1`;
                   `s:A->bool`] NSUM_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `nsum (IMAGE (\x:A. {x, f x, f (f x)}) s) (\y. 3)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NSUM_CONST; FINITE_IMAGE] THEN ARITH_TAC;
      MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET;
                 GSYM NSUM_LMUL; GSYM NSUM_ADD] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The powers of S and of S T on a right coset of a subgroup of SL2(Z) that  *)
(* contains -1: two, respectively three cosets. (The first lemma has the     *)
(* statement of INT_PERIODIC_EQ_REM of FLT/cohparabolicgenus.ml, which       *)
(* lies outside the files needed here.)                                      *)
(* ------------------------------------------------------------------------- *)

let mg_good_orbcount_periodic = prove
 (`!(f:int->B) k. (!n. f(n + k) = f n) ==> !n. f n = f(n rem k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m n. (f:int->B)(n + &m * k) = f n /\ f(n - &m * k) = f n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; INT_SUB_RZERO;
                GSYM INT_OF_NUM_SUC] THEN
    X_GEN_TAC `n:int` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[INT_ARITH `n + (&m + &1) * k:int = (n + &m * k) + k`];
      ASM_MESON_TAC[INT_ARITH `(n - (&m + &1) * k) + k:int = n - &m * k`]];
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(SPECL [`n:int`; `k:int`] INT_DIVISION_SIMP)] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `a:num` SUBST1_TAC)
   (SPEC `(n:int) div k` INT_IMAGE) THENL
   [ONCE_REWRITE_TAC[INT_ADD_SYM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_ARITH `--x * k + r:int = r - x * k`] THEN
    ASM_REWRITE_TAC[]]);;

let SL2Z_COSET_ZPOW_S = prove
 (`!G y. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
         y IN group_cosets modular_group G
         ==> {right_coset modular_group y (group_zpow modular_group sl2_s n) |
              n IN (:int)} =
             {y, right_coset modular_group y sl2_s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n. right_coset modular_group y (group_zpow modular_group sl2_s n)`;
    `&2:int`] mg_good_orbcount_periodic) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_2; SL2Z_GROUP; MAT2_S_IN_SL2Z;
                 MAT2_S_SQUARED] THEN
    REWRITE_TAC[GSYM SL2Z_COSET_RMUL_MUL] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`] SL2Z_COSET_RMUL_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    DISCH_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `z:mat2->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
    FIRST_X_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `n rem &2 = &0 \/ n rem &2 = &1` MP_TAC THENL
     [MP_TAC(SPECL [`n:int`; `&2:int`] INT_DIVISION) THEN INT_ARITH_TAC;
      STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; SL2Z_GROUP;
                   SL2Z_COSET_RMUL_ID; MAT2_S_IN_SL2Z]];
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `&0:int`; EXISTS_TAC `&1:int`] THEN
    SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; SL2Z_GROUP; SL2Z_COSET_RMUL_ID;
             MAT2_S_IN_SL2Z]]);;

let SL2Z_COSET_ZPOW_ST = prove
 (`!G y. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
         y IN group_cosets modular_group G
         ==>
         {right_coset modular_group y
          (group_zpow modular_group (ring_matrix_mul integer_ring sl2_s sl2_t)
           n)
              |
              n IN (:int)} =
             {y, right_coset modular_group y
              (ring_matrix_mul integer_ring sl2_s sl2_t),
              right_coset modular_group
                  (right_coset modular_group y
                   (ring_matrix_mul integer_ring sl2_s sl2_t))
                (ring_matrix_mul integer_ring sl2_s sl2_t)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_zpow modular_group
      (ring_matrix_mul integer_ring sl2_s sl2_t) (&3) =
          mat2_neg (ring_matrix_1 integer_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_NPOW; ARITH_RULE `3 = SUC(SUC(SUC 0))`; group_pow;
                SL2Z_GROUP; INTEGER_MATRIX_MUL_RID; MAT2_ST_CUBED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n. right_coset modular_group y
    (group_zpow modular_group (ring_matrix_mul integer_ring sl2_s sl2_t) n)`;
    `&3:int`] mg_good_orbcount_periodic) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; SL2Z_GROUP; MAT2_ST_IN_SL2Z] THEN
    REWRITE_TAC[GSYM SL2Z_COSET_RMUL_MUL] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`] SL2Z_COSET_RMUL_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    DISCH_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `z:mat2->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
    FIRST_X_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `n rem &3 = &0 \/ n rem &3 = &1 \/ n rem &3 = &2`
    MP_TAC THENL
     [MP_TAC(SPECL [`n:int`; `&3:int`] INT_DIVISION) THEN INT_ARITH_TAC;
      STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_ZPOW_2; SL2Z_GROUP;
                   SL2Z_COSET_RMUL_ID; MAT2_ST_IN_SL2Z;
                   SL2Z_COSET_RMUL_MUL]];
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `&0:int`; EXISTS_TAC `&1:int`; EXISTS_TAC `&2:int`] THEN
    SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_ZPOW_2; SL2Z_GROUP;
             SL2Z_COSET_RMUL_ID; MAT2_ST_IN_SL2Z; SL2Z_COSET_RMUL_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* A double coset G0 x ks, for a subgroup ks that contains -1, is the union  *)
(* of the right cosets (Gp x) z, z in ks, of Gp = {y | y in G0 or -y in G0}; *)
(* and a set of right cosets is determined by its union.                     *)
(* ------------------------------------------------------------------------- *)

let SL2Z_DOUBLE_COSET_PLUS_MINUS = prove
 (`!G0 ks x.
     G0 subgroup_of modular_group /\ ks subgroup_of modular_group /\
     mat2_neg (ring_matrix_1 integer_ring) IN ks /\
         x IN group_carrier modular_group
     ==> group_setmul modular_group (right_coset modular_group G0 x) ks =
         UNIONS {right_coset modular_group
                   (right_coset modular_group
                     {y | y IN G0 \/ mat2_neg y IN G0} x) z |
                 z IN ks}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `ks:mat2->bool` SUBGROUP_SL2Z) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_setmul modular_group (right_coset modular_group G0 x) ks <=>
        ?z. z IN ks /\
            w IN right_coset modular_group
                  (right_coset modular_group
                    {y | y IN G0 \/ mat2_neg y IN G0} x) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[RIGHT_COSET_SL2Z; group_setmul; SL2Z_GROUP; IN_IMAGE;
                IN_ELIM_THM] THEN
    EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:mat2` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:mat2` (CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `h:mat2` (CONJUNCTS_THEN2 SUBST1_TAC
         DISJ_CASES_TAC)))))) THENL
     [MAP_EVERY EXISTS_TAC
      [`ring_matrix_mul integer_ring (h:mat2) (x:mat2)`; `z:mat2`] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:mat2` THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC
       [`ring_matrix_mul integer_ring (mat2_neg h) (x:mat2)`; `ring_matrix_mul
        integer_ring (mat2_neg (ring_matrix_1 integer_ring)) (z:mat2)`] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `mat2_neg h` THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG;
                    INTEGER_MATRIX_MUL_LID]]];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC[]]);;

let SL2Z_COSETS_UNIONS_INJ = prove
 (`!G p q.
     G subgroup_of modular_group /\
     p SUBSET group_cosets modular_group G /\
         q SUBSET group_cosets modular_group G /\
     UNIONS p = UNIONS q
     ==> p = q`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `!y. y IN group_cosets modular_group G
       ==> ?w. w IN group_carrier modular_group /\ w IN y`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_COSETS] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `gm:mat2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y' w. y IN group_cosets modular_group G /\
       y' IN group_cosets modular_group G /\
             w IN group_carrier modular_group /\ w IN y /\ w IN y'
             ==> y = y'`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_COSETS] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `gm':mat2` STRIP_ASSUME_TAC)
        STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`; `w:mat2`; `gm:mat2`]
      IN_RIGHT_COSET_EQ) THEN
    MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`; `w:mat2`; `gm':mat2`]
      IN_RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[SL2Z_GROUP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p SUBSET group_cosets modular_group G /\
       q SUBSET group_cosets modular_group G /\
          UNIONS p = UNIONS q
          ==> p SUBSET q`
   (fun th -> MESON_TAC[th; SUBSET_ANTISYM]) THEN
  REWRITE_TAC[EXTENSION; IN_UNIONS; SUBSET] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The double cosets of a subgroup G0 of SL2(Z) by the powers of S: twice    *)
(* their number is the index of Gp = {x | x in G0 or -x in G0} plus the      *)
(* number of the cosets of Gp fixed by S. (The helper has the statement of   *)
(* SL2Z_SUBGROUP_PLUS_MINUS of FLT/mg_ram_qbar.ml, a file outside the        *)
(* files needed here, with -1 as a member added.)                            *)
(* ------------------------------------------------------------------------- *)

let mg_good_orbcount_pm = prove
 (`!G. G subgroup_of modular_group
       ==> {x | x IN G \/ mat2_neg x IN G} subgroup_of modular_group /\
           {x | x IN G \/ mat2_neg x IN G} SUBSET
               group_carrier modular_group /\
           mat2_neg (ring_matrix_1 integer_ring) IN
               {x | x IN G \/ mat2_neg x IN G}`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MAT2_NEG_IN_SL2Z];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `gm:mat2` THEN
      SUBGOAL_THEN `mat2_neg(mat2_adj gm) = mat2_adj(mat2_neg gm)`
      SUBST1_TAC THENL
       [SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
        REWRITE_TAC[FORALL_MAT2; mat2_adj; mat2_neg; INT_NEG_NEG];
        ASM_MESON_TAC[]];
      MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[];
        DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_RIGHT] THEN
        ASM_SIMP_TAC[];
        DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_LEFT] THEN
        ASM_SIMP_TAC[];
        DISJ1_TAC THEN
        SUBGOAL_THEN
         `ring_matrix_mul integer_ring gm gm' =
             ring_matrix_mul integer_ring (mat2_neg gm) (mat2_neg gm')`
        SUBST1_TAC THENL
         [REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG];
          ASM_SIMP_TAC[]]]];
    MESON_TAC[SUBGROUP_SL2Z];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; MAT2_NEG_NEG]]);;

let SL2Z_DOUBLE_COSETS_S_COUNT = prove
 (`!G0. G0 subgroup_of modular_group /\
        FINITE (group_cosets modular_group {x | x IN G0 \/ mat2_neg x IN G0})
        ==> 2 * CARD {group_setmul modular_group
                        (right_coset modular_group G0 x)
                        {group_zpow modular_group sl2_s n | n IN (:int)} |
                      x IN group_carrier modular_group} =
            CARD (group_cosets modular_group {x | x IN G0 \/ mat2_neg x IN G0})
                +
            CARD (sl2z_elliptic2_cosets
                   {x | x IN G0 \/ mat2_neg x IN G0})`,
  GEN_TAC THEN
  ABBREV_TAC `Gp = {x:mat2 | x IN G0 \/ mat2_neg x IN G0}` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `G0:mat2->bool` mg_good_orbcount_pm) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:mat2->bool. right_coset modular_group y sl2_s`;
                 `group_cosets modular_group Gp`] CARD_INVOLUTION_PAIRS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
      ASM_REWRITE_TAC[MAT2_S_IN_SL2Z];
      X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC SL2Z_COSET_S_S THEN EXISTS_TAC `Gp:mat2->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[sl2z_elliptic2_cosets] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier modular_group
        ==> group_setmul modular_group (right_coset modular_group G0 x)
              {group_zpow modular_group sl2_s n | n IN (:int)} =
            UNIONS {right_coset modular_group Gp x,
                    right_coset modular_group (right_coset modular_group Gp x)
                      sl2_s}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`G0:mat2->bool`;
                  `{group_zpow modular_group sl2_s n | n IN (:int)}`;
                  `x:mat2`] SL2Z_DOUBLE_COSET_PLUS_MINUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_POWERS THEN
        REWRITE_TAC[SL2Z_GROUP; MAT2_S_IN_SL2Z];
        REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `&2:int` THEN
        SIMP_TAC[GROUP_ZPOW_2; SL2Z_GROUP; MAT2_S_IN_SL2Z;
                 MAT2_S_SQUARED]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL [`Gp:mat2->bool`; `right_coset modular_group Gp x`]
      SL2Z_COSET_ZPOW_S) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_GROUP_COSETS] THEN EXISTS_TAC `x:mat2` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{group_setmul modular_group (right_coset modular_group G0 x)
       {group_zpow modular_group sl2_s n | n IN (:int)} | x IN
           group_carrier modular_group} =
    IMAGE UNIONS
     {{y, right_coset modular_group y sl2_s} | y IN
      group_cosets modular_group Gp}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_GROUP_COSETS] THEN
    X_GEN_TAC `t:mat2->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:mat2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `{right_coset modular_group Gp x,
         right_coset modular_group (right_coset modular_group Gp x) sl2_s}`
         THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `right_coset modular_group Gp x` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `x:mat2` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:(mat2->bool)->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC (X_CHOOSE_THEN `y:mat2->bool`
         (CONJUNCTS_THEN2 (X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC)
            SUBST1_TAC)))) THEN
      EXISTS_TAC `gm:mat2` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MATCH_MP_TAC SL2Z_COSETS_UNIONS_INJ THEN EXISTS_TAC `Gp:mat2->bool` THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[SL2Z_COSETS_RMUL; MAT2_S_IN_SL2Z];
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the powers of S T: three times the number of the double      *)
(* cosets is the index of Gp plus twice the number of the cosets of Gp       *)
(* fixed by S T.                                                             *)
(* ------------------------------------------------------------------------- *)

let SL2Z_DOUBLE_COSETS_ST_COUNT = prove
 (`!G0. G0 subgroup_of modular_group /\
        FINITE (group_cosets modular_group {x | x IN G0 \/ mat2_neg x IN G0})
        ==> 3 * CARD {group_setmul modular_group
                        (right_coset modular_group G0 x)
                        {group_zpow modular_group
                         (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN
                             (:int)} |
                      x IN group_carrier modular_group} =
            CARD (group_cosets modular_group {x | x IN G0 \/ mat2_neg x IN G0})
                +
            2 * CARD (sl2z_elliptic3_cosets
                       {x | x IN G0 \/ mat2_neg x IN G0})`,
  GEN_TAC THEN
  ABBREV_TAC `Gp = {x:mat2 | x IN G0 \/ mat2_neg x IN G0}` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `G0:mat2->bool` mg_good_orbcount_pm) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`\y:mat2->bool. right_coset modular_group y
          (ring_matrix_mul integer_ring sl2_s sl2_t)`;
                 `group_cosets modular_group Gp`] CARD_ORDER3_TRIPLES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
      ASM_REWRITE_TAC[MAT2_ST_IN_SL2Z];
      X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC SL2Z_COSET_ST_ST_ST THEN EXISTS_TAC `Gp:mat2->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[sl2z_elliptic3_cosets] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier modular_group
        ==> group_setmul modular_group (right_coset modular_group G0 x)
              {group_zpow modular_group
               (ring_matrix_mul integer_ring sl2_s sl2_t)
               n | n IN (:int)} =
            UNIONS {right_coset modular_group Gp x,
                    right_coset modular_group (right_coset modular_group Gp x)
                      (ring_matrix_mul integer_ring sl2_s sl2_t),
                    right_coset modular_group
                     (right_coset modular_group
                      (right_coset modular_group Gp x)
                       (ring_matrix_mul integer_ring sl2_s sl2_t))
                           (ring_matrix_mul integer_ring sl2_s sl2_t)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`G0:mat2->bool`;
                  `{group_zpow modular_group
                    (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN
                        (:int)}`;
                  `x:mat2`] SL2Z_DOUBLE_COSET_PLUS_MINUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_POWERS THEN
        REWRITE_TAC[SL2Z_GROUP; MAT2_ST_IN_SL2Z];
        REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `&3:int` THEN
        REWRITE_TAC[GROUP_NPOW; ARITH_RULE `3 = SUC(SUC(SUC 0))`;
                    group_pow; SL2Z_GROUP; INTEGER_MATRIX_MUL_RID;
                    MAT2_ST_CUBED]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL [`Gp:mat2->bool`; `right_coset modular_group Gp x`]
      SL2Z_COSET_ZPOW_ST) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_GROUP_COSETS] THEN EXISTS_TAC `x:mat2` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{group_setmul modular_group (right_coset modular_group G0 x)
       {group_zpow modular_group (ring_matrix_mul integer_ring sl2_s sl2_t) n |
        n
        IN (:int)} | x IN group_carrier modular_group} =
    IMAGE UNIONS
     {{y, right_coset modular_group y
       (ring_matrix_mul integer_ring sl2_s sl2_t),
       right_coset modular_group
           (right_coset modular_group y
            (ring_matrix_mul integer_ring sl2_s sl2_t))
                (ring_matrix_mul integer_ring sl2_s sl2_t)} |
      y IN group_cosets modular_group Gp}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_GROUP_COSETS] THEN
    X_GEN_TAC `t:mat2->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:mat2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `{right_coset modular_group Gp x,
         right_coset modular_group (right_coset modular_group Gp x)
             (ring_matrix_mul integer_ring sl2_s sl2_t),
         right_coset modular_group
          (right_coset modular_group (right_coset modular_group Gp x)
           (ring_matrix_mul integer_ring sl2_s sl2_t))
          (ring_matrix_mul integer_ring sl2_s sl2_t)}` THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `right_coset modular_group Gp x` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `x:mat2` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:(mat2->bool)->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC (X_CHOOSE_THEN `y:mat2->bool`
         (CONJUNCTS_THEN2 (X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC)
            SUBST1_TAC)))) THEN
      EXISTS_TAC `gm:mat2` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MATCH_MP_TAC SL2Z_COSETS_UNIONS_INJ THEN EXISTS_TAC `Gp:mat2->bool` THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[SL2Z_COSETS_RMUL; MAT2_ST_IN_SL2Z];
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A basis (P,Q) of the M-torsion of an abelian group, with integer          *)
(* exponents: P and Q have order M, P^a Q^b = 1 exactly when M divides a     *)
(* and b, and every element of G[M] is some P^a Q^b.                         *)
(* ------------------------------------------------------------------------- *)

let TORSION_BASIS_ZPOW_COORDS = prove
 (`!(G:A group) M P Q.
     abelian_group G /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c)))
     ==> ~(M = 0) /\
         group_element_order G P = M /\ group_element_order G Q = M /\
         (!a b:int.
            group_mul G (group_zpow G P a) (group_zpow G Q b) = group_id G <=>
            &M divides a /\ &M divides b) /\
         (!R. R IN group_carrier G /\ group_pow G R M = group_id G
              ==> ?a b:int. R = group_mul G (group_zpow G P a)
                                            (group_zpow G Q b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bas")))))) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [USE_THEN "bas" (MP_TAC o SPEC `group_id G:A`) THEN
    REWRITE_TAC[GROUP_ID; GROUP_POW_ID; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num#num` (MP_TAC o CONJUNCT1) o
               CONJUNCT1) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. group_mul G (group_pow G (P:A) a) (group_pow G Q b) = group_id G
          ==> M divides a /\ M divides b`
  (LABEL_TAC "nat") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "bas" (MP_TAC o SPEC `group_id G:A`) THEN
    REWRITE_TAC[GROUP_ID; GROUP_POW_ID; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(a MOD M,b MOD M):num#num`; `(0,0):num#num`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_POW_MOD; PAIR_EQ; MOD_LT_EQ; LT_NZ; GROUP_POW_0;
                 GROUP_MUL_LID; GROUP_ID; DIVIDES_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order G (P:A) = M /\ group_element_order G (Q:A) = M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN CONJ_TAC THEN
    X_GEN_TAC `n:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "nat" (MP_TAC o SPECL [`n:num`; `0`]) THEN
      ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_RID; GROUP_ID];
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o
                 REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
      DISCH_TAC THEN USE_THEN "nat" (MP_TAC o SPECL [`0`; `n:num`]) THEN
      ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_LID; GROUP_ID];
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o
                 REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:int. &(num_of_int(n rem &M)):int = n rem &M`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A) (n:int).
        x IN group_carrier G /\ group_pow G x M = group_id G
        ==> group_zpow G x n = group_pow G x (num_of_int(n rem &M))`
  (LABEL_TAC "z0") THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(SPECL [`n:int`; `&M:int`] INT_DIVISION_SIMP)] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_NPOW; GROUP_ZPOW_ID; GROUP_MUL_LID;
                 GROUP_ZPOW] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    REWRITE_TAC[GROUP_NPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:int. &M divides n <=> M divides num_of_int(n rem &M)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[num_divides] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!d m r n:int. d * m + r = n ==> (m divides r <=> m divides n)`) THEN
    EXISTS_TAC `(n:int) div &M` THEN REWRITE_TAC[INT_DIVISION_SIMP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN USE_THEN "z0" (fun th -> ASM_SIMP_TAC[th]) THEN
    EQ_TAC THENL
     [USE_THEN "nat" (fun th -> DISCH_THEN(ACCEPT_TAC o MATCH_MP th));
      STRIP_TAC THEN
      SUBGOAL_THEN
       `group_pow G (P:A) (num_of_int(a rem &M)) = group_id G /\
        group_pow G (Q:A) (num_of_int(b rem &M)) = group_id G`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[GROUP_POW_EQ_ID]; SIMP_TAC[GROUP_MUL_LID; GROUP_ID]]];
    X_GEN_TAC `R:A` THEN STRIP_TAC THEN
    REMOVE_THEN "bas" (MP_TAC o SPEC `R:A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num#num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MAP_EVERY EXISTS_TAC
     [`&(FST(c:num#num)):int`; `&(SND(c:num#num)):int`] THEN
    REWRITE_TAC[GROUP_NPOW] THEN FIRST_ASSUM ACCEPT_TAC]);;

let mg_good_orbcount_shuffle = prove
 (`!G (w:A) x y z.
     abelian_group G /\ w IN group_carrier G /\ x IN group_carrier G /\
     y IN group_carrier G /\ z IN group_carrier G
     ==> group_mul G (group_mul G w x) (group_mul G y z) =
         group_mul G (group_mul G w y) (group_mul G x z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let TORSION_BASIS_ZPOW_EQ = prove
 (`!(G:A group) M P Q a b a' b'.
     abelian_group G /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c)))
     ==> (group_mul G (group_zpow G P a) (group_zpow G Q b) =
          group_mul G (group_zpow G P a') (group_zpow G Q b') <=>
          (a == a') (mod &M) /\ (b == b') (mod &M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)))) THEN
  DISCH_THEN(fun c4 -> EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_zpow G P (a - a')) (group_zpow G Q (b - b')):A =
      group_id G`
    MP_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `x - y:int = x + --y`; GROUP_ZPOW_ADD] THEN
      TRANS_TAC EQ_TRANS
       `group_mul G
          (group_mul G (group_zpow G P a) (group_zpow G Q b))
          (group_mul G (group_zpow G P (--a')) (group_zpow G Q (--b'))):A`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC mg_good_orbcount_shuffle THEN
        ASM_SIMP_TAC[GROUP_ZPOW];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `group_mul G
          (group_mul G (group_zpow G P a') (group_zpow G P (--a')))
          (group_mul G (group_zpow G Q b') (group_zpow G Q (--b'))):A`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC mg_good_orbcount_shuffle THEN
        ASM_SIMP_TAC[GROUP_ZPOW];
        ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD; INT_ADD_RINV; GROUP_ZPOW_0;
                     GROUP_MUL_LID; GROUP_ID]];
      REWRITE_TAC[c4] THEN CONV_TAC INTEGER_RULE];
    STRIP_TAC THEN BINOP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ]]));;

(* ------------------------------------------------------------------------- *)
(* The element P^c Q^d for a bottom row (c,d) of a matrix of SL2(Z) has      *)
(* order M.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TORSION_BASIS_BOTTOM_ROW_ORDER = prove
 (`!(G:A group) M P Q a b c d.
     abelian_group G /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     ring_mat2 a b c d IN group_carrier modular_group
     ==> group_mul G (group_zpow G P c) (group_zpow G Q d) IN
         group_carrier G /\
         group_element_order G
          (group_mul G (group_zpow G P c) (group_zpow G Q d)) = M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_zpow G P c) (group_zpow G Q d):A IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[GSYM GROUP_NPOW] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GSYM GROUP_ZPOW_MUL] THEN
  ASM_REWRITE_TAC[num_divides] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b c d m n:int.
        a * d - b * c = &1
        ==> (m divides c * n /\ m divides d * n <=> m divides n)`) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two bottom rows give the same class exactly when the matrices lie in the  *)
(* same right coset of gammaH M hp.                                          *)
(* ------------------------------------------------------------------------- *)

let TORSION_CLASSES_COSET_EQ = prove
 (`!(G:A group) M hp P Q a b c d a' b' c' d'.
     abelian_group G /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     1 IN hp /\
     (!u v. u IN hp /\ v IN hp ==> u * v IN hp) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u * &v:int == &1) (mod &M)) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u + &v:int == &0) (mod &M)) /\
     ring_mat2 a b c d IN group_carrier modular_group /\
         ring_mat2 a' b' c' d' IN group_carrier modular_group
     ==> ({group_pow G (group_mul G (group_zpow G P c) (group_zpow G Q d)) u |
           u IN hp} =
          {group_pow G (group_mul G (group_zpow G P c') (group_zpow G Q d'))
                     u |
           u IN hp} <=>
          ring_matrix_mul integer_ring (ring_mat2 a b c d)
              (mat2_adj (ring_mat2 a' b' c' d')) IN
          gammaH M hp)`,
  let lemD = INTEGER_RULE
   `!m c d c' d' u:int.
        (c == c' * u) (mod m) /\ (d == d' * u) (mod m)
        ==> m divides c * d' + d * --c'`
  and lemH = INTEGER_RULE
   `!m a' b' c d c' d' u:int.
        a' * d' - b' * c' = &1 /\
        (c == c' * u) (mod m) /\ (d == d' * u) (mod m)
        ==> (c * --b' + d * a' == u) (mod m)`
  and lemC = INTEGER_RULE
   `!m a' b' c d c' d' h:int.
        a' * d' - b' * c' = &1 /\
        m divides c * d' + d * --c' /\
        (c * --b' + d * a' == h) (mod m)
        ==> (c == c' * h) (mod m) /\ (d == d' * h) (mod m)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`; `a:int`; `b:int`;
                 `c:int`; `d:int`] TORSION_BASIS_BOTTOM_ROW_ORDER) THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`; `a':int`; `b':int`;
                 `c':int`; `d':int`] TORSION_BASIS_BOTTOM_ROW_ORDER) THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!u. group_mul G (group_zpow G P c) (group_zpow G Q d):A =
        group_pow G (group_mul G (group_zpow G P c') (group_zpow G Q d')) u <=>
        (c == c' * &u) (mod &M) /\ (d == d' * &u) (mod &M)`
  (LABEL_TAC "K") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM GROUP_NPOW] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW;
                 GSYM GROUP_ZPOW_MUL] THEN
    MATCH_MP_TAC TORSION_BASIS_ZPOW_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mat2_adj; INTEGER_MATRIX_MUL_MAT2; IN_GAMMAH] THEN
  SUBGOAL_THEN
   `(a * d' + b * --c') * (c * --b' + d * a') -
    (a * --b' + b * a') * (c * d' + d * --c'):int = &1`
   (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY UNDISCH_TAC
     [`a * d - b * c:int = &1`; `a' * d' - b' * c':int = &1`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_zpow G P c) (group_zpow G Q d):A IN
      {group_pow G (group_mul G (group_zpow G P c') (group_zpow G Q d')) u |
       u IN hp}`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `1` THEN ASM_SIMP_TAC[GROUP_POW_1];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "K" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC lemD THEN EXISTS_TAC `&u:int` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `u:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemH THEN MAP_EVERY EXISTS_TAC [`c':int`; `d':int`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`G:A group`; `M:num`; `hp:num->bool`;
      `group_mul G (group_zpow G P c') (group_zpow G Q d'):A`;
      `group_mul G (group_zpow G P c) (group_zpow G Q d):A`]
     GROUP_POW_ORBIT_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `h:num` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemC THEN MAP_EVERY EXISTS_TAC [`a':int`; `b':int`] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Every element of order M is P^c Q^d for the bottom row (c,d) of a matrix  *)
(* of SL2(Z): its coordinates have no common factor with M, and such a pair  *)
(* lifts to a coprime pair (INT_EXISTS_COPRIME_CONG_PAIR).                   *)
(* ------------------------------------------------------------------------- *)

let TORSION_BASIS_BOTTOM_ROW_EXISTS = prove
 (`!(G:A group) M P Q tq.
     abelian_group G /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     tq IN group_carrier G /\ group_element_order G tq = M
     ==> ?a b c d. ring_mat2 a b c d IN group_carrier modular_group /\
                   tq = group_mul G (group_zpow G P c) (group_zpow G Q d)`,
  let bez = INTEGER_RULE
   `!u v:int. ?p q x y. u = gcd(u,v) * p /\ v = gcd(u,v) * q /\
                        gcd(u,v) = u * x + v * y`
  and lemE = INTEGER_RULE
   `!a0 b0 n g1 p1 q1 x1 y1 g2 p2 q2 x2 y2:int.
        (a0 = g2 * p2 /\ g1 = g2 * q2 /\ g2 = a0 * x2 + g1 * y2) /\
        (b0 = g1 * p1 /\ n = g1 * q1 /\ g1 = b0 * x1 + n * y1)
        ==> n divides a0 * (q1 * q2) /\ n divides b0 * (q1 * q2)`
  and lemF = INT_RING
   `!a0 b0 n g1 p1 q1 x1 y1 g2 p2 q2 x2 y2 k:int.
        ~(n = &0)
        ==> a0 = g2 * p2 /\ g1 = g2 * q2 /\ g2 = a0 * x2 + g1 * y2
            ==> b0 = g1 * p1 /\ n = g1 * q1 /\ g1 = b0 * x1 + n * y1
                ==> q1 * q2 = n * k
                    ==> (x2 * k) * a0 + (x1 * y2 * k) * b0 +
                        (y1 * y2 * k) * n = &1`
  and lemS = INTEGER_RULE
   `!a b m:int. (a == b) (mod m) ==> (b == a) (mod m)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c4")
     (MP_TAC o SPEC `tq:A`))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_POW_ELEMENT_ORDER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:int` (X_CHOOSE_THEN `b0:int`
    SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `?x y z:int. x * a0 + y * b0 + z * &M = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`b0:int`; `&M:int`] bez) THEN
    SPEC_TAC(`gcd(b0:int,&M)`,`g1:int`) THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p1:int` (X_CHOOSE_THEN `q1:int`
     (X_CHOOSE_THEN `x1:int` (X_CHOOSE_THEN `y1:int` MP_TAC)))) THEN
    MP_TAC(SPECL [`a0:int`; `g1:int`] bez) THEN
    SPEC_TAC(`gcd(a0:int,g1)`,`g2:int`) THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p2:int` (X_CHOOSE_THEN `q2:int`
     (X_CHOOSE_THEN `x2:int` (X_CHOOSE_THEN `y2:int` MP_TAC)))) THEN
    DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
      SUBGOAL_THEN `(&M:int) divides q1 * q2` MP_TAC THENL
       [MP_TAC(ISPECL
         [`G:A group`;
          `group_mul G (group_zpow G P a0) (group_zpow G Q b0):A`;
          `q1 * q2:int`] GROUP_ZPOW_EQ_ID) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW;
                     GSYM GROUP_ZPOW_MUL] THEN
        USE_THEN "c4" (fun th -> REWRITE_TAC[th]) THEN
        MP_TAC(CONJ th2 th1) THEN MATCH_ACCEPT_TAC lemE;
        REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
        MAP_EVERY EXISTS_TAC
         [`x2 * k:int`; `x1 * y2 * k:int`; `y1 * y2 * k:int`] THEN
        POP_ASSUM MP_TAC THEN MP_TAC th1 THEN MP_TAC th2 THEN
        UNDISCH_TAC `~(M = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        MATCH_ACCEPT_TAC lemF]));
    ALL_TAC] THEN
  MP_TAC(SPECL [`&M:int`; `a0:int`; `b0:int`]
    INT_EXISTS_COPRIME_CONG_PAIR) THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `z:int`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_coprime]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x':int` (X_CHOOSE_THEN `y':int` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`y':int`; `--x':int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN CONJ_TAC THENL
   [UNDISCH_TAC `c * x' + d * y':int = &1` THEN CONV_TAC INT_RING;
    BINOP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ] THEN
    MATCH_MP_TAC lemS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence: the right cosets of gammaH M hp against the classes   *)
(* of the elements of order M, compatible with every endomorphism whose      *)
(* matrix in the basis lies in SL2(Z).                                       *)
(* ------------------------------------------------------------------------- *)

let TORSION_CLASSES_GAMMAH_COSETS = prove
 (`!(G:A group) M hp P Q.
     abelian_group G /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     1 IN hp /\
     (!u v. u IN hp /\ v IN hp ==> u * v IN hp) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u * &v:int == &1) (mod &M)) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u + &v:int == &0) (mod &M))
     ==> ?f. (!x. x IN group_cosets modular_group (gammaH M hp)
                  ==> ?tq. tq IN group_carrier G /\
                           group_element_order G tq = M /\
                           f x = {group_pow G tq u | u IN hp}) /\
             (!tq. tq IN group_carrier G /\ group_element_order G tq = M
                   ==> ?x. x IN group_cosets modular_group (gammaH M hp) /\
                           f x = {group_pow G tq u | u IN hp}) /\
             (!x y. x IN group_cosets modular_group (gammaH M hp) /\
                    y IN group_cosets modular_group (gammaH M hp) /\ f x = f y
                    ==> x = y) /\
             (!nu a b c d x.
                  group_endomorphism G nu /\
                      ring_mat2 a b c d IN group_carrier modular_group /\
                  nu P = group_mul G (group_zpow G P a) (group_zpow G Q b) /\
                  nu Q = group_mul G (group_zpow G P c) (group_zpow G Q d) /\
                  x IN group_cosets modular_group (gammaH M hp)
                  ==> f (right_coset modular_group x (ring_mat2 a b c d)) =
                      IMAGE nu (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `gammaH M hp subgroup_of modular_group` ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMAH_SUBGROUP THEN REWRITE_TAC[zmod_unit_subgroup] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `u * v:num` THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `gammaH M hp SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [REWRITE_TAC[GAMMAH_SUBSET_SL2Z]; ALL_TAC] THEN
  ABBREV_TAC
   `f = \x:mat2->bool.
          {group_pow G
            (group_mul G
              (group_zpow G (P:A)
                ((sl2z_coset_rep (gammaH M hp) x)$2$1))
              (group_zpow G Q
                ((sl2z_coset_rep (gammaH M hp) x)$2$2))) u |
           u | u IN hp}` THEN
  SUBGOAL_THEN
   `!a b c d.
        ring_mat2 a b c d IN group_carrier modular_group
        ==> (f:(mat2->bool)->A->bool)
              (right_coset modular_group (gammaH M hp) (ring_mat2 a b c d)) =
            {group_pow G (group_mul G (group_zpow G P c) (group_zpow G Q d))
                       u |
             u IN hp}`
  (LABEL_TAC "KF") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "f" THEN
    MP_TAC(ISPECL
     [`gammaH M hp`;
      `right_coset modular_group (gammaH M hp) (ring_mat2 a b c d)`]
     SL2Z_COSET_REP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_GROUP_COSETS] THEN
      EXISTS_TAC `(ring_mat2 a b c d:mat2)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC
     (`sl2z_coset_rep (gammaH M hp)
         (right_coset modular_group (gammaH M hp) (ring_mat2 a b c d))`,
      `rp:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:A group`; `M:num`; `hp:num->bool`; `P:A`; `Q:A`;
      `a':int`; `b':int`; `c':int`; `d':int`;
      `a:int`; `b:int`; `c:int`; `d:int`] TORSION_CLASSES_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
           [`gammaH M hp`; `(ring_mat2 a' b' c' d':mat2)`;
            `(ring_mat2 a b c d:mat2)`]
      SL2Z_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    TRY(DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  EXISTS_TAC `f:(mat2->bool)->A->bool` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:mat2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:mat2`
     (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    EXISTS_TAC `group_mul G (group_zpow G P c) (group_zpow G Q d):A` THEN
    USE_THEN "KF" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC TORSION_BASIS_BOTTOM_ROW_ORDER THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `tq:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`; `tq:A`]
      TORSION_BASIS_BOTTOM_ROW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
     (X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
    EXISTS_TAC `right_coset modular_group (gammaH M hp) (ring_mat2 a b c d)`
    THEN
    USE_THEN "KF" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[IN_GROUP_COSETS] THEN
    EXISTS_TAC `(ring_mat2 a b c d:mat2)` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:mat2->bool`; `y:mat2->bool`] THEN
    REWRITE_TAC[IN_GROUP_COSETS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `gm':mat2` STRIP_ASSUME_TAC)
        MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
    [`(gm:mat2) IN group_carrier modular_group`; `(gm':mat2) IN
     group_carrier modular_group`] THEN
    SPEC_TAC(`gm':mat2`,`gm':mat2`) THEN SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`;
      `a':int`; `b':int`; `c':int`; `d':int`] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "KF" (fun th -> ASM_SIMP_TAC[th; SL2Z_COSET_EQ]) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TORSION_CLASSES_COSET_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`nu:A->A`; `a:int`; `b:int`; `c:int`; `d:int`; `x:mat2->bool`] THEN
  REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `gm:mat2` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))))) THEN
  SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN REWRITE_TAC[FORALL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring (ring_mat2 a1 b1 c1 d1)
      (ring_mat2 a b c d) IN group_carrier modular_group`
  MP_TAC THENL
   [MATCH_MP_TAC MAT2_MUL_IN_SL2Z THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SL2Z_COSET_RIGHT_COSET] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2] THEN
  DISCH_TAC THEN USE_THEN "KF" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN `group_homomorphism (G,G) (nu:A->A)`
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th) THEN
              ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
              STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [group_homomorphism] th))
  THENL [ASM_REWRITE_TAC[GSYM group_endomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_zpow G P (c1 * a + d1 * c))
                (group_zpow G Q (c1 * b + d1 * d)):A =
    nu (group_mul G (group_zpow G P c1) (group_zpow G Q d1))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_ZPOW] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW;
                 GSYM GROUP_ZPOW_MUL] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G
       (group_mul G (group_zpow G P (a * c1)) (group_zpow G P (c * d1)))
       (group_mul G (group_zpow G Q (b * c1)) (group_zpow G Q (d * d1))):A`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC mg_good_orbcount_shuffle THEN ASM_SIMP_TAC[GROUP_ZPOW];
      ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN BINOP_TAC THEN AP_TERM_TAC THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. (nu:A->A)
         (group_pow G (group_mul G (group_zpow G P c1) (group_zpow G Q d1))
                    u) =
        group_pow G
         (nu (group_mul G (group_zpow G P c1) (group_zpow G Q d1))) u`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  POP_ASSUM(fun th -> MESON_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The group gammaH M hp for hp = the residues +-h, h in H: the matrices x   *)
(* with x or -x in gammaH M H. Then the number of the classes: the index.    *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_PLUS_MINUS = prove
 (`!M (H:num->bool).
     ~(M = 0)
     ==> gammaH M {u | ?t. t IN H /\
                          ((&u:int == &t) (mod &M) \/
                           (&u:int == -- &t) (mod &M))} =
         {x | x IN gammaH M H \/ mat2_neg x IN gammaH M H}`,
  let lemT = INTEGER_RULE
   `!x y z m:int. (x == y) (mod m) /\ (y == z) (mod m) ==> (x == z) (mod m)`
  and lemN = INTEGER_RULE
   `!d h t m:int.
        (d == h) (mod m) /\ (h == --t) (mod m) ==> (--d == t) (mod m)`
  and lemM = INTEGER_RULE
   `!d h m:int. (--d == h) (mod m) ==> (d == --h) (mod m)` in
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_MAT2; IN_ELIM_THM; mat2_neg; IN_GAMMAH] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[INT_ARITH `--a * --d - --b * --c:int = a * d - b * c`;
              INT_DIVIDES_RNEG] THEN
  ASM_CASES_TAC `a * d - b * c:int = &1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(&M:int) divides c` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:num` (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))
     ASSUME_TAC)) THENL
     [DISJ1_TAC THEN EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemT THEN EXISTS_TAC `&h:int` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemN THEN EXISTS_TAC `&h:int` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))
    THENL
     [EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:num` THEN
      ASM_REWRITE_TAC[INT_CONG_REFL];
      EXISTS_TAC `num_of_int((-- &h) rem &M)` THEN
      SUBGOAL_THEN `&(num_of_int((-- &h) rem &M)):int = (-- &h) rem &M`
      SUBST1_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ];
        ALL_TAC] THEN
      REWRITE_TAC[INT_CONG_LREM; INT_CONG_RREM] THEN CONJ_TAC THENL
       [EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[INT_CONG_REFL];
        MATCH_MP_TAC lemM THEN ASM_REWRITE_TAC[]]]]);;

let TORSION_CLASSES_CARD_INDEX = prove
 (`!(G:A group) M (H:num->bool) P Q.
     abelian_group G /\ zmod_unit_subgroup M H /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c)))
     ==> FINITE {s | ?tq. tq IN group_carrier G /\
                          group_element_order G tq = M /\
                          s = {group_pow G tq u |
                               u | ?t. t IN H /\
                                       ((&u:int == &t) (mod &M) \/
                                        (&u:int == -- &t) (mod &M))}} /\
         CARD {s | ?tq. tq IN group_carrier G /\
                        group_element_order G tq = M /\
                        s = {group_pow G tq u |
                             u | ?t. t IN H /\
                                     ((&u:int == &t) (mod &M) \/
                                      (&u:int == -- &t) (mod &M))}} =
         CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!tq:A. {group_pow G tq u |
            u | ?t. t IN H /\
                    ((&u:int == &t) (mod &M) \/
                     (&u:int == -- &t) (mod &M))} =
           {group_pow G tq u |
            u IN {u | ?t. t IN H /\
                          ((&u:int == &t) (mod &M) \/
                           (&u:int == -- &t) (mod &M))}}`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `hp = {u | ?t. t IN H /\
                  ((&u:int == &t) (mod &M) \/
                   (&u:int == -- &t) (mod &M))}` THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`; `hp:num->bool`]
    ZMOD_UNIT_SUBGROUP_PM_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "hp" THEN REWRITE_TAC[IN_ELIM_THM];
    STRIP_TAC] THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group (gammaH M hp))` ASSUME_TAC
  THENL
   [MP_TAC(SPECL [`M:num`; `hp:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[zmod_unit_subgroup] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN STRIP_TAC THEN
      EXISTS_TAC `u * v:num` THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; INT_CONG_REFL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `hp:num->bool`; `P:A`; `Q:A`]
    TORSION_CLASSES_GAMMAH_COSETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(mat2->bool)->A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4"))))) THEN
  SUBGOAL_THEN
   `{s | ?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
              s = {group_pow G (tq:A) u | u IN hp}} =
    IMAGE (f:(mat2->bool)->A->bool) (group_cosets modular_group (gammaH M hp))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `s:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `tq:A` STRIP_ASSUME_TAC) THEN
      MGRO_USE_TAC "c2" [`tq:A`] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:mat2->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The classes fixed by an endomorphism with matrix (a b; c d) in the basis  *)
(* are as many as the cosets fixed by the right multiplication by it.        *)
(* ------------------------------------------------------------------------- *)

let TORSION_CLASSES_FIXED_COSETS = prove
 (`!(G:A group) M (H:num->bool) P Q nu a b c d.
     abelian_group G /\ zmod_unit_subgroup M H /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     group_endomorphism G nu /\
         ring_mat2 a b c d IN group_carrier modular_group /\
     nu P = group_mul G (group_zpow G P a) (group_zpow G Q b) /\
     nu Q = group_mul G (group_zpow G P c) (group_zpow G Q d)
     ==> FINITE
          (group_cosets modular_group
            (gammaH M {u | ?t. t IN H /\
                             ((&u:int == &t) (mod &M) \/
                              (&u:int == -- &t) (mod &M))})) /\
         CARD {s | s IN
                   {s | ?tq. tq IN group_carrier G /\
                             group_element_order G tq = M /\
                             s = {group_pow G tq u |
                                  u | ?t. t IN H /\
                                          ((&u:int == &t) (mod &M) \/
                                           (&u:int == -- &t) (mod &M))}} /\
                   IMAGE nu s = s} =
         CARD {x | x IN group_cosets modular_group
                         (gammaH M {u | ?t. t IN H /\
                                          ((&u:int == &t) (mod &M) \/
                                           (&u:int == -- &t) (mod &M))}) /\
                   right_coset modular_group x (ring_mat2 a b c d) = x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!tq:A. {group_pow G tq u |
            u | ?t. t IN H /\
                    ((&u:int == &t) (mod &M) \/
                     (&u:int == -- &t) (mod &M))} =
           {group_pow G tq u |
            u IN {u | ?t. t IN H /\
                          ((&u:int == &t) (mod &M) \/
                           (&u:int == -- &t) (mod &M))}}`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `hp = {u | ?t. t IN H /\
                  ((&u:int == &t) (mod &M) \/
                   (&u:int == -- &t) (mod &M))}` THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`; `hp:num->bool`]
    ZMOD_UNIT_SUBGROUP_PM_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "hp" THEN REWRITE_TAC[IN_ELIM_THM];
    STRIP_TAC] THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group (gammaH M hp))` ASSUME_TAC
  THENL
   [MP_TAC(SPECL [`M:num`; `hp:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[zmod_unit_subgroup] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN STRIP_TAC THEN
      EXISTS_TAC `u * v:num` THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; INT_CONG_REFL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `hp:num->bool`; `P:A`; `Q:A`]
    TORSION_CLASSES_GAMMAH_COSETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(mat2->bool)->A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4"))))) THEN
  SUBGOAL_THEN
   `{s | ?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
              s = {group_pow G (tq:A) u | u IN hp}} =
    IMAGE (f:(mat2->bool)->A->bool) (group_cosets modular_group (gammaH M hp))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `s:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `tq:A` STRIP_ASSUME_TAC) THEN
      MGRO_USE_TAC "c2" [`tq:A`] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:mat2->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{s | s IN IMAGE (f:(mat2->bool)->A->bool)
                    (group_cosets modular_group (gammaH M hp)) /\
         IMAGE (nu:A->A) s = s} =
    IMAGE f {x | x IN group_cosets modular_group (gammaH M hp) /\
                 right_coset modular_group x (ring_mat2 a b c d) = x}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `s:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      MGRO_USE_TAC "c4"
       [`nu:A->A`; `a:int`; `b:int`; `c:int`; `d:int`; `x:mat2->bool`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
      EXISTS_TAC `x:mat2->bool` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
      ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z];
      DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `x:mat2->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MGRO_USE_TAC "c4"
       [`nu:A->A`; `a:int`; `b:int`; `c:int`; `d:int`; `x:mat2->bool`] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The double coset numbers of gammaH M H from the classes fixed by an       *)
(* endomorphism: with nu P = Q, nu Q = P^-1 (matrix -S) for the powers of    *)
(* S, with nu P = Q, nu Q = P^-1 Q^-1 (matrix -S T) for the powers of S T.   *)
(* The sign does not matter: -1 lies in gammaH M hp.                         *)
(* ------------------------------------------------------------------------- *)

let mg_good_orbcount_fixed_tac cnt elldef gen genin abcd ap_tac =
  let mtm = list_mk_comb(`(ring_mat2:int->int->int->int->mat2)`,abcd) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `H:num->bool`; `P:A`; `Q:A`]
    TORSION_CLASSES_CARD_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL ([`G:A group`; `M:num`; `H:num->bool`; `P:A`; `Q:A`;
                  `nu:A->A`] @ abcd) TORSION_CLASSES_FIXED_COSETS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_MODULAR_GROUP_MAT2; GROUP_ZPOW_0; GROUP_ZPOW_1;
                 GROUP_ZPOW_MINUS1;
                 GROUP_MUL_LID; GROUP_MUL_RID; GROUP_INV] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_PLUS_MINUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC `gammaH M (H:num->bool)` mg_good_orbcount_pm) THEN
  ASM_SIMP_TAC[GAMMAH_SUBGROUP] THEN STRIP_TAC THEN
  MP_TAC(SPEC `gammaH M (H:num->bool)` cnt) THEN
  ASM_SIMP_TAC[GAMMAH_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[elldef] THEN ap_tac THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:mat2->bool` THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
  (mk_eq(mtm,mk_comb(mk_comb(`(ring_matrix_mul
                               integer_ring:mat2->mat2->mat2)`,gen),
                                 `mat2_neg (ring_matrix_1 integer_ring)`)))
  SUBST1_TAC THENL
   [REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_1_MAT2; mat2_neg;
                INTEGER_MATRIX_MUL_MAT2;
                MAT2_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(SPECL [`x:mat2->bool`; gen;
                          `mat2_neg (ring_matrix_1 integer_ring)`]
                         SL2Z_COSET_RMUL_MUL)] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SL2Z_COSET_RMUL_NEG THEN
  EXISTS_TAC
   `gammaH M {u | ?t. t IN (H:num->bool) /\
                      ((&u:int == &t) (mod &M) \/
                       (&u:int == -- &t) (mod &M))}` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
  ASM_REWRITE_TAC[genin];;

let TORSION_CLASSES_FIXED_S_COUNT = prove
 (`!(G:A group) M (H:num->bool) P Q nu.
     abelian_group G /\ zmod_unit_subgroup M H /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     group_endomorphism G nu /\ nu P = Q /\ nu Q = group_inv G P
     ==> 2 * CARD {group_setmul modular_group
                     (right_coset modular_group (gammaH M H) x)
                     {group_zpow modular_group sl2_s n | n IN (:int)} |
                   x IN group_carrier modular_group} =
         CARD {s | ?tq. tq IN group_carrier G /\
                        group_element_order G tq = M /\
                        s = {group_pow G tq u |
                             u | ?t. t IN H /\
                                     ((&u:int == &t) (mod &M) \/
                                      (&u:int == -- &t) (mod &M))}} +
         CARD {s | s IN
                   {s | ?tq. tq IN group_carrier G /\
                             group_element_order G tq = M /\
                             s = {group_pow G tq u |
                                  u | ?t. t IN H /\
                                          ((&u:int == &t) (mod &M) \/
                                           (&u:int == -- &t) (mod &M))}} /\
                   IMAGE nu s = s}`,
  mg_good_orbcount_fixed_tac SL2Z_DOUBLE_COSETS_S_COUNT
   sl2z_elliptic2_cosets `sl2_s` MAT2_S_IN_SL2Z
   [`&0:int`; `&1:int`; `-- &1:int`; `&0:int`]
   (AP_TERM_TAC THEN AP_TERM_TAC));;

let TORSION_CLASSES_FIXED_ST_COUNT = prove
 (`!(G:A group) M (H:num->bool) P Q nu.
     abelian_group G /\ zmod_unit_subgroup M H /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     group_endomorphism G nu /\ nu P = Q /\
     nu Q = group_mul G (group_inv G P) (group_inv G Q)
     ==> 3 * CARD {group_setmul modular_group
                     (right_coset modular_group (gammaH M H) x)
                     {group_zpow modular_group
                      (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN
                          (:int)} |
                   x IN group_carrier modular_group} =
         CARD {s | ?tq. tq IN group_carrier G /\
                        group_element_order G tq = M /\
                        s = {group_pow G tq u |
                             u | ?t. t IN H /\
                                     ((&u:int == &t) (mod &M) \/
                                      (&u:int == -- &t) (mod &M))}} +
         2 * CARD {s | s IN
                       {s | ?tq. tq IN group_carrier G /\
                                 group_element_order G tq = M /\
                                 s = {group_pow G tq u |
                                      u | ?t. t IN H /\
                                              ((&u:int == &t) (mod &M) \/
                                               (&u:int == -- &t) (mod &M))}} /\
                       IMAGE nu s = s}`,
  mg_good_orbcount_fixed_tac SL2Z_DOUBLE_COSETS_ST_COUNT
   sl2z_elliptic3_cosets `ring_matrix_mul integer_ring sl2_s sl2_t`
   MAT2_ST_IN_SL2Z
   [`&0:int`; `&1:int`; `-- &1:int`; `-- &1:int`]
   (AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC));;

(* ------------------------------------------------------------------------- *)
(* Classes under homomorphisms: the image of a class is the class of the     *)
(* image; a homomorphism that maps a class into a class maps it onto it; a   *)
(* monomorphism maps classes to classes; a class is closed under inverses.   *)
(* ------------------------------------------------------------------------- *)

let TORSION_CLASS_IMAGE = prove
 (`!(G:A group) hp f tq.
     group_homomorphism (G,G) f /\ tq IN group_carrier G
     ==> IMAGE f {group_pow G tq u | u IN hp} =
         {group_pow G (f tq) u | u IN hp}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let TORSION_CLASS_IMAGE_EQ = prove
 (`!(G:A group) M hp f s s'.
     1 IN hp /\
     (!u v. u IN hp /\ v IN hp ==> u * v IN hp) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u * &v:int == &1) (mod &M)) /\
     group_homomorphism (G,G) f /\
     (?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
           s = {group_pow G tq u | u IN hp}) /\
     (?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
           s' = {group_pow G tq u | u IN hp}) /\
     (!x. x IN s ==> f x IN s')
     ==> IMAGE f s = s'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `p1:A` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `p2:A` STRIP_ASSUME_TAC)
          MP_TAC)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p1:A`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `1` THEN
    ASM_SIMP_TAC[GROUP_POW_1];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[TORSION_CLASS_IMAGE] THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `hp:num->bool`; `p2:A`;
                 `(f:A->A) p1`] GROUP_POW_ORBIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let TORSION_CLASS_IMAGE_IN = prove
 (`!(G:A group) M hp f s.
     group_monomorphism (G,G) f /\
     (?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
           s = {group_pow G tq u | u IN hp})
     ==> ?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
              IMAGE f s = {group_pow G tq u | u IN hp}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p1:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(f:A->A) p1` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_monomorphism]) THEN
  MP_TAC(ISPECL [`f:A->A`; `G:A group`; `G:A group`; `p1:A`]
    GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TORSION_CLASS_IMAGE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]);;

let TORSION_CLASS_INV = prove
 (`!(G:A group) M hp s.
     (!u. u IN hp ==> ?v. v IN hp /\ (&u + &v:int == &0) (mod &M)) /\
     (?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
           s = {group_pow G tq u | u IN hp})
     ==> IMAGE (group_inv G) s = s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p1:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!x:A. x IN {group_pow G p1 u | u IN hp}
          ==> x IN group_carrier G /\
              group_inv G x IN {group_pow G p1 u | u IN hp}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW];
      MATCH_MP_TAC GROUP_POW_ORBIT_INV THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_TAC THEN EXISTS_TAC `group_inv G (y:A)` THEN
    ASM_SIMP_TAC[GROUP_INV_INV]]);;

the_interface := mg_good_orbcount_saved_interface;;
type_invention_error := mg_good_orbcount_saved_tie;;
