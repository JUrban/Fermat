(* ========================================================================= *)
(* Parabolic homomorphisms of a subgroup of SL2(Z) of finite index, bounded  *)
(* by the genus of its coset space. G is a subgroup of SL2(Z) with -I in G   *)
(* and finitely many right cosets; SL2(Z) acts on the coset space X =        *)
(* group_cosets modular_group G on the right, and S, R = S T and T act as    *)
(* permutations of X with S^2 = R^3 = 1 there. sl2z_genus G = 1 + mu/12 -    *)
(* nu2/4 - nu3/3 - c/2, where mu = |X|, nu2 and nu3 count the cosets fixed   *)
(* by S and by R (sl2z_elliptic2_cosets, sl2z_elliptic3_cosets) and c        *)
(* counts the T-orbits (sl2z_cusp_classes, the orbits sl2z_torbit).          *)
(*                                                                           *)
(*   SL2Z_PARABOLIC_HOMS_BOUND: if the homomorphisms phi_j : G -> C, j in J, *)
(*   vanish on the parabolic elements of G (trace 2 or -2,                   *)
(*   sl2z_parabolic_hom) and are linearly independent on G, then             *)
(*   |J| <= 2 sl2z_genus G.                                                  *)
(*                                                                           *)
(* This is the group-theoretic half of GAMMA0_PARABOLIC_HOMS_BOUND           *)
(* (mf_gamma0genus.ml); no presentation of SL2(Z) is used, only that S and R *)
(* generate it (SL2Z_ST_WORD_EXISTS) and that S^2 = R^3 = -I.                *)
(*                                                                           *)
(* Coordinates. For a homomorphism phi and coset representatives r(x)        *)
(* (sl2z_coset_rep), sl2z_cocycle G phi x A = phi(r(x) A r(x.A)^-1). Along a *)
(* word in S and R the coordinates add up to phi of the product              *)
(* (SL2Z_PATHSUM_COCYCLE, sl2z_pathsum), so phi is determined by its         *)
(* coordinates, and phi = 0 when they form a coboundary m(x) - m(x.A)        *)
(* (SL2Z_COCYCLE_COBOUNDARY_ZERO). They satisfy the relations of S^2 and R^3 *)
(* (sl2z_coset_relations: SL2Z_COCYCLE_S_RELATION,                           *)
(* SL2Z_COCYCLE_ST_RELATION), and if phi vanishes on parabolic elements      *)
(* their sum over each T-orbit vanishes (sl2z_cusp_sum,                      *)
(* SL2Z_CUSP_SUM_PARABOLIC; the coordinate of T is that of S plus that of R  *)
(* at x.S).                                                                  *)
(*                                                                           *)
(* Counting. A solution of the relations is determined by its values at one  *)
(* point of each 2-cycle of S and two points of each 3-cycle of R            *)
(* (INVOLUTION_CYCLE_REPS, ORDER3_CYCLE_REPS, SL2Z_RELATIONS_COORDS), so at  *)
(* most (mu - nu2)/2 + 2 (mu - nu3)/3 solutions are independent there        *)
(* (FAMILY3_CARD_LE, from LIN_DEP). The coordinates of independent parabolic *)
(* homomorphisms, the mu - 1 coboundaries of the indicator functions of the  *)
(* cosets other than G, and c - 1 solutions separating the cusps             *)
(* (SL2Z_CUSP_SEPARATING, by connectedness of X under S and T) are           *)
(* independent together; the bound follows.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 78 of the 79 theorems of this file are kept.  *)

needs "FLT/mf_newform_transport.ml";;
let mf_parhoms_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Families of complex functions that are independent on a finite set.       *)
(* ------------------------------------------------------------------------- *)

let LIN_DEP_FINITE_SET = prove
 (`!(K:A->bool) (J:B->bool) (v:B->A->complex).
        FINITE K /\ FINITE J /\ CARD K < CARD J
        ==> ?c. (?j. j IN J /\ ~(c j = Cx(&0))) /\
                !k. k IN K ==> vsum J (\j. c j * v j k) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A->bool`; `CARD(K:A->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`CARD(K:A->bool)`; `J:B->bool`;
                 `\j n. (v:B->A->complex) j ((e:num->A) n)`] LIN_DEP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:B->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?m. m < CARD(K:A->bool) /\ (e:num->A) m = k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[]);;

let FAMILY3_CARD_LE = prove
 (`!(K:A->bool) (J1:B->bool) (J2:C->bool) (J3:D->bool)
    (v1:B->A->complex) (v2:C->A->complex) (v3:D->A->complex).
        FINITE K /\ FINITE J1 /\ FINITE J2 /\ FINITE J3 /\
        (!a b c. (!k. k IN K
                      ==> vsum J1 (\j. a j * v1 j k) +
                          vsum J2 (\j. b j * v2 j k) +
                          vsum J3 (\j. c j * v3 j k) = Cx(&0))
                 ==> (!j. j IN J1 ==> a j = Cx(&0)) /\
                     (!j. j IN J2 ==> b j = Cx(&0)) /\
                     (!j. j IN J3 ==> c j = Cx(&0)))
        ==> CARD J1 + CARD J2 + CARD J3 <= CARD K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN
  DISCH_TAC THEN
  MP_TAC(prove_recursive_functions_exist sum_RECURSION
   `(!j. (w:C+D->A->complex) (INL j) = v2 j) /\
    (!j. w (INR j) = (v3:D->A->complex) j)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C+D->A->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(prove_recursive_functions_exist sum_RECURSION
   `(!j. (v:B+C+D->A->complex) (INL j) = v1 j) /\
    (!j. v (INR j) = (w:C+D->A->complex) j)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B+C+D->A->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `U = IMAGE INL (J1:B->bool) UNION
        IMAGE INR (IMAGE INL (J2:C->bool) UNION IMAGE INR (J3:D->bool))` THEN
  SUBGOAL_THEN
   `FINITE(U:B+C+D->bool) /\ CARD U = CARD(J1:B->bool) + CARD(J2:C->bool) +
                                      CARD(J3:D->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; CARD_UNION; CARD_IMAGE_INJ;
                 injectivity "sum"; distinctness "sum"; SET_RULE
                  `(!x y. (f:X->Z) x = (g:Y->Z) y ==> F)
                   ==> IMAGE f (s:X->bool) INTER IMAGE g (t:Y->bool) = {}`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A->bool`; `U:B+C+D->bool`; `v:B+C+D->A->complex`]
    LIN_DEP_FINITE_SET) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `c:B+C+D->complex` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\j:B. (c:B+C+D->complex) (INL j)`;
    `\j:C. (c:B+C+D->complex) (INR (INL j))`;
    `\j:D. (c:B+C+D->complex) (INR (INR j))`]) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:A`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "U" THEN
    ASM_SIMP_TAC[VSUM_UNION; FINITE_UNION; FINITE_IMAGE; distinctness "sum";
                 VSUM_IMAGE; injectivity "sum"; SET_RULE
                  `(!x y. (f:X->Z) x = (g:Y->Z) y ==> F)
                   ==> DISJOINT (IMAGE f (s:X->bool))
                                (IMAGE g (t:Y->bool))`] THEN
    ASM_REWRITE_TAC[o_DEF];
    UNDISCH_TAC `(j:B+C+D) IN U` THEN EXPAND_TAC "U" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN STRIP_TAC THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The right cosets of a subgroup of SL2(Z), and the right action on them.   *)
(* ------------------------------------------------------------------------- *)

let sl2z_coset_rep = new_definition
 `sl2z_coset_rep (G:mat2->bool) (x:mat2->bool) =
    @g. g IN group_carrier modular_group /\
        x = right_coset modular_group G g`;;

let SL2Z_DET = prove
 (`!A. A IN group_carrier modular_group
  ==> ring_matrix_det integer_ring A = &1`,
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]);;

let SUBGROUP_SL2Z = prove
 (`!G. G subgroup_of modular_group
       ==> G SUBSET group_carrier modular_group /\
           ring_matrix_1 integer_ring IN G /\
           (!A. A IN G ==> mat2_adj A IN G) /\
           (!A B. A IN G /\ B IN G ==> ring_matrix_mul integer_ring A B IN G)`,
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP]);;

let MAT2_ST_IN_SL2Z = prove
 (`ring_matrix_mul integer_ring sl2_s sl2_t IN group_carrier modular_group`,
  SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z; MAT2_T_IN_SL2Z]);;

let MAT2_ST_CUBED = prove
 (`ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
  (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
   (ring_matrix_mul integer_ring sl2_s sl2_t)) =
       mat2_neg (ring_matrix_1 integer_ring)`,
  REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; mat2_neg;
              INTEGER_MATRIX_1_MAT2;
              MAT2_EQ] THEN
  INT_ARITH_TAC);;

let MAT2_NEG_ID_CENTRAL = prove
 (`!A. ring_matrix_mul integer_ring (mat2_neg (ring_matrix_1 integer_ring)) A =
  ring_matrix_mul integer_ring A (mat2_neg (ring_matrix_1 integer_ring))`,
  REWRITE_TAC[FORALL_MAT2; mat2_neg; INTEGER_MATRIX_1_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
  INT_ARITH_TAC);;

let MAT2_NEG_ID_IN_SL2Z = prove
 (`mat2_neg (ring_matrix_1 integer_ring) IN group_carrier modular_group`,
  SIMP_TAC[MAT2_NEG_IN_SL2Z; MAT2_ID_IN_SL2Z]);;

let SL2Z_COSET_RIGHT_COSET = prove
 (`!G g A. G SUBSET group_carrier modular_group /\
  g IN group_carrier modular_group /\ A IN group_carrier modular_group
           ==> right_coset modular_group (right_coset modular_group G g) A =
               right_coset modular_group G (ring_matrix_mul integer_ring g A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:mat2`; `A:mat2`; `G:mat2->bool`]
    (INST [`modular_group`,`G:mat2 group`]
      (INST_TYPE [`:mat2`,`:A`] RIGHT_COSET_RIGHT_COSET))) THEN
  ASM_REWRITE_TAC[SL2Z_GROUP]);;

let SL2Z_COSET_REP = prove
 (`!G x. x IN group_cosets modular_group G
         ==> sl2z_coset_rep G x IN group_carrier modular_group /\
             x = right_coset modular_group G (sl2z_coset_rep G x)`,
  REWRITE_TAC[IN_GROUP_COSETS; sl2z_coset_rep] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[]);;

let SL2Z_COSETS_RMUL = prove
 (`!G x A. G SUBSET group_carrier modular_group /\
  x IN group_cosets modular_group G /\ A IN group_carrier modular_group
           ==> right_coset modular_group x A IN group_cosets modular_group G`,
  REWRITE_TAC[IN_GROUP_COSETS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `ring_matrix_mul integer_ring (g:mat2) (A:mat2)` THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
  ASM_SIMP_TAC[SL2Z_COSET_RIGHT_COSET]);;

let RIGHT_COSET_SL2Z = prove
 (`!x A. right_coset modular_group x A =
  IMAGE (\y. ring_matrix_mul integer_ring y A) x`,
  REWRITE_TAC[right_coset; group_setmul; SL2Z_GROUP; EXTENSION; IN_ELIM_THM;
              IN_IMAGE; IN_SING] THEN
  MESON_TAC[]);;

let SL2Z_COSET_RMUL_MUL = prove
 (`!x A B. right_coset modular_group (right_coset modular_group x A) B =
           right_coset modular_group x (ring_matrix_mul integer_ring A B)`,
  REWRITE_TAC[RIGHT_COSET_SL2Z; GSYM IMAGE_o; o_DEF;
              INTEGER_MATRIX_MUL_ASSOC]);;

let SL2Z_COSET_RMUL_ID = prove
 (`!x. right_coset modular_group x (ring_matrix_1 integer_ring) = x`,
  REWRITE_TAC[RIGHT_COSET_SL2Z; INTEGER_MATRIX_MUL_RID; IMAGE_ID]);;

let SL2Z_COSET_EQ = prove
 (`!G g h. G subgroup_of modular_group /\ g IN group_carrier modular_group /\
  h IN group_carrier modular_group
           ==>
           (right_coset modular_group G g = right_coset modular_group G h <=>
                ring_matrix_mul integer_ring g (mat2_adj h) IN G)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o lhand o snd) THEN
  ASM_SIMP_TAC[SL2Z_GROUP; group_div]);;

let SL2Z_COSET_RMUL_NEG = prove
 (`!G x. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
         x IN group_cosets modular_group G
         ==> right_coset modular_group x
             (mat2_neg (ring_matrix_1 integer_ring)) =
             x`,
  REWRITE_TAC[IN_GROUP_COSETS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP SUBGROUP_SL2Z) THEN
  ASM_SIMP_TAC[SL2Z_COSET_RIGHT_COSET; MAT2_NEG_ID_IN_SL2Z] THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ; MAT2_MUL_IN_SL2Z; MAT2_NEG_ID_IN_SL2Z] THEN
  ONCE_REWRITE_TAC[GSYM MAT2_NEG_ID_CENTRAL] THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; SL2Z_DET; INTEGER_MATRIX_MUL_RID]);;

let SL2Z_COCYCLE_IN = prove
 (`!G x A. G subgroup_of modular_group /\ x IN group_cosets modular_group G /\
  A IN group_carrier modular_group
           ==> ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring (sl2z_coset_rep G x) A)
                 (mat2_adj (sl2z_coset_rep G (right_coset modular_group x A)))
               IN G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP SUBGROUP_SL2Z) THEN
  SUBGOAL_THEN `right_coset modular_group x A IN
      group_cosets modular_group G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SL2Z_COSETS_RMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_REP) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `right_coset modular_group x A`]
    SL2Z_COSET_REP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = sl2z_coset_rep G x` THEN
  ABBREV_TAC `r' = sl2z_coset_rep G (right_coset modular_group x A)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`G:mat2->bool`; `ring_matrix_mul integer_ring (r:mat2) (A:mat2)`;
          `r':mat2`] SL2Z_COSET_EQ) THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_MESON_TAC[SL2Z_COSET_RIGHT_COSET]);;

(* ------------------------------------------------------------------------- *)
(* Words in S and S T. Every element of SL2(Z) is the product of one.        *)
(* ------------------------------------------------------------------------- *)

let mat2_listprod = new_definition
 `mat2_listprod (l:mat2 list) =
     ITLIST (ring_matrix_mul integer_ring) l (ring_matrix_1 integer_ring)`;;

let sl2z_st_word = new_definition
 `sl2z_st_word (l:mat2 list)
     <=> ALL (\A. A = sl2_s \/ A = ring_matrix_mul integer_ring sl2_s sl2_t)
         l`;;

let MAT2_LISTPROD_CLAUSES = prove
 (`mat2_listprod [] = ring_matrix_1 integer_ring /\
   (!A l. mat2_listprod (CONS A l) =
    ring_matrix_mul integer_ring A (mat2_listprod l))`,
  REWRITE_TAC[mat2_listprod; ITLIST]);;

let MAT2_LISTPROD_APPEND = prove
 (`!l1 l2. mat2_listprod (APPEND l1 l2) =
           ring_matrix_mul integer_ring (mat2_listprod l1) (mat2_listprod l2)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; MAT2_LISTPROD_CLAUSES; INTEGER_MATRIX_MUL_LID;
                  INTEGER_MATRIX_MUL_ASSOC]);;

let MAT2_LISTPROD_IN_SL2Z = prove
 (`!l. ALL (\A. A IN group_carrier modular_group) l
  ==> mat2_listprod l IN group_carrier modular_group`,
  LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[ALL; MAT2_LISTPROD_CLAUSES; MAT2_ID_IN_SL2Z;
               MAT2_MUL_IN_SL2Z]);;

let SL2Z_ST_WORD_SL2Z = prove
 (`!l. sl2z_st_word l ==> ALL (\A. A IN group_carrier modular_group) l`,
  REWRITE_TAC[sl2z_st_word] THEN GEN_TAC THEN MATCH_MP_TAC MONO_ALL THEN
  GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAT2_S_IN_SL2Z; MAT2_ST_IN_SL2Z]);;

let SL2Z_ST_WORD_ADJ = prove
 (`!l. sl2z_st_word l
       ==> ?l'. sl2z_st_word l' /\
                mat2_listprod l' = mat2_adj(mat2_listprod l)`,
  REWRITE_TAC[sl2z_st_word] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; MAT2_LISTPROD_CLAUSES] THENL
   [EXISTS_TAC `[]:mat2 list` THEN
    REWRITE_TAC[ALL; MAT2_LISTPROD_CLAUSES; INTEGER_MATRIX_1_MAT2; mat2_adj;
                MAT2_EQ] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:mat2 list` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[MAT2_ADJ_MUL] THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [EXISTS_TAC `APPEND l1 [sl2_s; sl2_s; sl2_s]`;
    EXISTS_TAC `APPEND l1
        [ring_matrix_mul integer_ring sl2_s sl2_t; ring_matrix_mul integer_ring
         sl2_s sl2_t; ring_matrix_mul integer_ring sl2_s sl2_t; ring_matrix_mul
             integer_ring sl2_s sl2_t; ring_matrix_mul integer_ring sl2_s
                 sl2_t]`] THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; MAT2_LISTPROD_APPEND;
                  MAT2_LISTPROD_CLAUSES] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; mat2_adj;
              INTEGER_MATRIX_1_MAT2;
              MAT2_EQ] THEN
  INT_ARITH_TAC);;

let SL2Z_ST_WORD_EXISTS = prove
 (`!A. A IN group_carrier modular_group
  ==> ?l. sl2z_st_word l /\ mat2_listprod l = A`,
  MATCH_MP_TAC SL2Z_INDUCT THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `[sl2_s]` THEN
    REWRITE_TAC[sl2z_st_word; ALL; MAT2_LISTPROD_CLAUSES;
                INTEGER_MATRIX_MUL_RID];
    EXISTS_TAC
    `[sl2_s; sl2_s; sl2_s; ring_matrix_mul integer_ring sl2_s sl2_t]` THEN
    REWRITE_TAC[sl2z_st_word; ALL; MAT2_LISTPROD_CLAUSES;
                INTEGER_MATRIX_MUL_RID] THEN
    REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`A:mat2`; `B:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `l1:mat2 list`)
                       (X_CHOOSE_TAC `l2:mat2 list`)))) THEN
    EXISTS_TAC `APPEND l1 l2:mat2 list` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[sl2z_st_word]) THEN
    ASM_REWRITE_TAC[sl2z_st_word; ALL_APPEND; MAT2_LISTPROD_APPEND];
    X_GEN_TAC `A:mat2` THEN
    DISCH_THEN(X_CHOOSE_THEN `l:mat2 list` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SL2Z_ST_WORD_ADJ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Path sums along words, and the coset coordinates of a homomorphism.       *)
(* ------------------------------------------------------------------------- *)

let sl2z_pathsum = define
 `(sl2z_pathsum (w:(mat2->bool)->mat2->complex) x [] = Cx(&0)) /\
  (sl2z_pathsum w x (CONS A l) =
     w x A + sl2z_pathsum w (right_coset modular_group x A) l)`;;

let sl2z_cocycle = new_definition
 `sl2z_cocycle (G:mat2->bool) (fhom:mat2->complex) x A =
    fhom(ring_matrix_mul integer_ring
         (ring_matrix_mul integer_ring (sl2z_coset_rep G x) A)
                 (mat2_adj
                  (sl2z_coset_rep G (right_coset modular_group x A))))`;;

let MAT2_ADJ_MUL_CANCEL = prove
 (`!c (X:mat2). ring_matrix_det integer_ring c = &1
  ==> ring_matrix_mul integer_ring (mat2_adj c)
      (ring_matrix_mul integer_ring c X) = X`,
  SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
           INTEGER_MATRIX_MUL_LID]);;

let SL2Z_ADDITIVE_ID = prove
 (`!G (fhom:mat2->complex).
        G subgroup_of modular_group /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B)
        ==> fhom (ring_matrix_1 integer_ring) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
                [`(ring_matrix_1 integer_ring:mat2)`;
                 `(ring_matrix_1 integer_ring:mat2)`]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN CONV_TAC COMPLEX_RING);;

let SL2Z_ADDITIVE_ADJ = prove
 (`!G (fhom:mat2->complex) A.
        G subgroup_of modular_group /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        A IN G
        ==> fhom(mat2_adj A) = --(fhom A)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "add") ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`] SL2Z_ADDITIVE_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  REMOVE_THEN "add" (MP_TAC o SPECL [`A:mat2`; `mat2_adj A`]) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring A (mat2_adj A) =
      ring_matrix_1 integer_ring` SUBST1_TAC THENL
   [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN ASM_MESON_TAC[SUBSET; SL2Z_DET];
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

let SL2Z_ADDITIVE_NEG_ID = prove
 (`!G (fhom:mat2->complex).
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B)
        ==> fhom(mat2_neg (ring_matrix_1 integer_ring)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`] SL2Z_ADDITIVE_ID) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
                [`mat2_neg (ring_matrix_1 integer_ring)`; `mat2_neg
                 (ring_matrix_1 integer_ring)`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring
      (mat2_neg (ring_matrix_1 integer_ring))
          (mat2_neg (ring_matrix_1 integer_ring)) = ring_matrix_1 integer_ring`
  SUBST1_TAC THENL
   [REWRITE_TAC[mat2_neg; INTEGER_MATRIX_1_MAT2; INTEGER_MATRIX_MUL_MAT2;
                MAT2_EQ] THEN INT_ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

let SL2Z_PATHSUM_COCYCLE = prove
 (`!G (fhom:mat2->complex) l x.
        G subgroup_of modular_group /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        x IN group_cosets modular_group G /\
            ALL (\A. A IN group_carrier modular_group) l
        ==>
        fhom(ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring (sl2z_coset_rep G x)
              (mat2_listprod l))
                (mat2_adj (sl2z_coset_rep G
                   (right_coset modular_group x (mat2_listprod l))))) =
            sl2z_pathsum (sl2z_cocycle G fhom) x l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; sl2z_pathsum; MAT2_LISTPROD_CLAUSES] THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
    REWRITE_TAC[SL2Z_COSET_RMUL_ID] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_REP) THEN
    ASM_SIMP_TAC[INTEGER_MATRIX_MUL_RID; MAT2_MUL_ADJ_RIGHT; SL2Z_DET] THEN
    DISCH_TAC THEN MATCH_MP_TAC SL2Z_ADDITIVE_ID THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:mat2->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  ABBREV_TAC `y = right_coset modular_group x h` THEN
  SUBGOAL_THEN `(y:mat2->bool) IN
      group_cosets modular_group G` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC SL2Z_COSETS_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:mat2->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[sl2z_cocycle] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `mat2_listprod t IN
      group_carrier modular_group` ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_LISTPROD_IN_SL2Z THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset modular_group x
       (ring_matrix_mul integer_ring h (mat2_listprod t))
       =
    right_coset modular_group y (mat2_listprod t)`
  SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[SL2Z_COSET_RMUL_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`] SL2Z_COSET_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring (sl2z_coset_rep G x)
        (ring_matrix_mul integer_ring h (mat2_listprod t)))
      (mat2_adj (sl2z_coset_rep G (right_coset modular_group y
                                     (mat2_listprod t)))) =
    ring_matrix_mul integer_ring
     (ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring (sl2z_coset_rep G x) h)
               (mat2_adj (sl2z_coset_rep G y)))
     (ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring (sl2z_coset_rep G y) (mat2_listprod t))
               (mat2_adj (sl2z_coset_rep G (right_coset modular_group y
                                              (mat2_listprod t)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[MAT2_ADJ_MUL_CANCEL; SL2Z_DET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "y" THEN MATCH_MP_TAC SL2Z_COCYCLE_IN THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SL2Z_COCYCLE_IN THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "y" THEN REWRITE_TAC[]]);;

let SL2Z_COSET_SELF = prove
 (`!G. G subgroup_of modular_group ==> G IN group_cosets modular_group G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
  REWRITE_TAC[MAT2_ID_IN_SL2Z] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`] RIGHT_COSET_ID) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  ASM_REWRITE_TAC[SL2Z_GROUP]);;

let SL2Z_COSET_RMUL_SUBGROUP = prove
 (`!G g. G subgroup_of modular_group /\ g IN G
         ==> right_coset modular_group G g = G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  SUBGOAL_THEN `G =
      right_coset modular_group G (ring_matrix_1 integer_ring)` MP_TAC THENL
   [MP_TAC(ISPECL [`G:mat2->bool`] SL2Z_COSET_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`] RIGHT_COSET_ID) THEN
    ASM_REWRITE_TAC[SL2Z_GROUP] THEN MESON_TAC[];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV) [th] THEN
                         GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])] THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SL2Z_COSET_RIGHT_COSET; MAT2_ID_IN_SL2Z; INTEGER_MATRIX_MUL_LID]
  THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ; MAT2_ID_IN_SL2Z] THEN
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; mat2_adj; GSYM INTEGER_MATRIX_1_MAT2;
              INTEGER_MATRIX_MUL_RID] THEN
  ASM_REWRITE_TAC[INT_NEG_0]);;

let SL2Z_COSET_REP_IN = prove
 (`!G x. G subgroup_of modular_group /\ x IN group_cosets modular_group G
         ==> sl2z_coset_rep G x IN x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`; `sl2z_coset_rep G x`]
    IN_RIGHT_COSET_SELF) THEN
  ASM_REWRITE_TAC[SL2Z_GROUP]);;

let SL2Z_HOM_PATHSUM = prove
 (`!G (fhom:mat2->complex) l.
        G subgroup_of modular_group /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        ALL (\A. A IN group_carrier modular_group) l /\ mat2_listprod l IN G
        ==> fhom(mat2_listprod l) = sl2z_pathsum (sl2z_cocycle G fhom) G l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`; `l:mat2 list`;
                 `G:mat2->bool`] SL2Z_PATHSUM_COCYCLE) THEN
  ASM_SIMP_TAC[SL2Z_COSET_SELF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SL2Z_COSET_RMUL_SUBGROUP] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `G:mat2->bool`] SL2Z_COSET_REP_IN) THEN
  ASM_SIMP_TAC[SL2Z_COSET_SELF] THEN
  ABBREV_TAC `r = sl2z_coset_rep G G` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL
           [`ring_matrix_mul integer_ring (r:mat2) (mat2_listprod l)`;
            `mat2_adj r`] th) THEN
    MP_TAC(SPECL [`r:mat2`; `mat2_listprod l`] th)) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`; `r:mat2`]
    SL2Z_ADDITIVE_ADJ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let SL2Z_COCYCLE_COBOUNDARY_ZERO = prove
 (`!G (fhom:mat2->complex) (m:(mat2->bool)->complex).
        G subgroup_of modular_group /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        (!y A. y IN group_cosets modular_group G /\
         (A = sl2_s \/ A = ring_matrix_mul integer_ring sl2_s sl2_t)
               ==> sl2z_cocycle G fhom y A =
                   m y - m (right_coset modular_group y A))
        ==> !g. g IN G ==> fhom g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:mat2 list` STRIP_ASSUME_TAC o
    MATCH_MP SL2Z_ST_WORD_EXISTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`; `l:mat2 list`]
    SL2Z_HOM_PATHSUM) THEN
  ASM_SIMP_TAC[SL2Z_ST_WORD_SL2Z] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_cosets modular_group G
        ==> sl2z_pathsum (sl2z_cocycle G fhom) y l =
            m y - m (right_coset modular_group y (mat2_listprod l))`
  (MP_TAC o SPEC `G:mat2->bool`) THENL
   [UNDISCH_TAC `sl2z_st_word l` THEN REWRITE_TAC[sl2z_st_word] THEN
    SPEC_TAC(`l:mat2 list`,`l:mat2 list`) THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ALL; sl2z_pathsum; MAT2_LISTPROD_CLAUSES] THENL
     [REWRITE_TAC[SL2Z_COSET_RMUL_ID; COMPLEX_SUB_REFL]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_SMT_TAC[MAT2_S_IN_SL2Z; MAT2_ST_IN_SL2Z]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `right_coset modular_group y h`) THEN
    ASM_SIMP_TAC[SL2Z_COSETS_RMUL; SL2Z_COSET_RMUL_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:mat2->bool`; `h:mat2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[SL2Z_COSET_SELF; SL2Z_COSET_RMUL_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The relations S^2 = (S T)^3 = -I, the coordinate of T, and T-orbits.      *)
(* ------------------------------------------------------------------------- *)

let SL2Z_ADDITIVE_NEG = prove
 (`!G (fhom:mat2->complex) A.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        A IN G
        ==> fhom(mat2_neg A) = fhom A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `mat2_neg A =
      ring_matrix_mul integer_ring (mat2_neg (ring_matrix_1 integer_ring)) A`
      SUBST1_TAC THENL
   [REWRITE_TAC[MAT2_NEG_MUL_LEFT; INTEGER_MATRIX_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`]
    SL2Z_ADDITIVE_NEG_ID) THEN
  ASM_SIMP_TAC[COMPLEX_ADD_LID]);;

let SL2Z_COCYCLE_NEG_ID = prove
 (`!G (fhom:mat2->complex) l x.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        x IN group_cosets modular_group G /\
            ALL (\A. A IN group_carrier modular_group) l /\
        mat2_listprod l = mat2_neg (ring_matrix_1 integer_ring)
        ==> sl2z_pathsum (sl2z_cocycle G fhom) x l = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`; `l:mat2 list`;
                 `x:mat2->bool`] SL2Z_PATHSUM_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_RMUL_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM MAT2_NEG_ID_CENTRAL] THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; SL2Z_DET; INTEGER_MATRIX_MUL_RID] THEN
  MATCH_MP_TAC SL2Z_ADDITIVE_NEG_ID THEN EXISTS_TAC `G:mat2->bool` THEN
  ASM_REWRITE_TAC[]);;

let SL2Z_COCYCLE_S_RELATION = prove
 (`!G (fhom:mat2->complex) x.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        x IN group_cosets modular_group G
        ==> sl2z_cocycle G fhom x sl2_s +
            sl2z_cocycle G fhom (right_coset modular_group x sl2_s) sl2_s =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`; `[sl2_s; sl2_s]`;
                 `x:mat2->bool`] SL2Z_COCYCLE_NEG_ID) THEN
  ASM_REWRITE_TAC[ALL; MAT2_S_IN_SL2Z; MAT2_LISTPROD_CLAUSES;
                  INTEGER_MATRIX_MUL_RID;
                  MAT2_S_SQUARED; sl2z_pathsum; COMPLEX_ADD_RID]);;

let SL2Z_COCYCLE_ST_RELATION = prove
 (`!G (fhom:mat2->complex) x.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        x IN group_cosets modular_group G
        ==> sl2z_cocycle G fhom x (ring_matrix_mul integer_ring sl2_s sl2_t) +
            sl2z_cocycle G fhom
                (right_coset modular_group x
                 (ring_matrix_mul integer_ring sl2_s sl2_t))
                     (ring_matrix_mul integer_ring sl2_s sl2_t) +
            sl2z_cocycle G fhom
              (right_coset modular_group
               (right_coset modular_group x
                (ring_matrix_mul integer_ring sl2_s sl2_t))
                 (ring_matrix_mul integer_ring sl2_s sl2_t))
                     (ring_matrix_mul integer_ring sl2_s sl2_t) =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`;
                 `[ring_matrix_mul integer_ring sl2_s sl2_t; ring_matrix_mul
                   integer_ring sl2_s sl2_t; ring_matrix_mul integer_ring sl2_s
                       sl2_t]`; `x:mat2->bool`]
    SL2Z_COCYCLE_NEG_ID) THEN
  ASM_REWRITE_TAC[ALL; MAT2_ST_IN_SL2Z; MAT2_LISTPROD_CLAUSES;
                  INTEGER_MATRIX_MUL_RID;
                  MAT2_ST_CUBED; sl2z_pathsum; COMPLEX_ADD_RID]);;

let MAT2_T_NEG_S_ST = prove
 (`sl2_t =
  mat2_neg
      (ring_matrix_mul integer_ring sl2_s
       (ring_matrix_mul integer_ring sl2_s sl2_t))`,
  REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; mat2_neg; MAT2_EQ] THEN
  INT_ARITH_TAC);;

let SL2Z_COCYCLE_T = prove
 (`!G (fhom:mat2->complex) x.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
        x IN group_cosets modular_group G
        ==> sl2z_cocycle G fhom x sl2_t =
            sl2z_cocycle G fhom x sl2_s +
            sl2z_cocycle G fhom (right_coset modular_group x sl2_s)
                (ring_matrix_mul integer_ring sl2_s sl2_t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`G:mat2->bool`; `fhom:mat2->complex`;
          `[sl2_s; ring_matrix_mul integer_ring sl2_s sl2_t]`;
                 `x:mat2->bool`] SL2Z_PATHSUM_COCYCLE) THEN
  ASM_REWRITE_TAC[ALL; MAT2_S_IN_SL2Z; MAT2_ST_IN_SL2Z; MAT2_LISTPROD_CLAUSES;
                  INTEGER_MATRIX_MUL_RID; sl2z_pathsum; COMPLEX_ADD_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[sl2z_cocycle] THEN
  SUBGOAL_THEN
   `right_coset modular_group x sl2_t =
    right_coset modular_group x
        (ring_matrix_mul integer_ring sl2_s
         (ring_matrix_mul integer_ring sl2_s sl2_t))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MAT2_T_NEG_S_ST] THEN
    SUBGOAL_THEN `mat2_neg
        (ring_matrix_mul integer_ring sl2_s
         (ring_matrix_mul integer_ring sl2_s sl2_t)) =
                  ring_matrix_mul integer_ring
                      (mat2_neg (ring_matrix_1 integer_ring))
                          (ring_matrix_mul integer_ring sl2_s
                           (ring_matrix_mul integer_ring sl2_s sl2_t))`
    SUBST1_TAC THENL
     [REWRITE_TAC[MAT2_NEG_MUL_LEFT; INTEGER_MATRIX_MUL_LID]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SL2Z_COSET_RMUL_MUL] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_RMUL_NEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
   [MAT2_T_NEG_S_ST] THEN
  REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT] THEN
  MATCH_MP_TAC SL2Z_ADDITIVE_NEG THEN EXISTS_TAC `G:mat2->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SL2Z_COCYCLE_IN THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z; MAT2_ST_IN_SL2Z]);;

let MAT2_LISTPROD_REPLICATE_T = prove
 (`!n. mat2_listprod (REPLICATE n sl2_t) = ring_mat2 (&1) (&n) (&0) (&1)`,
  INDUCT_TAC THEN REWRITE_TAC[REPLICATE; MAT2_LISTPROD_CLAUSES] THENL
   [REWRITE_TAC[MAT2_TPOW_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM MAT2_TPOW_1; GSYM MAT2_TPOW_ADD] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

let ALL_REPLICATE_SL2Z = prove
 (`!A n. A IN group_carrier modular_group
  ==> ALL (\B. B IN group_carrier modular_group) (REPLICATE n A)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[REPLICATE; ALL]);;

let NUMSEG_LT_SUC_IMAGE = prove
 (`!n. {j | j < SUC n} = 0 INSERT IMAGE SUC {j | j < n}`,
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LT_0; NOT_SUC; SUC_INJ; LT_SUC] THEN MESON_TAC[]);;

let SL2Z_PATHSUM_REPLICATE = prove
 (`!(w:(mat2->bool)->mat2->complex) A n x.
        sl2z_pathsum w x (REPLICATE n A) =
        vsum {j | j < n}
          (\j. w (right_coset modular_group x
                    (mat2_listprod (REPLICATE j A))) A)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[REPLICATE; sl2z_pathsum] THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[NUMSEG_LT_SUC_IMAGE] THEN GEN_TAC THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT; IN_IMAGE; NOT_SUC;
           VSUM_IMAGE; SUC_INJ] THEN
  REWRITE_TAC[REPLICATE; MAT2_LISTPROD_CLAUSES; SL2Z_COSET_RMUL_ID] THEN
  REWRITE_TAC[o_DEF; REPLICATE; MAT2_LISTPROD_CLAUSES;
              SL2Z_COSET_RMUL_MUL]);;

let MAT2_TRACE_CONJ = prove
 (`!r M. ring_matrix_det integer_ring r = &1
         ==>
         (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring r M)
          (mat2_adj r))$1$1 +
             (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring r M)
              (mat2_adj r))$2$2 =
             M$1$1 + M$2$2`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; mat2_adj;
              INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Parabolic elements and parabolic homomorphisms.                           *)
(* ------------------------------------------------------------------------- *)

let sl2z_parabolic = new_definition
 `sl2z_parabolic (A:mat2) <=>
    A IN group_carrier modular_group /\
        (A$1$1 + A$2$2 = &2 \/ A$1$1 + A$2$2 = -- &2)`;;

let sl2z_parabolic_hom = new_definition
 `sl2z_parabolic_hom (G:mat2->bool) (fhom:mat2->complex) <=>
    (!A B. A IN G /\ B IN G
     ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B) /\
    (!A. A IN G /\ sl2z_parabolic A ==> fhom A = Cx(&0))`;;

let SL2Z_PARABOLIC_HOM_TORBIT = prove
 (`!G (fhom:mat2->complex) x n.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        sl2z_parabolic_hom G fhom /\ x IN group_cosets modular_group G /\
        right_coset modular_group x (ring_mat2 (&1) (&n) (&0) (&1)) = x
        ==> vsum {j | j < n}
              (\j. sl2z_cocycle G fhom
                     (right_coset modular_group x
                      (ring_mat2 (&1) (&j) (&0) (&1)))
                         sl2_s +
                   sl2z_cocycle G fhom
                     (right_coset modular_group
                        (right_coset modular_group x
                         (ring_mat2 (&1) (&j) (&0) (&1))) sl2_s)
                     (ring_matrix_mul integer_ring sl2_s sl2_t)) =
            Cx(&0)`,
  REWRITE_TAC[sl2z_parabolic_hom] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  TRANS_TAC EQ_TRANS
   `vsum {j | j < n}
      (\j. sl2z_cocycle G fhom
             (right_coset modular_group x (ring_mat2 (&1) (&j) (&0) (&1):mat2))
                 sl2_t)`
             THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SL2Z_COCYCLE_T THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sl2z_cocycle G (fhom:mat2->complex)`; `sl2_t`; `n:num`;
                 `x:mat2->bool`] SL2Z_PATHSUM_REPLICATE) THEN
  REWRITE_TAC[MAT2_LISTPROD_REPLICATE_T] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `fhom:mat2->complex`;
                 `REPLICATE n sl2_t`; `x:mat2->bool`]
    SL2Z_PATHSUM_COCYCLE) THEN
  ASM_SIMP_TAC[ALL_REPLICATE_SL2Z; MAT2_T_IN_SL2Z;
               MAT2_LISTPROD_REPLICATE_T] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
           [`G:mat2->bool`; `x:mat2->bool`;
            `(ring_mat2 (&1) (&n) (&0) (&1):mat2)`]
      SL2Z_COCYCLE_IN) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
    ASM_REWRITE_TAC[sl2z_parabolic] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MAT2_TRACE_CONJ; SL2Z_DET; MAT2_MUL_IN_SL2Z;
                 MAT2_ADJ_IN_SL2Z; MODULAR_GROUP_TRANSLATION] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the 2-cycles of an involution and of the 3-cycles of a *)
(* permutation of order 3, on a finite set.                                  *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_CYCLE_REPS = prove
 (`!(X:A->bool) s.
        FINITE X /\ (!x. x IN X ==> s x IN X /\ s(s x) = x)
        ==> ?K. K SUBSET X /\ (!x. x IN K ==> ~(s x = x)) /\
                (!x. x IN X /\ ~(s x = x) ==> x IN K \/ s x IN K) /\
                CARD X = CARD {x | x IN X /\ s x = x} + 2 * CARD K`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = \x:A. @y:A. y IN {x, s x}` THEN
  SUBGOAL_THEN `!x:A. c x IN {x, s x}` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN MESON_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN X ==> (c:A->A)(s x) = c x` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[INSERT_AC];
    ALL_TAC] THEN
  EXISTS_TAC `{x:A | x IN X /\ ~(s x = x) /\ c x = x}` THEN
  REPEAT CONJ_TAC THENL
   [SET_TAC[];
    SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `x:A` (ASSUME `!x:A. (c:A->A) x IN {x, s x}`)) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[]; DISJ2_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `K = {x:A | x IN X /\ ~(s x = x) /\ c x = x}` THEN
  SUBGOAL_THEN `!x:A. x IN K <=> x IN X /\ ~(s x = x) /\ c x = x`
  ASSUME_TAC THENL [EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `X = {x:A | x IN X /\ s x = x} UNION (K UNION IMAGE s K)`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    DISCH_TAC THEN ASM_CASES_TAC `(s:A->A) x = x` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `x:A` (ASSUME `!x:A. (c:A->A) x IN {x, s x}`)) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISJ2_TAC THEN EXISTS_TAC `(s:A->A) x` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(K:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `X:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (s:A->A) K) = CARD K` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (K:A->bool) (IMAGE s K) /\
                DISJOINT {x:A | x IN X /\ s x = x} (K UNION IMAGE s K)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_UNION; IN_IMAGE;
                    IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_UNION; FINITE_UNION; FINITE_IMAGE; FINITE_RESTRICT;
               GSYM DISJOINT] THEN
  ARITH_TAC);;

let ORDER3_CYCLE_REPS = prove
 (`!(X:A->bool) r.
        FINITE X /\ (!x. x IN X ==> r x IN X /\ r(r(r x)) = x)
        ==> ?K. K SUBSET X /\ (!x. x IN K ==> ~(r x = x)) /\
                (!x. x IN K ==> ~(r x IN K)) /\
                (!x. x IN X /\ ~(r x = x)
                     ==> x IN K \/ r x IN K \/ r(r x) IN K) /\
                CARD X = CARD {x | x IN X /\ r x = x} + 3 * CARD K`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x y:A. x IN X /\ y IN X /\ (r:A->A) x = r y ==> x = y`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN X /\ ~(r x = x) ==> ~(r(r x) = x) /\ ~(r(r x) = r x)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = \x:A. @y:A. y IN {x, r x, r(r x)}` THEN
  SUBGOAL_THEN `!x:A. c x IN {x, r x, r(r x)}` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN MESON_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN X ==> (c:A->A)(r x) = c x` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[INSERT_AC];
    ALL_TAC] THEN
  ABBREV_TAC `K = {x:A | x IN X /\ ~(r x = x) /\ c x = x}` THEN
  SUBGOAL_THEN `!x:A. x IN K <=> x IN X /\ ~(r x = x) /\ c x = x`
  ASSUME_TAC THENL [EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN K ==> ~(r x IN K) /\ ~(r(r x) IN K)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN X /\ ~(r x = x) ==> x IN K \/ r x IN K \/ r(r x) IN K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `x:A` (ASSUME `!x:A. (c:A->A) x IN {x, r x, r(r x)}`)) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `K:A->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X = {x:A | x IN X /\ r x = x} UNION
        (K UNION (IMAGE r K UNION IMAGE (\x. r(r x)) K))`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    DISCH_TAC THEN ASM_CASES_TAC `(r:A->A) x = x` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `x:A` (ASSUME
      `!x:A. x IN X /\ ~(r x = x) ==> x IN K \/ r x IN K \/ r(r x) IN K`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `(r:A->A) x` THEN ASM_SMT_TAC[];
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      EXISTS_TAC `(r:A->A)(r x)` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(K:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `X:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (r:A->A) K) = CARD K /\
                CARD(IMAGE (\x:A. r(r x)) K) = CARD K`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `DISJOINT (IMAGE (r:A->A) K) (IMAGE (\x. r(r x)) K) /\
    DISJOINT (K:A->bool) (IMAGE r K UNION IMAGE (\x. r(r x)) K) /\
    DISJOINT {x:A | x IN X /\ r x = x}
             (K UNION (IMAGE r K UNION IMAGE (\x. r(r x)) K))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_UNION; IN_IMAGE;
                IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_UNION; FINITE_UNION; FINITE_IMAGE; FINITE_RESTRICT;
               GSYM DISJOINT] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fixed points of S and S T, the T-orbits (cusps), and the genus.           *)
(* ------------------------------------------------------------------------- *)

let sl2z_elliptic2_cosets = new_definition
 `sl2z_elliptic2_cosets (G:mat2->bool) =
    {x | x IN group_cosets modular_group G /\
     right_coset modular_group x sl2_s = x}`;;

let sl2z_elliptic3_cosets = new_definition
 `sl2z_elliptic3_cosets (G:mat2->bool) =
    {x | x IN group_cosets modular_group G /\
     right_coset modular_group x (ring_matrix_mul integer_ring sl2_s sl2_t) =
         x}`;;

let sl2z_torbit = new_definition
 `sl2z_torbit (x:mat2->bool) =
    {right_coset modular_group x (ring_mat2 (&1) (&j) (&0) (&1)) | j IN
     (:num)}`;;

let sl2z_cusp_classes = new_definition
 `sl2z_cusp_classes (G:mat2->bool) =
     {sl2z_torbit x | x IN group_cosets modular_group G}`;;

let sl2z_genus = new_definition
 `sl2z_genus (G:mat2->bool) =
    &1 + &(CARD(group_cosets modular_group G)) / &12 -
    &(CARD(sl2z_elliptic2_cosets G)) / &4 -
    &(CARD(sl2z_elliptic3_cosets G)) / &3 -
    &(CARD(sl2z_cusp_classes G)) / &2:real`;;

let SL2Z_COSET_S_S = prove
 (`!G x. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
         x IN group_cosets modular_group G
         ==> right_coset modular_group (right_coset modular_group x sl2_s)
               sl2_s = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL2Z_COSET_RMUL_MUL; MAT2_S_SQUARED] THEN
  MATCH_MP_TAC SL2Z_COSET_RMUL_NEG THEN EXISTS_TAC `G:mat2->bool` THEN
  ASM_REWRITE_TAC[]);;

let SL2Z_COSET_ST_ST_ST = prove
 (`!G x. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
         x IN group_cosets modular_group G
         ==> right_coset modular_group
               (right_coset modular_group
                (right_coset modular_group x
                 (ring_matrix_mul integer_ring sl2_s sl2_t))
                  (ring_matrix_mul integer_ring sl2_s sl2_t))
                      (ring_matrix_mul integer_ring sl2_s sl2_t) = x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SL2Z_COSET_RMUL_MUL; GSYM INTEGER_MATRIX_MUL_ASSOC;
              MAT2_ST_CUBED] THEN
  MATCH_MP_TAC SL2Z_COSET_RMUL_NEG THEN EXISTS_TAC `G:mat2->bool` THEN
  ASM_REWRITE_TAC[]);;

let SL2Z_COSET_RMUL_INJ = prove
 (`!x y A. A IN group_carrier modular_group
           ==>
           (right_coset modular_group x A = right_coset modular_group y A <=>
                x = y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z. right_coset modular_group z (mat2_adj A)`)
  THEN
  ASM_SIMP_TAC[SL2Z_COSET_RMUL_MUL; MAT2_MUL_ADJ_RIGHT; SL2Z_DET;
               SL2Z_COSET_RMUL_ID]);;

let SL2Z_COSET_TPOW_NEG = prove
 (`!x n. right_coset modular_group
  (right_coset modular_group x (ring_mat2 (&1) (&n) (&0) (&1)))
           (ring_mat2 (&1) (-- &n) (&0) (&1)) = x`,
  REWRITE_TAC[SL2Z_COSET_RMUL_MUL; GSYM MAT2_TPOW_ADD; INT_ADD_RINV;
              MAT2_TPOW_0; SL2Z_COSET_RMUL_ID]);;

let SL2Z_COSET_TPOW_ADD = prove
 (`!x m n. right_coset modular_group
  (right_coset modular_group x (ring_mat2 (&1) (&m) (&0) (&1)))
             (ring_mat2 (&1) (&n) (&0) (&1)) =
           right_coset modular_group x (ring_mat2 (&1) (&(m + n)) (&0) (&1))`,
  REWRITE_TAC[SL2Z_COSET_RMUL_MUL; GSYM MAT2_TPOW_ADD; INT_OF_NUM_ADD]);;

let SL2Z_TORBIT_PERIOD = prove
 (`!G x. G SUBSET group_carrier modular_group /\
  FINITE(group_cosets modular_group G) /\ x IN group_cosets modular_group G
         ==> ?n. 0 < n /\
             right_coset modular_group x (ring_mat2 (&1) (&n) (&0) (&1)) = x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `f =
      \j. right_coset modular_group x (ring_mat2 (&1) (&j) (&0) (&1):mat2)`
      THEN
  SUBGOAL_THEN `?i j. i < j /\ (f:num->mat2->bool) i = f j`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM]) THEN
    MP_TAC(ISPEC `f:num->mat2->bool` INFINITE_IMAGE_INJ) THEN
    ANTS_TAC THENL [MATCH_MP_TAC WLOG_LT THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(:num)`) THEN
    REWRITE_TAC[num_INFINITE; INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_cosets modular_group G` THEN
    ASM_REWRITE_TAC[SUBSET; IN_IMAGE; IN_UNIV] THEN EXPAND_TAC "f" THEN
    ASM_MESON_TAC[SL2Z_COSETS_RMUL; MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  EXISTS_TAC `j - i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
    `\z. right_coset modular_group z (ring_mat2 (&1) (-- &i) (&0) (&1):mat2)`)
    THEN
  EXPAND_TAC "f" THEN REWRITE_TAC[SL2Z_COSET_TPOW_NEG] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  REWRITE_TAC[SL2Z_COSET_RMUL_MUL; GSYM MAT2_TPOW_ADD] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN INT_ARITH_TAC);;

let SL2Z_COSET_TPOW_CANCEL = prove
 (`!x i j. i <= j /\
           right_coset modular_group x (ring_mat2 (&1) (&i) (&0) (&1)) =
           right_coset modular_group x (ring_mat2 (&1) (&j) (&0) (&1))
           ==> right_coset modular_group x
               (ring_mat2 (&1) (&(j - i)) (&0) (&1)) =
               x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
    `\z. right_coset modular_group z (ring_mat2 (&1) (-- &i) (&0) (&1):mat2)`)
    THEN
  REWRITE_TAC[SL2Z_COSET_TPOW_NEG] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  REWRITE_TAC[SL2Z_COSET_RMUL_MUL; GSYM MAT2_TPOW_ADD] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN INT_ARITH_TAC);;

let SL2Z_COSET_TPOW_MULT = prove
 (`!x n q. right_coset modular_group x (ring_mat2 (&1) (&n) (&0) (&1)) = x
           ==> right_coset modular_group x
               (ring_mat2 (&1) (&(q * n)) (&0) (&1)) =
               x`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; MAT2_TPOW_0; SL2Z_COSET_RMUL_ID] THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  ASM_SIMP_TAC[GSYM SL2Z_COSET_TPOW_ADD]);;

let SL2Z_TORBIT_ENUM = prove
 (`!G x. G SUBSET group_carrier modular_group /\
  FINITE(group_cosets modular_group G) /\ x IN group_cosets modular_group G
         ==> ?n. 0 < n /\
             right_coset modular_group x (ring_mat2 (&1) (&n) (&0) (&1)) = x /\
                 (!i j. i < n /\ j < n /\
                        right_coset modular_group x
                            (ring_mat2 (&1) (&i) (&0) (&1)) =
                        right_coset modular_group x
                            (ring_mat2 (&1) (&j) (&0) (&1))
                        ==> i = j) /\
                 sl2z_torbit x =
                 IMAGE
                     (\j. right_coset modular_group x
                      (ring_mat2 (&1) (&j) (&0) (&1)))
                       {j | j < n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_TORBIT_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC WLOG_LT THEN REPEAT CONJ_TAC THENL
     [MESON_TAC[]; MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`x:mat2->bool`; `i:num`; `j:num`]
      SL2Z_COSET_TPOW_CANCEL) THEN
    ASM_SIMP_TAC[LT_IMP_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j - i:num` o check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [ASM_ARITH_TAC; ASM_MESON_TAC[ARITH_RULE `i < j ==> 0 < j - i`]];
    ALL_TAC] THEN
  REWRITE_TAC[sl2z_torbit] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `y:mat2->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    EXISTS_TAC `k MOD n` THEN CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC] THEN
    MP_TAC(SPECL [`k:num`; `n:num`] DIVISION) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RATOR_CONV o
                                          LAND_CONV o RAND_CONV)
                                         [CONJUNCT1 th]) THEN
    REWRITE_TAC[GSYM SL2Z_COSET_TPOW_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SL2Z_COSET_TPOW_MULT THEN ASM_REWRITE_TAC[];
    MESON_TAC[]]);;

let SL2Z_TORBIT_SUBSET = prove
 (`!G x. G SUBSET group_carrier modular_group /\
  x IN group_cosets modular_group G
         ==> sl2z_torbit x SUBSET group_cosets modular_group G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[sl2z_torbit; SUBSET; IN_ELIM_THM; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]);;

let SL2Z_TORBIT_REFL = prove
 (`!x. x IN sl2z_torbit x`,
  GEN_TAC THEN REWRITE_TAC[sl2z_torbit; IN_ELIM_THM; IN_UNIV] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[MAT2_TPOW_0; SL2Z_COSET_RMUL_ID]);;

let SL2Z_TORBIT_EQ = prove
 (`!G x y. G SUBSET group_carrier modular_group /\
  FINITE(group_cosets modular_group G) /\ x IN group_cosets modular_group G /\
           y IN sl2z_torbit x
           ==> sl2z_torbit y = sl2z_torbit x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_TORBIT_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(y:mat2->bool) IN sl2z_torbit x` THEN
  REWRITE_TAC[sl2z_torbit; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV; SL2Z_COSET_TPOW_ADD] THEN
  X_GEN_TAC `z:mat2->bool` THEN EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  EXISTS_TAC `k + i * (n - 1)` THEN
  SUBGOAL_THEN `i + k + i * (n - 1) = i * n + k` SUBST1_TAC THENL
   [UNDISCH_TAC `0 < n` THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[LT_REFL; SUC_SUB1] THEN ARITH_TAC;
    REWRITE_TAC[GSYM SL2Z_COSET_TPOW_ADD] THEN
    ASM_SIMP_TAC[SL2Z_COSET_TPOW_MULT]]);;

let SL2Z_IN_CUSP_CLASS = prove
 (`!G x y. G SUBSET group_carrier modular_group /\
  FINITE(group_cosets modular_group G) /\
           x IN group_cosets modular_group G /\
               y IN group_cosets modular_group G
           ==> (y IN sl2z_torbit x <=> sl2z_torbit x = sl2z_torbit y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[SL2Z_TORBIT_EQ];
    MESON_TAC[SL2Z_TORBIT_REFL]]);;

let SL2Z_TORBIT_RMUL_T = prove
 (`!G x. G SUBSET group_carrier modular_group /\
  FINITE(group_cosets modular_group G) /\ x IN group_cosets modular_group G
         ==> sl2z_torbit (right_coset modular_group x sl2_t) = sl2z_torbit x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SL2Z_TORBIT_EQ THEN
  EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sl2z_torbit; IN_ELIM_THM; IN_UNIV] THEN
  EXISTS_TAC `1` THEN REWRITE_TAC[MAT2_TPOW_1]);;

let FINITE_SL2Z_TORBIT = prove
 (`!G x. G SUBSET group_carrier modular_group /\
  FINITE(group_cosets modular_group G) /\ x IN group_cosets modular_group G
         ==> FINITE(sl2z_torbit x)`,
  MESON_TAC[SL2Z_TORBIT_SUBSET; FINITE_SUBSET]);;

let FINITE_SL2Z_CUSP_CLASSES = prove
 (`!G. FINITE(group_cosets modular_group G) ==> FINITE(sl2z_cusp_classes G)`,
  SIMP_TAC[sl2z_cusp_classes; SIMPLE_IMAGE; FINITE_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The cusp sums of the coordinates.                                         *)
(* ------------------------------------------------------------------------- *)

let sl2z_cusp_sum = new_definition
 `sl2z_cusp_sum (cl:(mat2->bool)->bool) (w:(mat2->bool)->mat2->complex) =
    vsum cl
        (\y. w y sl2_s +
         w (right_coset modular_group y sl2_s)
             (ring_matrix_mul integer_ring sl2_s sl2_t))`;;

let SL2Z_CUSP_SUM_PARABOLIC = prove
 (`!G (fhom:mat2->complex) x.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        FINITE(group_cosets modular_group G) /\ sl2z_parabolic_hom G fhom /\
        x IN group_cosets modular_group G
        ==> sl2z_cusp_sum (sl2z_torbit x) (sl2z_cocycle G fhom) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_TORBIT_ENUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sl2z_cusp_sum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC SL2Z_PARABOLIC_HOM_TORBIT THEN
  ASM_REWRITE_TAC[]);;

let SL2Z_COSET_S_ST = prove
 (`!G x. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
         x IN group_cosets modular_group G
         ==> right_coset modular_group (right_coset modular_group x sl2_s)
               (ring_matrix_mul integer_ring sl2_s sl2_t) =
                   right_coset modular_group x sl2_t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL2Z_COSET_RMUL_MUL] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [MAT2_T_NEG_S_ST] THEN
  SUBGOAL_THEN `mat2_neg
      (ring_matrix_mul integer_ring sl2_s
       (ring_matrix_mul integer_ring sl2_s sl2_t)) =
                ring_matrix_mul integer_ring
                    (mat2_neg (ring_matrix_1 integer_ring))
                        (ring_matrix_mul integer_ring sl2_s
                         (ring_matrix_mul integer_ring sl2_s sl2_t))`
  SUBST1_TAC THENL
  [REWRITE_TAC[MAT2_NEG_MUL_LEFT; INTEGER_MATRIX_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SL2Z_COSET_RMUL_MUL] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_RMUL_NEG) THEN
  ASM_SIMP_TAC[]);;

let SL2Z_CUSP_SUM_COBOUNDARY = prove
 (`!G (w:(mat2->bool)->mat2->complex) m x.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        FINITE(group_cosets modular_group G) /\
            x IN group_cosets modular_group G /\
        (!y A. y IN group_cosets modular_group G /\
         (A = sl2_s \/ A = ring_matrix_mul integer_ring sl2_s sl2_t)
               ==> w y A = m y - m (right_coset modular_group y A))
        ==> sl2z_cusp_sum (sl2z_torbit x) w = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_TORBIT_SUBSET) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] FINITE_SL2Z_TORBIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[sl2z_cusp_sum] THEN
  TRANS_TAC EQ_TRANS
   `vsum (sl2z_torbit x)
      (\y. (m:(mat2->bool)->complex) y -
           m (right_coset modular_group y sl2_t))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:mat2->bool) IN
        group_cosets modular_group G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[SL2Z_COSETS_RMUL; MAT2_S_IN_SL2Z] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`] SL2Z_COSET_S_ST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_SUB; COMPLEX_SUB_0] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`m:(mat2->bool)->complex`;
                 `\y. right_coset modular_group y sl2_t`;
                 `sl2z_torbit x`] VSUM_INJECTION) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`; `y:mat2->bool`]
      SL2Z_TORBIT_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[sl2z_torbit; IN_ELIM_THM; IN_UNIV] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[MAT2_TPOW_1];
    SIMP_TAC[SL2Z_COSET_RMUL_INJ; MAT2_T_IN_SL2Z]]);;

let SL2Z_CUSP_SUM_LINEAR = prove
 (`!cl (J:B->bool) (a:B->complex) (w:B->(mat2->bool)->mat2->complex).
        FINITE cl /\ FINITE J
        ==> sl2z_cusp_sum cl (\y A. vsum J (\j. a j * w j y A)) =
            vsum J (\j. a j * sl2z_cusp_sum cl (w j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sl2z_cusp_sum] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD; GSYM COMPLEX_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MP_TAC(ISPECL
   [`\(y:mat2->bool) (j:B). (a:B->complex) j *
       ((w:B->(mat2->bool)->mat2->complex) j y sl2_s +
        w j (right_coset modular_group y sl2_s)
            (ring_matrix_mul integer_ring sl2_s sl2_t))`;
    `cl:(mat2->bool)->bool`; `J:B->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[]);;

let SL2Z_CUSP_SUM_ADD = prove
 (`!cl (u:(mat2->bool)->mat2->complex) v.
        FINITE cl
        ==> sl2z_cusp_sum cl (\y A. u y A + v y A) =
            sl2z_cusp_sum cl u + sl2z_cusp_sum cl v`,
  SIMP_TAC[sl2z_cusp_sum; GSYM VSUM_ADD] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The relations of the coordinates, and elements separating the cusps.      *)
(* ------------------------------------------------------------------------- *)

let sl2z_coset_relations = new_definition
 `sl2z_coset_relations (G:mat2->bool) (w:(mat2->bool)->mat2->complex) <=>
    !x. x IN group_cosets modular_group G
        ==> w x sl2_s + w (right_coset modular_group x sl2_s) sl2_s =
            Cx(&0) /\
            w x (ring_matrix_mul integer_ring sl2_s sl2_t) +
                w
                (right_coset modular_group x
                 (ring_matrix_mul integer_ring sl2_s sl2_t))
                     (ring_matrix_mul integer_ring sl2_s sl2_t) +
            w
            (right_coset modular_group
             (right_coset modular_group x
              (ring_matrix_mul integer_ring sl2_s sl2_t))
                 (ring_matrix_mul integer_ring sl2_s sl2_t))
                     (ring_matrix_mul integer_ring sl2_s sl2_t) =
            Cx(&0)`;;

let SL2Z_COCYCLE_RELATIONS = prove
 (`!G (fhom:mat2->complex).
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        (!A B. A IN G /\ B IN G
         ==> fhom(ring_matrix_mul integer_ring A B) = fhom A + fhom B)
        ==> sl2z_coset_relations G (sl2z_cocycle G fhom)`,
  SIMP_TAC[sl2z_coset_relations; SL2Z_COCYCLE_S_RELATION;
           SL2Z_COCYCLE_ST_RELATION]);;

let SL2Z_COBOUNDARY_RELATIONS = prove
 (`!G (m:(mat2->bool)->complex).
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G
        ==> sl2z_coset_relations G
              (\y A. m y - m (right_coset modular_group y A))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sl2z_coset_relations] THEN
  X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_S_S) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_ST_ST_ST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let SL2Z_RELATIONS_ADD = prove
 (`!G (u:(mat2->bool)->mat2->complex) v.
        sl2z_coset_relations G u /\ sl2z_coset_relations G v
        ==> sl2z_coset_relations G (\y A. u y A + v y A)`,
  REWRITE_TAC[sl2z_coset_relations] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:mat2->bool`)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let SL2Z_RELATIONS_VSUM = prove
 (`!G (J:B->bool) (a:B->complex) (w:B->(mat2->bool)->mat2->complex).
        FINITE J /\ (!j. j IN J ==> sl2z_coset_relations G (w j))
        ==> sl2z_coset_relations G (\y A. vsum J (\j. a j * w j y A))`,
  REWRITE_TAC[sl2z_coset_relations] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD] THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `j:B` THEN
  DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:mat2->bool`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[COMPLEX_MUL_RZERO]);;

let SL2Z_COSET_S_SWAP = prove
 (`!G x y. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
           x IN group_cosets modular_group G /\
               y IN group_cosets modular_group G
           ==> (right_coset modular_group y sl2_s =
                right_coset modular_group x sl2_s <=> y = x) /\
               (right_coset modular_group y sl2_s = x <=>
                y = right_coset modular_group x sl2_s)`,
  REPEAT STRIP_TAC THEN SIMP_TAC[SL2Z_COSET_RMUL_INJ; MAT2_S_IN_SL2Z] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_S_S) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`] SL2Z_COSET_S_S) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `\z. right_coset modular_group z sl2_s`)
    THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let SL2Z_CUSP_SEPARATING = prove
 (`!G. G subgroup_of modular_group /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
       FINITE(group_cosets modular_group G)
       ==> !x. x IN group_cosets modular_group G
               ==> ?z. sl2z_coset_relations G z /\
                       !y. y IN group_cosets modular_group G
                           ==> sl2z_cusp_sum (sl2z_torbit y) z =
                               (if sl2z_torbit y = sl2z_torbit x
                                then Cx(&1) else Cx(&0)) -
                               (if sl2z_torbit y = sl2z_torbit G
                                then Cx(&1) else Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  ABBREV_TAC
   `P = \x. ?z. sl2z_coset_relations G z /\
               !y. y IN group_cosets modular_group G
                   ==> sl2z_cusp_sum (sl2z_torbit y) z =
                       (if sl2z_torbit y = sl2z_torbit x
                        then Cx(&1) else Cx(&0)) -
                       (if sl2z_torbit y = sl2z_torbit G
                        then Cx(&1) else Cx(&0))` THEN
  SUBGOAL_THEN `!x. x IN group_cosets modular_group G
      ==> (P:(mat2->bool)->bool) x`
  MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "P" THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x. x IN group_cosets modular_group G /\ (P:(mat2->bool)->bool) x
        ==> P(right_coset modular_group x sl2_s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:mat2->bool` THEN EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `z:(mat2->bool)->mat2->complex` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `xs = right_coset modular_group x sl2_s` THEN
    SUBGOAL_THEN `(xs:mat2->bool) IN
        group_cosets modular_group G` ASSUME_TAC THENL
     [EXPAND_TAC "xs" THEN MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
      ASM_REWRITE_TAC[MAT2_S_IN_SL2Z];
      ALL_TAC] THEN
    EXISTS_TAC
     `\y A. (z:(mat2->bool)->mat2->complex) y A +
            (if A = sl2_s
             then (if y = xs then Cx(&1) else Cx(&0)) -
                  (if y = x then Cx(&1) else Cx(&0))
             else Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_RELATIONS_ADD THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[sl2z_coset_relations] THEN
      SUBGOAL_THEN `~(ring_matrix_mul integer_ring sl2_s sl2_t = sl2_s)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LID] THEN
      MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`; `y:mat2->bool`]
        SL2Z_COSET_S_SWAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[COMPLEX_RING `!a b:complex. a - b + b - a = Cx(&0)`];
      ALL_TAC] THEN
    X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`] FINITE_SL2Z_TORBIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SL2Z_CUSP_SUM_ADD] THEN
    SUBGOAL_THEN
     `sl2z_cusp_sum (sl2z_torbit y)
        (\y A. if A = sl2_s
               then (if y = xs then Cx(&1) else Cx(&0)) -
                    (if y = x then Cx(&1) else Cx(&0))
               else Cx(&0)) =
      (if xs IN sl2z_torbit y then Cx(&1) else Cx(&0)) -
      (if x IN sl2z_torbit y then Cx(&1) else Cx(&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[sl2z_cusp_sum] THEN
      SUBGOAL_THEN `~(ring_matrix_mul integer_ring sl2_s sl2_t = sl2_s)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_ADD_RID; GSYM COMPLEX_VEC_0] THEN
      ASM_SIMP_TAC[VSUM_SUB; VSUM_DELTA];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`; `xs:mat2->bool`]
      SL2Z_IN_CUSP_CLASS) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `y:mat2->bool`; `x:mat2->bool`]
      SL2Z_IN_CUSP_CLASS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:mat2->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_RING `!a b c:complex. (a - b) + (c - a) = c - b`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_cosets modular_group G /\ (P:(mat2->bool)->bool) x
        ==>
        P(right_coset modular_group x
          (ring_matrix_mul integer_ring sl2_s sl2_t))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `sl2z_torbit
         (right_coset modular_group x
          (ring_matrix_mul integer_ring sl2_s sl2_t))
             =
      sl2z_torbit (right_coset modular_group x sl2_s)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SL2Z_COSET_RMUL_MUL] THEN
      MATCH_MP_TAC SL2Z_TORBIT_RMUL_T THEN EXISTS_TAC `G:mat2->bool` THEN
      ASM_SIMP_TAC[SL2Z_COSETS_RMUL; MAT2_S_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:(mat2->bool)->bool) (right_coset modular_group x sl2_s)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "P" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:(mat2->bool)->bool) G` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN EXISTS_TAC `\(y:mat2->bool) (A:mat2). Cx(&0)` THEN
    REWRITE_TAC[sl2z_coset_relations; sl2z_cusp_sum; COMPLEX_ADD_LID;
                COMPLEX_SUB_REFL] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. sl2z_st_word l
        ==> !x. x IN group_cosets modular_group G /\ (P:(mat2->bool)->bool) x
                ==> P(right_coset modular_group x (mat2_listprod l))`
  ASSUME_TAC THENL
   [REWRITE_TAC[sl2z_st_word] THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ALL; MAT2_LISTPROD_CLAUSES; SL2Z_COSET_RMUL_ID] THENL
     [SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SL2Z_COSET_RMUL_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_COSETS_RMUL THEN ASM_SMT_TAC[MAT2_S_IN_SL2Z;
                                                      MAT2_ST_IN_SL2Z];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_COSETS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:mat2 list` STRIP_ASSUME_TAC o
    MATCH_MP SL2Z_ST_WORD_EXISTS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:mat2 list` o check
    (fun th -> is_forall(concl th) &&
               can (find_term ((=) `sl2z_st_word`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `G:mat2->bool`) THEN
  ASM_SIMP_TAC[SL2Z_COSET_SELF]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates on the solutions of the relations, and constant functions.    *)
(* ------------------------------------------------------------------------- *)

let SL2Z_RELATIONS_COORDS = prove
 (`!G (w:(mat2->bool)->mat2->complex) Ks Kr.
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        sl2z_coset_relations G w /\
        (!x. x IN group_cosets modular_group G /\
         ~(right_coset modular_group x sl2_s = x)
             ==> x IN Ks \/ right_coset modular_group x sl2_s IN Ks) /\
        (!x. x IN group_cosets modular_group G /\
         ~(right_coset modular_group x
           (ring_matrix_mul integer_ring sl2_s sl2_t)
           = x)
             ==> x IN Kr \/
                 right_coset modular_group x
                     (ring_matrix_mul integer_ring sl2_s sl2_t) IN Kr \/
                 right_coset modular_group
                     (right_coset modular_group x
                      (ring_matrix_mul integer_ring sl2_s sl2_t))
                   (ring_matrix_mul integer_ring sl2_s sl2_t) IN Kr) /\
        (!k. k IN Ks ==> w k sl2_s = Cx(&0)) /\
        (!k. k IN Kr
         ==> w k (ring_matrix_mul integer_ring sl2_s sl2_t) = Cx(&0) /\
                         w
                         (right_coset modular_group k
                          (ring_matrix_mul integer_ring sl2_s sl2_t))
                              (ring_matrix_mul integer_ring sl2_s sl2_t) =
                         Cx(&0))
        ==> !x. x IN group_cosets modular_group G
                ==> w x sl2_s = Cx(&0) /\
                    w x (ring_matrix_mul integer_ring sl2_s sl2_t) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sl2z_coset_relations] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") (CONJUNCTS_THEN2 (LABEL_TAC "ks")
   (CONJUNCTS_THEN2 (LABEL_TAC "kr") (CONJUNCTS_THEN2 (LABEL_TAC "ws")
    (LABEL_TAC "wr"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `xs = right_coset modular_group x sl2_s` THEN
  ABBREV_TAC `xr =
      right_coset modular_group x (ring_matrix_mul integer_ring sl2_s sl2_t)`
      THEN
  ABBREV_TAC `xrr =
      right_coset modular_group xr (ring_matrix_mul integer_ring sl2_s sl2_t)`
      THEN
  SUBGOAL_THEN
   `xs IN group_cosets modular_group G /\ xr IN group_cosets modular_group G /\
       xrr IN group_cosets modular_group G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xrr"; "xr"; "xs"] THEN
    ASM_SIMP_TAC[SL2Z_COSETS_RMUL; MAT2_S_IN_SL2Z; MAT2_ST_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset modular_group xs sl2_s = x /\
    right_coset modular_group xrr (ring_matrix_mul integer_ring sl2_s sl2_t) =
        x`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xrr"; "xr"; "xs"] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_S_S) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `x:mat2->bool`] SL2Z_COSET_ST_ST_ST) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `xs:mat2->bool = x` THENL
     [REMOVE_THEN "rel" (MP_TAC o SPEC `x:mat2->bool`) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REMOVE_THEN "ks" (MP_TAC o SPEC `x:mat2->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "rel" (MP_TAC o SPEC `xs:mat2->bool`) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `xr:mat2->bool = x` THENL
   [REMOVE_THEN "rel" (MP_TAC o SPEC `x:mat2->bool`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REMOVE_THEN "kr" (MP_TAC o SPEC `x:mat2->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [ASM_SIMP_TAC[];
    REMOVE_THEN "rel" (MP_TAC o SPEC `xr:mat2->bool`) THEN
    REMOVE_THEN "wr" (MP_TAC o SPEC `xr:mat2->bool`) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    REMOVE_THEN "wr" (MP_TAC o SPEC `xrr:mat2->bool`) THEN
    ASM_SIMP_TAC[]]);;

let SL2Z_COSETS_CONSTANT = prove
 (`!G (m:(mat2->bool)->A).
        G subgroup_of modular_group /\
        (!y. y IN group_cosets modular_group G
             ==> m (right_coset modular_group y sl2_s) = m y /\
                 m
                 (right_coset modular_group y
                  (ring_matrix_mul integer_ring sl2_s sl2_t)) = m y)
        ==> !y. y IN group_cosets modular_group G ==> m y = m G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  SUBGOAL_THEN
   `!l. sl2z_st_word l
        ==> !x. x IN group_cosets modular_group G
                ==> (m:(mat2->bool)->A)
                      (right_coset modular_group x (mat2_listprod l)) = m x`
  ASSUME_TAC THENL
   [REWRITE_TAC[sl2z_st_word] THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ALL; MAT2_LISTPROD_CLAUSES; SL2Z_COSET_RMUL_ID] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SL2Z_COSET_RMUL_MUL] THEN
    SUBGOAL_THEN `right_coset modular_group x h IN
        group_cosets modular_group G /\
                  (m:(mat2->bool)->A) (right_coset modular_group x h) = m x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SL2Z_COSETS_RMUL THEN
        ASM_SMT_TAC[MAT2_S_IN_SL2Z; MAT2_ST_IN_SL2Z];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `right_coset modular_group x h`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_COSETS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l:mat2 list` STRIP_ASSUME_TAC o
    MATCH_MP SL2Z_ST_WORD_EXISTS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:mat2 list` o check
    (fun th -> is_forall(concl th) &&
               can (find_term ((=) `sl2z_st_word`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `G:mat2->bool`) THEN
  ASM_SIMP_TAC[SL2Z_COSET_SELF]);;

let SL2Z_COORDINATE_SET_CARD = prove
 (`!Ks Kr.
        FINITE Ks /\ FINITE Kr /\
        (!x. x IN Kr
         ==>
         ~(right_coset modular_group x
           (ring_matrix_mul integer_ring sl2_s sl2_t)
           IN Kr))
        ==> FINITE(IMAGE (\k. k,sl2_s) Ks UNION
                   IMAGE (\k. k,ring_matrix_mul integer_ring sl2_s sl2_t) Kr
                       UNION
                   IMAGE
                       (\k. right_coset modular_group k
                        (ring_matrix_mul integer_ring sl2_s
                         sl2_t),ring_matrix_mul integer_ring sl2_s sl2_t) Kr)
                             /\
            CARD(IMAGE (\k. k,sl2_s) Ks UNION
                 IMAGE (\k. k,ring_matrix_mul integer_ring sl2_s sl2_t) Kr
                     UNION
                 IMAGE
                     (\k. right_coset modular_group k
                      (ring_matrix_mul integer_ring sl2_s
                       sl2_t),ring_matrix_mul integer_ring sl2_s sl2_t) Kr) =
            CARD Ks + 2 * CARD Kr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  SUBGOAL_THEN `~(ring_matrix_mul integer_ring sl2_s sl2_t = sl2_s)` ASSUME_TAC
  THENL
   [REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_IMAGE; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (\k. k,sl2_s) (Ks:(mat2->bool)->bool)) = CARD Ks /\
    CARD(IMAGE (\k. k,ring_matrix_mul integer_ring sl2_s sl2_t)
         (Kr:(mat2->bool)->bool)) = CARD Kr /\
    CARD(IMAGE
         (\k. right_coset modular_group k
          (ring_matrix_mul integer_ring sl2_s sl2_t),ring_matrix_mul
              integer_ring sl2_s sl2_t)
               (Kr:(mat2->bool)->bool)) = CARD Kr`
  (fun th -> REWRITE_TAC[th] THEN ARITH_TAC) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_SIMP_TAC[PAIR_EQ; SL2Z_COSET_RMUL_INJ; MAT2_ST_IN_SL2Z]);;
let SL2Z_PARABOLIC_HOMS_BOUND = prove
 (`!G (J:B->bool) (fhom:B->mat2->complex).
        G subgroup_of modular_group /\
            mat2_neg (ring_matrix_1 integer_ring) IN G /\
        FINITE(group_cosets modular_group G) /\ FINITE J /\
        (!j. j IN J ==> sl2z_parabolic_hom G (fhom j)) /\
        (!c. (!A. A IN G ==> vsum J (\j. c j * fhom j A) = Cx(&0))
             ==> !j. j IN J ==> c j = Cx(&0))
        ==> &(CARD J) <= &2 * sl2z_genus G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  MP_TAC(ISPECL
         [`group_cosets modular_group G`; `\x. right_coset modular_group x
          sl2_s`]
    INVOLUTION_CYCLE_REPS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SL2Z_COSETS_RMUL; MAT2_S_IN_SL2Z] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SL2Z_COSET_S_S THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ks:(mat2->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
         [`group_cosets modular_group G`; `\x. right_coset modular_group x
          (ring_matrix_mul integer_ring sl2_s sl2_t)`]
    ORDER3_CYCLE_REPS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SL2Z_COSETS_RMUL; MAT2_ST_IN_SL2Z] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SL2Z_COSET_ST_ST_ST THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Kr:(mat2->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `G:mat2->bool` SL2Z_CUSP_SEPARATING) THEN
  ASM_REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `zf:(mat2->bool)->(mat2->bool)->mat2->complex`) THEN
  ABBREV_TAC
   `rep = \cl:(mat2->bool)->bool.
            @y. y IN group_cosets modular_group G /\ sl2z_torbit y = cl` THEN
  SUBGOAL_THEN
   `!cl. cl IN sl2z_cusp_classes G
         ==> rep cl IN group_cosets modular_group G /\
             sl2z_torbit (rep cl) = cl`
  ASSUME_TAC THENL
   [REWRITE_TAC[sl2z_cusp_classes; IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "rep" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
ABBREV_TAC `Kc =
    IMAGE (\k. k,sl2_s) Ks UNION
        IMAGE (\k. k,ring_matrix_mul integer_ring sl2_s sl2_t) Kr UNION
                   IMAGE
                       (\k. right_coset modular_group k
                        (ring_matrix_mul integer_ring sl2_s
                         sl2_t),ring_matrix_mul integer_ring sl2_s sl2_t)
                         Kr` THEN
  MP_TAC(ISPECL [`Ks:(mat2->bool)->bool`; `Kr:(mat2->bool)->bool`]
    SL2Z_COORDINATE_SET_CARD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
MP_TAC(ISPECL
   [`Kc:((mat2->bool)#mat2)->bool`; `J:B->bool`; `group_cosets modular_group G
    DELETE G`;
    `sl2z_cusp_classes G DELETE sl2z_torbit G`;
    `\(j:B) (p:(mat2->bool)#mat2).
        sl2z_cocycle G ((fhom:B->mat2->complex) j) (FST p) (SND p)`;
    `\(x:mat2->bool) (p:(mat2->bool)#mat2).
        (if FST p = x then Cx(&1) else Cx(&0)) -
        (if right_coset modular_group (FST p) (SND p) = x
         then Cx(&1) else Cx(&0))`;
    `\(cl:(mat2->bool)->bool) (p:(mat2->bool)#mat2).
        (zf:(mat2->bool)->(mat2->bool)->mat2->complex) (rep cl)
          (FST p) (SND p)`]
   FAMILY3_CARD_LE) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_SIMP_TAC[FINITE_DELETE];
    ASM_SIMP_TAC[FINITE_DELETE; FINITE_SL2Z_CUSP_CLASSES]; ALL_TAC] THEN
MAP_EVERY X_GEN_TAC [`a:B->complex`; `b:(mat2->bool)->complex`;
                       `c:((mat2->bool)->bool)->complex`] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
ABBREV_TAC
   `W = \y A. vsum J (\j. (a:B->complex) j *
                         sl2z_cocycle G ((fhom:B->mat2->complex) j) y A) +
              vsum (group_cosets modular_group G DELETE G)
                (\x. (b:(mat2->bool)->complex) x *
                     ((if y = x then Cx(&1) else Cx(&0)) -
                      (if right_coset modular_group y A = x
                       then Cx(&1) else Cx(&0)))) +
              vsum (sl2z_cusp_classes G DELETE sl2z_torbit G)
                (\cl. (c:((mat2->bool)->bool)->complex) cl *
                      (zf:(mat2->bool)->(mat2->bool)->mat2->complex)
                        (rep cl) y A)` THEN
SUBGOAL_THEN
   `!y A. (y,A) IN Kc ==> (W:(mat2->bool)->mat2->complex) y A = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "W" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(y:mat2->bool),(A:mat2)` o check
     (fun th -> is_forall(concl th) &&
                can (find_term ((=) `Kc:((mat2->bool)#mat2)->bool`))
                    (concl th))) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
SUBGOAL_THEN `sl2z_coset_relations G (W:(mat2->bool)->mat2->complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:mat2->bool`; `J:B->bool`; `a:B->complex`;
                   `\(j:B) y A.
                      sl2z_cocycle G ((fhom:B->mat2->complex) j) y A`]
      SL2Z_RELATIONS_VSUM) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `group_cosets modular_group G DELETE G`;
                   `b:(mat2->bool)->complex`;
                   `\(x:mat2->bool) (y:mat2->bool) (A:mat2).
                      (if y = x then Cx(&1) else Cx(&0)) -
                      (if right_coset modular_group y A = x
                       then Cx(&1) else Cx(&0))`]
      SL2Z_RELATIONS_VSUM) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `sl2z_cusp_classes G DELETE sl2z_torbit G`;
                   `c:((mat2->bool)->bool)->complex`;
                   `\(cl:(mat2->bool)->bool).
                      (zf:(mat2->bool)->(mat2->bool)->mat2->complex)
                        (rep cl)`]
      SL2Z_RELATIONS_VSUM) THEN
    ASM_SIMP_TAC[FINITE_DELETE; FINITE_SL2Z_CUSP_CLASSES] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN ASM_SMT_TAC[]; DISCH_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:mat2->bool`;
                     `\y:mat2->bool. if y = x then Cx(&1) else Cx(&0)`]
        SL2Z_COBOUNDARY_RELATIONS) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ETA_AX];
      DISCH_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:B` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC SL2Z_COCYCLE_RELATIONS THEN
      ASM_SMT_TAC[sl2z_parabolic_hom];
      DISCH_TAC] THEN
    EXPAND_TAC "W" THEN
    REPEAT(MATCH_MP_TAC SL2Z_RELATIONS_ADD THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
MP_TAC(ISPECL [`G:mat2->bool`; `W:(mat2->bool)->mat2->complex`;
                 `Ks:(mat2->bool)->bool`; `Kr:(mat2->bool)->bool`]
    SL2Z_RELATIONS_COORDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "Kc" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    DISCH_TAC] THEN
SUBGOAL_THEN
   `!cl0. cl0 IN sl2z_cusp_classes G DELETE sl2z_torbit G
          ==> (c:((mat2->bool)->bool)->complex) cl0 = Cx(&0)`
  ASSUME_TAC THENL
 [X_GEN_TAC `cl0:(mat2->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC `cl0:(mat2->bool)->bool` (ASSUME
     `!cl. cl IN sl2z_cusp_classes G
           ==> (rep:((mat2->bool)->bool)->mat2->bool) cl IN
               group_cosets modular_group G /\
               sl2z_torbit (rep cl) = cl`)) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `y0 = (rep:((mat2->bool)->bool)->mat2->bool) cl0` THEN
    SUBGOAL_THEN
     `FINITE(sl2z_torbit y0) /\
         sl2z_torbit y0 SUBSET group_cosets modular_group G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SL2Z_TORBIT; SL2Z_TORBIT_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `sl2z_cusp_sum (sl2z_torbit y0) (W:(mat2->bool)->mat2->complex) =
      Cx(&0)`
    MP_TAC THENL
     [REWRITE_TAC[sl2z_cusp_sum; GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `u:mat2->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `u IN group_cosets modular_group G /\
        right_coset modular_group u sl2_s IN group_cosets modular_group G`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; SL2Z_COSETS_RMUL; MAT2_S_IN_SL2Z]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_ADD_LID];
      ALL_TAC] THEN
EXPAND_TAC "W" THEN
    MP_TAC(ISPECL
     [`sl2z_torbit y0`;
      `\y A. vsum J (\j. (a:B->complex) j *
                         sl2z_cocycle G ((fhom:B->mat2->complex) j) y A)`;
      `\y A. vsum (group_cosets modular_group G DELETE G)
                (\x. (b:(mat2->bool)->complex) x *
                     ((if y = x then Cx(&1) else Cx(&0)) -
                      (if right_coset modular_group y A = x
                       then Cx(&1) else Cx(&0)))) +
             vsum (sl2z_cusp_classes G DELETE sl2z_torbit G)
                (\cl. (c:((mat2->bool)->bool)->complex) cl *
                      (zf:(mat2->bool)->(mat2->bool)->mat2->complex)
                        (rep cl) y A)`] SL2Z_CUSP_SUM_ADD) THEN
    MP_TAC(ISPECL
     [`sl2z_torbit y0`;
      `\y A. vsum (group_cosets modular_group G DELETE G)
                (\x. (b:(mat2->bool)->complex) x *
                     ((if y = x then Cx(&1) else Cx(&0)) -
                      (if right_coset modular_group y A = x
                       then Cx(&1) else Cx(&0))))`;
      `\y A. vsum (sl2z_cusp_classes G DELETE sl2z_torbit G)
                (\cl. (c:((mat2->bool)->bool)->complex) cl *
                      (zf:(mat2->bool)->(mat2->bool)->mat2->complex)
                        (rep cl) y A)`] SL2Z_CUSP_SUM_ADD) THEN
    REWRITE_TAC[ASSUME `FINITE(sl2z_torbit y0)`] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
SUBGOAL_THEN
   `sl2z_cusp_sum (sl2z_torbit y0)
     (\y A. vsum J (\j. (a:B->complex) j *
                        sl2z_cocycle G ((fhom:B->mat2->complex) j) y A)) =
    Cx(&0)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`sl2z_torbit y0`; `J:B->bool`; `a:B->complex`;
                   `\(j:B) y A.
                      sl2z_cocycle G ((fhom:B->mat2->complex) j) y A`]
      SL2Z_CUSP_SUM_LINEAR) THEN
    REWRITE_TAC[ETA_AX; ASSUME `FINITE(sl2z_torbit y0)`;
                ASSUME `FINITE(J:B->bool)`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `(fhom:B->mat2->complex) j`;
                   `y0:mat2->bool`]
      SL2Z_CUSP_SUM_PARABOLIC) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
SUBGOAL_THEN
   `sl2z_cusp_sum (sl2z_torbit y0)
     (\y A. vsum (group_cosets modular_group G DELETE G)
             (\x. (b:(mat2->bool)->complex) x *
                  ((if y = x then Cx(&1) else Cx(&0)) -
                   (if right_coset modular_group y A = x
                    then Cx(&1) else Cx(&0))))) =
    Cx(&0)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`sl2z_torbit y0`; `group_cosets modular_group G DELETE G`;
                   `b:(mat2->bool)->complex`;
                   `\(x:mat2->bool) (y:mat2->bool) (A:mat2).
                      (if y = x then Cx(&1) else Cx(&0)) -
                      (if right_coset modular_group y A = x
                       then Cx(&1) else Cx(&0))`]
      SL2Z_CUSP_SUM_LINEAR) THEN
    ASM_SIMP_TAC[FINITE_DELETE] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL [`G:mat2->bool`;
                   `\(y:mat2->bool) (A:mat2).
                      (if y = x then Cx(&1) else Cx(&0)) -
                      (if right_coset modular_group y A = x
                       then Cx(&1) else Cx(&0))`;
                   `\y:mat2->bool. if y = x then Cx(&1) else Cx(&0)`;
                   `y0:mat2->bool`] SL2Z_CUSP_SUM_COBOUNDARY) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
MP_TAC(ISPECL [`sl2z_torbit y0`; `sl2z_cusp_classes G DELETE sl2z_torbit G`;
                 `c:((mat2->bool)->bool)->complex`;
                 `\cl:(mat2->bool)->bool.
                    (zf:(mat2->bool)->(mat2->bool)->mat2->complex) (rep cl)`]
    SL2Z_CUSP_SUM_LINEAR) THEN
  SIMP_TAC[FINITE_DELETE; FINITE_SL2Z_CUSP_CLASSES; ETA_AX;
           ASSUME `FINITE(group_cosets modular_group G)`;
           ASSUME `FINITE(sl2z_torbit y0)`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID] THEN
  SUBGOAL_THEN
   `vsum (sl2z_cusp_classes G DELETE sl2z_torbit G)
      (\cl. (c:((mat2->bool)->bool)->complex) cl *
            sl2z_cusp_sum (sl2z_torbit y0)
              ((zf:(mat2->bool)->(mat2->bool)->mat2->complex) (rep cl))) =
    vsum (sl2z_cusp_classes G DELETE sl2z_torbit G)
      (\cl. if cl = cl0 then c cl0 else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `cl:(mat2->bool)->bool` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `cl:(mat2->bool)->bool` (ASSUME
     `!cl. cl IN sl2z_cusp_classes G
           ==> (rep:((mat2->bool)->bool)->mat2->bool) cl IN
               group_cosets modular_group G /\
               sl2z_torbit (rep cl) = cl`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(rep:((mat2->bool)->bool)->mat2->bool) cl` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=)
                         `zf:(mat2->bool)->(mat2->bool)->mat2->complex`))
                           (concl th))) THEN
    REWRITE_TAC[ASSUME
     `(rep:((mat2->bool)->bool)->mat2->bool) cl IN
         group_cosets modular_group G`] THEN
    DISCH_THEN(MP_TAC o SPEC `y0:mat2->bool` o CONJUNCT2) THEN
    REWRITE_TAC[ASSUME `(y0:mat2->bool) IN group_cosets modular_group G`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ASSUME `sl2z_torbit y0 = cl0`;
                ASSUME `sl2z_torbit
                         ((rep:((mat2->bool)->bool)->mat2->bool) cl) =
                         cl`] THEN
    SUBGOAL_THEN `~(cl0 = sl2z_torbit G)` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `cl0 IN sl2z_cusp_classes G DELETE sl2z_torbit G` THEN
      REWRITE_TAC[IN_DELETE] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `cl:(mat2->bool)->bool = cl0` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_DELTA] THEN ASM_REWRITE_TAC[];
  ALL_TAC] THEN
SUBGOAL_THEN
   `!y A. y IN group_cosets modular_group G /\
       (A = sl2_s \/ A = ring_matrix_mul integer_ring sl2_s sl2_t)
          ==> vsum J (\j. (a:B->complex) j *
                          sl2z_cocycle G ((fhom:B->mat2->complex) j) y A) +
              vsum (group_cosets modular_group G DELETE G)
                (\x. (b:(mat2->bool)->complex) x *
                     ((if y = x then Cx(&1) else Cx(&0)) -
                      (if right_coset modular_group y A = x
                       then Cx(&1) else Cx(&0)))) = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(SPEC `y:mat2->bool` (ASSUME
     `!x. x IN group_cosets modular_group G
          ==> (W:(mat2->bool)->mat2->complex) x sl2_s = Cx(&0) /\
              W x (ring_matrix_mul integer_ring sl2_s sl2_t) = Cx(&0)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[] THEN
    (SUBGOAL_THEN
      `!A. vsum (sl2z_cusp_classes G DELETE sl2z_torbit G)
             (\cl. (c:((mat2->bool)->bool)->complex) cl *
                   (zf:(mat2->bool)->(mat2->bool)->mat2->complex)
                     (rep cl) y A) =
           Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THENL
      [GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
       MATCH_MP_TAC VSUM_EQ_0 THEN REPEAT STRIP_TAC THEN
       ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
       FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
       SIMP_TAC[]]);
    ALL_TAC] THEN
SUBGOAL_THEN `!j. j IN J ==> (a:B->complex) j = Cx(&0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check
     (fun th -> is_forall(concl th) &&
                is_imp(snd(dest_forall(concl th))) &&
                can (find_term ((=) `G:mat2->bool`)) (concl th) &&
                can (find_term ((=) `J:B->bool`)) (concl th) &&
                not (can (find_term ((=) `W:(mat2->bool)->mat2->complex`))
                       (concl th)))) THEN
    MP_TAC(ISPECL
     [`G:mat2->bool`;
      `\A. vsum J (\j. (a:B->complex) j * (fhom:B->mat2->complex) j A)`;
      `\y:mat2->bool. --(vsum (group_cosets modular_group G DELETE G)
                           (\x. (b:(mat2->bool)->complex) x *
                                (if y = x then Cx(&1) else Cx(&0))))`]
      SL2Z_COCYCLE_COBOUNDARY_ZERO) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM VSUM_ADD; GSYM COMPLEX_ADD_LDISTRIB] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[sl2z_parabolic_hom];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[sl2z_cocycle] THEN
    REWRITE_TAC[GSYM sl2z_cocycle] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:mat2->bool`; `A:mat2`] o check
      (fun th -> is_forall(concl th) &&
                 can (find_term ((=) `b:(mat2->bool)->complex`))
                     (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_DELETE; COMPLEX_SUB_LDISTRIB; VSUM_SUB] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
SUBGOAL_THEN
   `!y. vsum (group_cosets modular_group G DELETE G)
          (\x. (b:(mat2->bool)->complex) x *
               (if y = x then Cx(&1) else Cx(&0))) =
        if y IN group_cosets modular_group G DELETE G then b y else Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (group_cosets modular_group G DELETE G)
        (\x. if x = y then (b:(mat2->bool)->complex) y else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `x:mat2->bool = y` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[VSUM_DELTA; COMPLEX_VEC_0]];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!y A. vsum J (\j. (a:B->complex) j *
                      sl2z_cocycle G ((fhom:B->mat2->complex) j) y A) = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!y. y IN group_cosets modular_group G
        ==> (\y. if y IN group_cosets modular_group G DELETE G
                 then (b:(mat2->bool)->complex) y else Cx(&0)) y =
            (\y. if y IN
             group_cosets modular_group G DELETE G then b y else Cx(&0)) G`
  MP_TAC THENL
   [MATCH_MP_TAC SL2Z_COSETS_CONSTANT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM((fun th ->
      MP_TAC(SPECL [`y:mat2->bool`; `sl2_s`] th) THEN
      MP_TAC(SPECL [`y:mat2->bool`; `ring_matrix_mul integer_ring sl2_s sl2_t`]
             th)) o check
       (fun th -> is_forall(concl th) &&
                  can (find_term ((=) `b:(mat2->bool)->complex`)) (concl th) &&
                  can (find_term ((=) `fhom:B->mat2->complex`)) (concl th)))
    THEN
    REWRITE_TAC[ASSUME `(y:mat2->bool) IN group_cosets modular_group G`;
                ASSUME `!y A. vsum J (\j. (a:B->complex) j *
                         sl2z_cocycle G ((fhom:B->mat2->complex) j) y A) =
                         Cx(&0)`;
                COMPLEX_ADD_LID] THEN
    SIMP_TAC[COMPLEX_SUB_LDISTRIB; VSUM_SUB; FINITE_DELETE;
             ASSUME `FINITE(group_cosets modular_group G)`] THEN
    REWRITE_TAC[ASSUME
     `!y. vsum (group_cosets modular_group G DELETE G)
            (\x. (b:(mat2->bool)->complex) x *
                 (if y = x then Cx(&1) else Cx(&0))) =
          if y IN group_cosets modular_group G DELETE G then b y else Cx(&0)`]
          THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN MESON_TAC[];
    ALL_TAC] THEN
REWRITE_TAC[IN_DELETE] THEN DISCH_TAC THEN ASM_REWRITE_TAC[GSYM IN_DELETE] THEN
  X_GEN_TAC `x:mat2->bool` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:mat2->bool` o check
    (fun th -> is_forall(concl th) &&
               can (find_term ((=) `b:(mat2->bool)->complex`)) (concl th) &&
               is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[];
   ALL_TAC] THEN
ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
SUBGOAL_THEN `G IN group_cosets modular_group G /\
    sl2z_torbit G IN sl2z_cusp_classes G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SL2Z_COSET_SELF] THEN REWRITE_TAC[sl2z_cusp_classes] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[SL2Z_COSET_SELF];
    ALL_TAC] THEN
MP_TAC(ISPECL [`G:mat2->bool`; `group_cosets modular_group G`] CARD_DELETE)
THEN
  MP_TAC(ISPECL [`sl2z_torbit G`; `sl2z_cusp_classes G`] CARD_DELETE) THEN
  ASM_SIMP_TAC[FINITE_SL2Z_CUSP_CLASSES] THEN REPEAT DISCH_TAC THEN
SUBGOAL_THEN `~(CARD(group_cosets modular_group G) = 0) /\
    ~(CARD(sl2z_cusp_classes G) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_SL2Z_CUSP_CLASSES] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
REWRITE_TAC[sl2z_genus; sl2z_elliptic2_cosets; sl2z_elliptic3_cosets] THEN
SUBGOAL_THEN
   `CARD(group_cosets modular_group G DELETE G) + 1 =
       CARD(group_cosets modular_group G) /\
    CARD(sl2z_cusp_classes G DELETE sl2z_torbit G) + 1 =
    CARD(sl2z_cusp_classes G)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
UNDISCH_TAC
   `CARD(J:B->bool) + CARD(group_cosets modular_group G DELETE G) +
    CARD(sl2z_cusp_classes G DELETE sl2z_torbit G) <=
    CARD(Ks:(mat2->bool)->bool) + 2 * CARD(Kr:(mat2->bool)->bool)` THEN
  UNDISCH_TAC `CARD(group_cosets modular_group G DELETE G) + 1 =
      CARD(group_cosets modular_group G)` THEN
  UNDISCH_TAC
   `CARD(sl2z_cusp_classes G DELETE sl2z_torbit G) + 1 =
    CARD(sl2z_cusp_classes G)` THEN
  UNDISCH_TAC
   `CARD(group_cosets modular_group G) =
    CARD
        {x | x IN group_cosets modular_group G /\
         right_coset modular_group x sl2_s = x} +
    2 * CARD(Ks:(mat2->bool)->bool)` THEN
  UNDISCH_TAC
   `CARD(group_cosets modular_group G) =
    CARD
        {x | x IN group_cosets modular_group G /\
         right_coset modular_group x (ring_matrix_mul integer_ring sl2_s sl2_t)
             =
             x} +
    3 * CARD(Kr:(mat2->bool)->bool)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  MAP_EVERY ABBREV_TAC
   [`f2 = CARD {x | x IN group_cosets modular_group G /\
                    right_coset modular_group x sl2_s = x}`;
    `f3 = CARD {x | x IN group_cosets modular_group G /\
                    right_coset modular_group x
                        (ring_matrix_mul integer_ring sl2_s sl2_t) = x}`;
    `mu = CARD(group_cosets modular_group G)`; `cc =
        CARD(sl2z_cusp_classes G)`;
    `d1 = CARD(group_cosets modular_group G DELETE G)`;
    `d2 = CARD(sl2z_cusp_classes G DELETE sl2z_torbit G)`] THEN
  REAL_ARITH_TAC);;
the_interface := mf_parhoms_saved_interface;;
