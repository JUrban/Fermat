(* ========================================================================= *)
(* Lemmas on quotient groups, cosets and transversals that the proofs of     *)
(* this repository use beside Library/grouptheory.ml.                        *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;

let GROUP_MONOMORPHISM_KERNEL_CYCLIC = prove
 (`!(Q:X group) (P:W group) (B:Y group) (R:Z group) f g u n.
        group_monomorphism (Q,B) f /\ group_homomorphism (B,R) g /\
        group_image (Q,B) f = group_kernel (B,R) g /\
        Q isomorphic_group P /\
        FINITE(group_carrier P) /\ CARD(group_carrier P) <= n /\
        u IN group_carrier B /\ group_element_order B u = n /\ ~(n = 0) /\
        g u = group_id R
        ==> group_carrier P HAS_SIZE n /\ cyclic_group P /\
            group_kernel (B,R) g = group_carrier(subgroup_generated B {u})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(Q:X group)) /\
    CARD(group_carrier Q) = CARD(group_carrier(P:W group))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_FINITE_CONG; CARD_EQ_CARD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated B {u:Y}) SUBSET
    group_kernel (B,R:Z group) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL; SING_SUBSET] THEN
    ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_kernel (B,R:Z group) (g:Y->Z)) /\
    CARD(group_kernel (B,R) g) = CARD(group_carrier(Q:X group))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (free_in `f:X->Y` o concl)) THEN
    REWRITE_TAC[group_image] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[group_monomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(subgroup_generated B {u:Y})) = n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:Y group`; `u:Y`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`group_carrier(subgroup_generated B {u:Y})`;
                 `group_kernel (B,R:Z group) (g:Y->Z)`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(group_carrier(P:W group)) = n` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (B,R:Z group) (g:Y->Z) =
    group_carrier(subgroup_generated B {u:Y})`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  MP_TAC(ISPECL [`f:X->Y`; `Q:X group`; `B:Y group`]
    GROUP_ISOMORPHISM_ONTO_IMAGE) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(P:W group) isomorphic_group subgroup_generated B {u:Y}`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL [`P:W group`; `Q:X group`;
                         `subgroup_generated B {u:Y}`]
                ISOMORPHIC_GROUP_TRANS) THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `f:X->Y` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
  REWRITE_TAC[CYCLIC_GROUP_GENERATED]);;

let QUOTIENT_GROUP_INTEGER_DIVIDES_HAS_SIZE = prove
 (`!(G:A group) (v:A->int) (f:num).
        group_homomorphism(G,integer_group) v /\
        (?z. z IN group_carrier G /\ v z = &1) /\ ~(f = 0)
        ==> group_carrier
             (quotient_group G {x | x IN group_carrier G /\ &f divides v x})
            HAS_SIZE f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism(G,integer_mod_group f) (\x:A. (v:A->int) x rem &f)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,integer_group) (v:A->int)` THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP] THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT;
                   LE_1];
      ASM_SIMP_TAC[INT_ADD_REM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel(G,integer_mod_group f) (\x:A. (v:A->int) x rem &f) =
    {x | x IN group_carrier G /\ &f divides v x}`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[group_kernel; INTEGER_MOD_GROUP; INT_REM_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
  SUBGOAL_THEN
   `group_image(G,integer_mod_group f) (\x:A. (v:A->int) x rem &f) =
    group_carrier(integer_mod_group f)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(G,integer_mod_group f) (\x:A. (v:A->int) x rem &f)`
      THEN SIMP_TAC[GROUP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN
    EXISTS_TAC `group_pow G (z:A) (num_of_int m)` THEN
    ASM_SIMP_TAC[GROUP_POW] THEN
    MP_TAC(ISPECL [`G:A group`; `integer_group`; `v:A->int`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_POW_INTEGER_GROUP; INT_OF_NUM_OF_INT; INT_MUL_RID] THEN
    DISCH_THEN(K ALL_TAC) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_GROUP; ORDER_INTEGER_MOD_GROUP]);;

let HAS_SIZE_GROUP_COSETS_TRANSVERSAL = prove
 (`!G (h:A->bool) (r:num->A) N.
     h subgroup_of G /\
     (!k. k < N ==> r k IN group_carrier G) /\
     (!x. x IN group_carrier G ==> ?k. k < N /\ group_div G x (r k) IN h) /\
     (!j k. j < N /\ k < N /\ group_div G (r j) (r k) IN h ==> j = k)
     ==> group_cosets G h HAS_SIZE N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r")
    (CONJUNCTS_THEN2 (LABEL_TAC "s") (LABEL_TAC "i")))) THEN
  SUBGOAL_THEN `group_cosets (G:A group) (h:A->bool) =
    IMAGE (\k. right_coset G h ((r:num->A) k)) {k:num | k < N}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_GROUP_COSETS; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "s" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(r:num->A) k IN group_carrier (G:A group)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RIGHT_COSET_EQ]];
      DISCH_THEN(X_CHOOSE_THEN `k:num`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      EXISTS_TAC `(r:num->A) k` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD {k:num | k < N}` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT]] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LT;
    IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
  USE_THEN "i" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `(r:num->A) j`; `(r:num->A) k`]
    RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[]);;

let QUOTIENT_GROUP_SELECT_CLASS = prove
 (`!G n (v:A).
        n normal_subgroup_of G /\ v IN group_carrier G
        ==> (@y. y IN group_carrier(quotient_group G n) /\ v IN y) =
            right_coset G n v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `y:A->bool` THEN
  SUBGOAL_THEN `(n:A->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[normal_subgroup_of]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; group_cosets; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `z:A`; `v:A`]
      RIGHT_COSETS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `v:A` THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF] THEN
    EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[]]);;

let GROUP_RIGHT_COSETS_SETMUL = prove
 (`!G h k:A->bool.
        h subgroup_of G /\ k subgroup_of G
        ==> {right_coset G h x | x | x IN group_setmul G h k} =
            {right_coset G h x | x | x IN k}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; group_setmul] THEN
  X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:A`; `b:A`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_LID THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]]);;
