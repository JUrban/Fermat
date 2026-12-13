(* ========================================================================= *)
(* A cusp form y on Gamma1(M), for a prime p not dividing M, whose slash     *)
(* by diag(p,1) is again invariant under Gamma1(M), vanishes on the upper    *)
(* half plane. Route: the norm N(y) over representatives of Gamma1(M) in     *)
(* Gamma0(M) with p dividing b is a cusp form on Gamma0(M); its slash by     *)
(* diag(p,1) is the norm of y|diag(p,1) over the conjugated representatives  *)
(* [a, b/p; p c, d], hence Gamma0(M)-invariant; so N(y) is invariant under   *)
(* every translation by 1/p^j (mf_primperiod.ml) and vanishes, and N(y) = 0  *)
(* forces y = 0 (mf_g0ptrace.ml). The helpers are local lets of the theorem. *)
(* ========================================================================= *)

needs "FLT/mf_g0ptrace.ml";;
needs "FLT/mf_primperiod.ml";;

(* ------------------------------------------------------------------------- *)
(* CUSP_FORM_GAMMA1_HECKE_DIAG_INVARIANT_ZERO: y = 0 is vanishing on the     *)
(* upper half plane; the diagonal matrix diag(p,1) is the HOL term ring_mat2 *)
(* (&p) (&0) (&0) (&1).                                                      *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_GAMMA1_HECKE_DIAG_INVARIANT_ZERO = prove
 (`!M p k (y:complex->complex).
     ~(M = 0) /\ prime p /\ ~(p divides M) /\
         cusp_form k (congruence_subgroup_1 M) y /\
     (!A z. A IN congruence_subgroup_1 M /\ z IN upper_halfplane
            ==> modular_slash (&k) A
                (modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1)) y) z =
                modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1)) y z)
     ==> !z. z IN upper_halfplane ==> y z = Cx(&0)`,
  let G1H_REPS_ONE = prove
   (`!M p (u:int).
          prime p /\ ~(p divides M) /\ coprime(u,&M)
          ==> ?x. x IN congruence_subgroup_0 M /\ (&p:int) divides x$1$2 /\
                  (x$2$2 == u) (mod &M)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(&p:int,&M)` MP_TAC THENL
     [ASM_MESON_TAC[num_coprime; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `!a b:int. coprime(a,b) ==> ?x y. x * a + y * b = &1`)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(u + y * &M * (&1 - u):int,&p * &M)` MP_TAC THENL
     [REWRITE_TAC[INT_COPRIME_RMUL] THEN CONJ_TAC THENL
       [UNDISCH_TAC `x * &p + y * &M = (&1:int)` THEN
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `coprime(u:int,&M)` THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `!a b:int. coprime(a,b) ==> ?x y. x * a + y * b = &1`)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `e:int`] THEN DISCH_TAC THEN
    EXISTS_TAC `(ring_mat2 a (&p * --e) (&M) (u + y * &M * (&1 - u)):mat2)`
    THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `a * (u + y * &M * (&1 - u)) + e * (&p * &M) = (&1:int)` THEN
      CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE]) in
  let G1H_DCONG = prove
   (`!M x y. x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M /\
             ring_matrix_mul integer_ring x (mat2_adj y) IN
                 congruence_subgroup_1 M
             ==> (x$2$2 == y$2$2) (mod &M)`,
    GEN_TAC THEN REPEAT(GEN_REWRITE_TAC I [FORALL_UNWIND_THM2] ORELSE
      (X_GEN_TAC `x:mat2` THEN
          STRUCT_CASES_TAC(ISPEC `x:mat2` (cases "mat2"))) ORELSE
      (X_GEN_TAC `y:mat2` THEN
          STRUCT_CASES_TAC(ISPEC `y:mat2` (cases "mat2")))) THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_MUL_MAT2;
                mat2_adj;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
    CONV_TAC INTEGER_RULE) in
  let G1H_REPS = prove
   (`!M p. ~(M = 0) /\ prime p /\ ~(p divides M)
           ==> ?s. FINITE s /\ s SUBSET congruence_subgroup_0 M /\
                   (!h. h IN congruence_subgroup_0 M
                        ==> ?x. x IN s /\
                            ring_matrix_mul integer_ring h (mat2_adj x) IN
                                congruence_subgroup_1 M) /\
                   (!x y. x IN s /\ y IN s /\
                          ring_matrix_mul integer_ring x (mat2_adj y) IN
                              congruence_subgroup_1 M ==> x = y) /\
                   (!x. x IN s ==> (&p:int) divides x$1$2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?r:num->mat2. !u:num. coprime(&u:int,&M)
              ==> r u IN congruence_subgroup_0 M /\
                  (&p:int) divides (r u)$1$2 /\
                  ((r u)$2$2 == &u) (mod &M)`
    (X_CHOOSE_THEN `r:num->mat2` (LABEL_TAC "R")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC G1H_REPS_ONE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `IMAGE (r:num->mat2) {u | u < M /\ coprime(&u:int,&M)}` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXISTS_IN_IMAGE; IMP_CONJ;
                RIGHT_FORALL_IMP_THM; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{u:num | u < M}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_MESON_TAC[];
      X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `coprime((h:mat2)$2$2,&M)` ASSUME_TAC THENL
       [UNDISCH_TAC `h IN congruence_subgroup_0 M` THEN
        STRUCT_CASES_TAC(ISPEC `h:mat2` (cases "mat2")) THEN
        REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                    IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT]
                    THEN
        CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(h:mat2)$2$2`; `&M:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (MP_TAC o MATCH_MP (INTEGER_RULE
         `!d q r m:int. d = q * m + r
                        ==> (coprime(d,m) ==> coprime(r,m)) /\
                            (r == d) (mod m)`))
       STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
      SUBGOAL_THEN `&(num_of_int((h:mat2)$2$2 rem &M)) = h$2$2 rem &M`
      ASSUME_TAC THENL [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
      EXISTS_TAC `num_of_int((h:mat2)$2$2 rem &M)` THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      USE_THEN "R" (MP_TAC o SPEC `num_of_int((h:mat2)$2$2 rem &M)`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC] THEN
      MATCH_MP_TAC GAMMA0_MUL_ADJ_GAMMA1 THEN ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (term_match [] `(x:int == y) (mod n)`) (concl th)))) THEN
      CONV_TAC INTEGER_RULE;
      X_GEN_TAC `u:num` THEN REPEAT DISCH_TAC THEN
      X_GEN_TAC `v:num` THEN REPEAT DISCH_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&M:int` THEN
      CONJ_TAC THENL
       [MP_TAC(SPEC `u:num` INT_POS) THEN MP_TAC(SPEC `v:num` INT_POS) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT]) THEN
        ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "R" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `coprime(&u:int,&M)`)) THEN
        MP_TAC(MATCH_MP th (ASSUME `coprime(&v:int,&M)`))) THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`M:num`; `(r:num->mat2) u`; `(r:num->mat2) v`]
        G1H_DCONG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (term_match [] `(x:int == y) (mod n)`) (concl th)))) THEN
      CONV_TAC INTEGER_RULE;
      ASM_MESON_TAC[]]) in
  let G1H_CONJ = prove
   (`!M p s (E:mat2->int) cj.
       ~(p = 0) /\ s SUBSET congruence_subgroup_0 M /\
       (!x. x IN s ==> x$1$2 = &p * E x) /\
       (!x. cj x = (ring_mat2 (x$1$1) (E x) (&p * x$2$1) (x$2$2):mat2)) /\
       (!h. h IN congruence_subgroup_0 M ==> ?x. x IN s /\
           ring_matrix_mul integer_ring h (mat2_adj x) IN
               congruence_subgroup_1 M) /\
       (!x y. x IN s /\ y IN s /\
        ring_matrix_mul integer_ring x (mat2_adj y) IN congruence_subgroup_1 M
            ==> x = y)
       ==> (!x. x IN s
                ==> ring_matrix_mul integer_ring x
                    (ring_mat2 (&p) (&0) (&0) (&1):mat2) =
                    ring_matrix_mul integer_ring
                        (ring_mat2 (&p) (&0) (&0) (&1):mat2) (cj x)) /\
           (!x y. x IN s /\ y IN s /\ cj x = cj y ==> x = y) /\
           IMAGE cj s SUBSET congruence_subgroup_0 M /\
           (!h. h IN congruence_subgroup_0 M
                ==> ?x. x IN IMAGE cj s /\
                    ring_matrix_mul integer_ring h (mat2_adj x) IN
                        congruence_subgroup_1 M) /\
           (!x y. x IN IMAGE cj s /\ y IN IMAGE cj s /\
                  ring_matrix_mul integer_ring x (mat2_adj y) IN
                      congruence_subgroup_1 M ==> x = y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN s
          ==> cj x IN congruence_subgroup_0 M /\ (cj x)$2$2 = x$2$2 /\
              ring_matrix_mul integer_ring x
                  (ring_mat2 (&p) (&0) (&0) (&1):mat2) =
              ring_matrix_mul integer_ring (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                  (cj x)`
    (LABEL_TAC "C") THENL
     [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN congruence_subgroup_0 M /\
          x$1$2 = &p * E x` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`(E:mat2->int) x`,`e:int`) THEN GEN_TAC THEN
      STRUCT_CASES_TAC(ISPEC `x:mat2` (cases "mat2")) THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                  IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2;
                  INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT;
                  injectivity "mat2"] THEN
      DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MP_TAC th) THEN
      TRY(CONV_TAC INT_RING) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:mat2. x IN s /\ y IN s /\ (cj:mat2->mat2) x = cj y ==> x = y`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `x$1$2 = &p * (E:mat2->int) x /\
          y$1$2 = &p * E y` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(cj:mat2->mat2) x = cj y` THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`(E:mat2->int) x`,`e:int`) THEN
      SPEC_TAC(`(E:mat2->int) y`,`e':int`) THEN REPEAT GEN_TAC THEN
      STRUCT_CASES_TAC(ISPEC `x:mat2` (cases "mat2")) THEN
      STRUCT_CASES_TAC(ISPEC `y:mat2` (cases "mat2")) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; injectivity "mat2"] THEN
      ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
      STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!x. (cj:mat2->mat2) x =
          (ring_mat2 (x$1$1) (E x) (&p * x$2$1) (x$2$2):mat2)` THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXISTS_IN_IMAGE; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!h. h IN congruence_subgroup_0 M
            ==> ?x. x IN s /\
                ring_matrix_mul integer_ring h (mat2_adj x) IN
                    congruence_subgroup_1 M` THEN
      DISCH_THEN(MP_TAC o SPEC `h:mat2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:mat2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:mat2` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC GAMMA0_MUL_ADJ_GAMMA1 THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC G1H_DCONG THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      X_GEN_TAC `y:mat2` THEN DISCH_TAC THEN DISCH_TAC THEN
      AP_TERM_TAC THEN UNDISCH_TAC
       `!x y. x IN s /\ y IN s /\
           ring_matrix_mul integer_ring x (mat2_adj y) IN
               congruence_subgroup_1 M
              ==> x = y` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GAMMA0_MUL_ADJ_GAMMA1 THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`M:num`; `(cj:mat2->mat2) x`; `(cj:mat2->mat2) y`]
        G1H_DCONG) THEN
      ASM_SIMP_TAC[]]) in
  let G1H_SLASH_NORM = prove
   (`!k p s (cj:mat2->mat2) (f:complex->complex) z.
       ~(p = 0) /\ FINITE s /\ s SUBSET group_carrier modular_group /\
           IMAGE cj s SUBSET group_carrier modular_group /\
       (!x. x IN s
            ==> ring_matrix_mul integer_ring x
                (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                =
                ring_matrix_mul integer_ring
                    (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                    (cj x)) /\
       (!x y. x IN s /\ y IN s /\ cj x = cj y ==> x = y) /\
           z IN upper_halfplane
       ==> modular_slash (&(CARD s * k)) (ring_mat2 (&p) (&0) (&0) (&1):mat2)
           (mf_norm k s f) z =
           mf_norm k (IMAGE cj s)
               (modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2) f) z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `mf_norm k s (f:complex->complex) =
                  (\z. cproduct s (\x. modular_slash (&k) x f z))` SUBST1_TAC
                  THENL
     [REWRITE_TAC[FUN_EQ_THM; mf_norm]; ALL_TAC] THEN
    ASM_SIMP_TAC[SLASH_CPRODUCT] THEN REWRITE_TAC[mf_norm] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o rand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier modular_group /\
        (cj:mat2->mat2) x IN group_carrier modular_group` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&p) (&0) (&0) (&1):mat2)`
        ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                      INT_SUB_RZERO;
                      INT_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[GSYM SLASH_MUL; INT_LT_01]) in
  let G1H_NORM_INV = prove
   (`!G H k (g:complex->complex) (s:mat2->bool) h z.
       G subgroup_of modular_group /\ H subgroup_of modular_group /\
           G SUBSET H /\
       (!w t. w IN G /\ t IN upper_halfplane
        ==> modular_slash (&k) w g t = g t) /\
       FINITE s /\ s SUBSET H /\
       (!h. h IN H
        ==> ?x. x IN s /\ ring_matrix_mul integer_ring h (mat2_adj x) IN G) /\
       (!x y. x IN s /\ y IN s /\
        ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y) /\
       h IN H /\ z IN upper_halfplane
       ==> modular_slash (&(CARD s * k)) h (mf_norm k s g) z =
           mf_norm k s g z`,
    let CANC1 = prove
     (`!y (M:mat2). ring_matrix_det integer_ring y = &1
      ==> ring_matrix_mul integer_ring (mat2_adj y)
          (ring_matrix_mul integer_ring y M) = M`,
      SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
               INTEGER_MATRIX_MUL_LID])
    and CANC2 = prove
     (`!y (M:mat2). ring_matrix_det integer_ring y = &1
      ==> ring_matrix_mul integer_ring y
          (ring_matrix_mul integer_ring (mat2_adj y) M) = M`,
      SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_RIGHT;
               INTEGER_MATRIX_MUL_LID]) in
    REPEAT GEN_TAC THEN REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `mf_norm k s g =
                  (\z. cproduct s
                   (\x. modular_slash (&k) x (g:complex->complex) z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; mf_norm]; BETA_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier modular_group
        <=> ring_matrix_det integer_ring x = &1` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?sig. !x. x IN s
                ==> sig x IN s /\
                    ring_matrix_mul integer_ring
                        (ring_matrix_mul integer_ring x h) (mat2_adj (sig x))
                            IN G`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN s
        ==> ring_matrix_det integer_ring x = &1 /\
            ring_matrix_det integer_ring((sig:mat2->mat2) x) = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:mat2) IN group_carrier modular_group /\
          (sig:mat2->mat2) x IN group_carrier modular_group`
      MP_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (h:mat2) = &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `(h:mat2) IN group_carrier modular_group` MP_TAC THENL
       [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:mat2. x IN s /\ y IN s /\ (sig:mat2->mat2) x = sig y ==> x = y`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_matrix_mul integer_ring x (mat2_adj y) =
        ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring x h)
             (mat2_adj (sig x)))
                 (mat2_adj
                  (ring_matrix_mul integer_ring
                   (ring_matrix_mul integer_ring y h) (mat2_adj (sig y))))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[MAT2_ADJ_MUL; MAT2_ADJ_ADJ; GSYM
                        INTEGER_MATRIX_MUL_ASSOC] THEN
        ASM_SIMP_TAC[CANC1; CANC2];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (sig:mat2->mat2) s = s` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:mat2->bool`; `sig:mat2->mat2`]
        SURJECTIVE_IFF_INJECTIVE) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN s
          ==> modular_slash (&k) (ring_matrix_mul integer_ring x (h:mat2)) g z
              = modular_slash (&k) (sig x) g (z:complex)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul integer_ring x h =
        ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring x h)
             (mat2_adj ((sig:mat2->mat2) x))) (sig x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
        ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_RID];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) SLASH_MUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[INT_LT_01] THEN MATCH_MP_TAC SL2Z_DET_POS THEN
        ASM SET_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[INT_LT_01] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `cproduct s
        (\x. modular_slash (&k) (ring_matrix_mul integer_ring x (h:mat2)) g
         (z:complex))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[SLASH_CPRODUCT; ETA_AX; ASSUME `FINITE(s:mat2->bool)`] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SLASH_MUL THEN
      ASM_SIMP_TAC[INT_LT_01];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
        `cproduct s
            (\x. modular_slash (&k) ((sig:mat2->mat2) x) g (z:complex))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`sig:mat2->mat2`;
                   `\y. modular_slash (&k) y (g:complex->complex) (z:complex)`;
                   `s:mat2->bool`] CPRODUCT_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]) in
  let G1H_CUSP_NORM = prove
   (`!G H k (f:complex->complex) s.
       G subgroup_of modular_group /\ H subgroup_of modular_group /\
           G SUBSET H /\
       cusp_form k G f /\ FINITE s /\ s SUBSET H /\
       (!h. h IN H
        ==> ?x. x IN s /\ ring_matrix_mul integer_ring h (mat2_adj x) IN G) /\
       (!x y. x IN s /\ y IN s /\
        ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y)
       ==> cusp_form (CARD s * k) H (mf_norm k s f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!B. B IN group_carrier modular_group
          ==> ((modular_slash (&k) B (f:complex->complex)) --> Cx(&0))
              at_im_posinfinity /\
              bounded_at_infinity (modular_slash (&k) B f)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `cusp_form k G (f:complex->complex)` THEN
      DISCH_THEN(fun th -> MP_TAC th THEN
        MP_TAC(MATCH_MP CUSP_FORM_IMP_MODULAR_FORM th)) THEN
      REWRITE_TAC[MODULAR_FORM; CUSP_FORM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `H:mat2->bool`; `k:num`;
                   `f:complex->complex`; `s:mat2->bool`] MODULAR_FORM_NORM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_FORM; CUSP_FORM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix_1 integer_ring IN H /\
        H SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `H subgroup_of modular_group` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x0:mat2. x0 IN s` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN s
        ==> ring_matrix_mul integer_ring x (A:mat2) IN
            group_carrier modular_group` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `modular_group` GROUP_MUL) THEN REWRITE_TAC[SL2Z_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
    `(!x. x IN (s:mat2->bool) ==> &0 < ring_matrix_det integer_ring x) /\
        &0 < ring_matrix_det integer_ring (A:mat2)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SL2Z_DET_POS; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> modular_slash (&(CARD s * k)) A (mf_norm k s f) z =
              cproduct (s DELETE x0)
                  (\x. modular_slash (&k) (ring_matrix_mul integer_ring x A) f
                   z) *
              modular_slash (&k) (ring_matrix_mul integer_ring x0 A)
                  (f:complex->complex) z`
    (fun th ->
      MP_TAC(ISPECL
       [`modular_slash (&(CARD s * k)) A (mf_norm k s (f:complex->complex))`;
        `\z. cproduct (s DELETE x0)
            (\x. modular_slash (&k) (ring_matrix_mul integer_ring x (A:mat2)) f
             z) *
             modular_slash (&k) (ring_matrix_mul integer_ring x0 A)
                 (f:complex->complex) z`]
       VANISHING_AT_INFINITY_EQ) THEN
      ANTS_TAC THENL [BETA_TAC THEN ACCEPT_TAC th; DISCH_THEN SUBST1_TAC]) THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `mf_norm k s f =
                    (\z. cproduct s
                     (\x. modular_slash (&k) x (f:complex->complex) z))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; mf_norm]; ALL_TAC] THEN
      SIMP_TAC[SLASH_CPRODUCT; ETA_AX; ASSUME `FINITE(s:mat2->bool)`] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `cproduct s
           (\x. modular_slash (&k) (ring_matrix_mul integer_ring x (A:mat2))
            (f:complex->complex) z)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
        BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SLASH_MUL THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`x0:mat2`;
                     `\x. modular_slash (&k)
                         (ring_matrix_mul integer_ring x (A:mat2))
                             (f:complex->complex) z`;
                     `s DELETE (x0:mat2)`] (CONJUNCT2 CPRODUCT_CLAUSES)) THEN
      REWRITE_TAC[FINITE_DELETE; ASSUME `FINITE(s:mat2->bool)`] THEN
      DISCH_THEN(MP_TAC o SIMP_RULE[IN_DELETE; INSERT_DELETE;
                                    ASSUME `(x0:mat2) IN s`]) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC VANISHING_BOUNDED_AT_INFINITY_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
             [`\i:mat2. modular_slash (&k) (ring_matrix_mul integer_ring i A)
              (f:complex->complex)`;
                     `s DELETE (x0:mat2)`] BOUNDED_AT_INFINITY_CPRODUCT) THEN
      ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE];
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `p:num`] G1H_REPS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?E:mat2->int. !x. x IN s ==> x$1$2 = &p * E x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_MESON_TAC[int_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cj:mat2->mat2.
      !x. cj x = (ring_mat2 (x$1$1) (E x) (&p * x$2$1) (x$2$2):mat2)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\x:mat2. (ring_mat2 (x$1$1) (E x) (&p * x$2$1) (x$2$2):mat2)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `p:num`; `s:mat2->bool`; `E:mat2->int`;
                 `cj:mat2->mat2`] G1H_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC
   `!x. (cj:mat2->mat2) x =
        (ring_mat2 (x$1$1) (E x) (&p * x$2$1) (x$2$2):mat2)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `congruence_subgroup_0 M SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
    SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form (CARD(s:mat2->bool) * k) (congruence_subgroup_0 M)
      (mf_norm k s y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC G1H_CUSP_NORM THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                    SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; GAMMA1_SUBSET_GAMMA0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> modular_slash (&(CARD(s:mat2->bool) * k))
            (ring_mat2 (&p) (&0) (&0) (&1):mat2) (mf_norm k s y) w =
            mf_norm k (IMAGE (cj:mat2->mat2) s)
                (modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2) y) w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC G1H_SLASH_NORM THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (cj:mat2->mat2) s) = CARD (s:mat2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
          ==> modular_slash (&(CARD(s:mat2->bool) * k)) A
              (mf_norm k (IMAGE (cj:mat2->mat2) s)
                                        (modular_slash (&k)
                                            (ring_mat2 (&p) (&0) (&0)
                                                (&1):mat2) y))
                z =
              mf_norm k (IMAGE (cj:mat2->mat2) s)
                  (modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2) y)
                      z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBST1_TAC(SYM(ASSUME
     `CARD (IMAGE (cj:mat2->mat2) s) = CARD (s:mat2->bool)`)) THEN
    MATCH_MP_TAC G1H_NORM_INV THEN
    MAP_EVERY EXISTS_TAC [`congruence_subgroup_1 M`; `congruence_subgroup_0 M`]
    THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                    SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; GAMMA1_SUBSET_GAMMA0;
                    FINITE_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
          ==> modular_slash (&(CARD(s:mat2->bool) * k)) A
              (modular_slash (&(CARD(s:mat2->bool) * k))
               (ring_mat2 (&p) (&0) (&0) (&1):mat2) (mf_norm k s y)) z =
              modular_slash (&(CARD(s:mat2->bool) * k))
                  (ring_mat2 (&p) (&0) (&0) (&1):mat2) (mf_norm k s y) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `modular_slash (&(CARD(s:mat2->bool) * k)) A
         (mf_norm k (IMAGE (cj:mat2->mat2) s)
                                        (modular_slash (&k)
                                            (ring_mat2 (&p) (&0) (&0)
                                                (&1):mat2) y))
                                                z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SL2Z_DET_POS; SUBSET];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `p:num`; `CARD(s:mat2->bool) * k`;
                 `mf_norm k s (y:complex->complex)`]
         CUSP_FORM_HECKE_DIAG_INVARIANT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `p:num`; `CARD(s:mat2->bool) * k`;
                 `mf_norm k s (y:complex->complex)`]
         CUSP_FORM_GAMMA0_TRANSLATE_POW_INV_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
         [`congruence_subgroup_1 M`; `congruence_subgroup_0 M`; `k:num`;
          `y:complex->complex`;
                 `s:mat2->bool`] MODULAR_FORM_NORM_NE_ZERO) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                  SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; GAMMA1_SUBSET_GAMMA0] THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN MESON_TAC[]);;
