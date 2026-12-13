(* ========================================================================= *)
(* Congruence subgroups: the Sturm bound for Gamma0(N).                      *)
(*                                                                           *)
(* For f in M_k(Gamma0(N)) with trivial character, the norm                  *)
(*   gnorm N k f z = product over the right cosets C of Gamma0(N) in SL2(Z)  *)
(*                   of (f|g0rep N C)(z)                                     *)
(* is a modular form of weight [SL2(Z) : Gamma0(N)] k for SL2(Z)             *)
(* (GNORM_MODULAR_FORM). Right multiplication by A in SL2(Z) permutes the    *)
(* cosets (G0ACT_PERMUTES), and f|(g0rep C) A = f|g0rep (C A) (G0ACT_SLASH). *)
(* The identity coset contributes f itself, the other factors are bounded at *)
(* infinity, and so the norm vanishes at infinity to at least the order of f *)
(* (QEXPANSION_ORDER_CONVERSE). The level one Sturm bound then kills the     *)
(* norm, and since holomorphic functions on the connected upper half-plane   *)
(* have no zero divisors (HOLOMORPHIC_CPRODUCT_EQ_0), f vanishes             *)
(* (STURM_GAMMA0). In particular there are no nonzero cusp forms of weight 2 *)
(* on Gamma0(2) or Gamma0(3) (S2_GAMMA0_2, S2_GAMMA0_3).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

needs "FLT/mf_structure.ml";;
let mf_gamma0_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Finite products: slash, boundedness and a zero-product property.          *)
(* ------------------------------------------------------------------------- *)

let SLASH_CPRODUCT = prove
 (`!k A (f:C->complex->complex) s.
        FINITE s
        ==> !z. modular_slash (&(CARD s * k)) A (\z. cproduct s (\i. f i z)) z
            =
                cproduct s (\i. modular_slash (&k) A (f i) z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; MULT_CLAUSES] THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_SLASH_NUM; complex_pow; COMPLEX_INV_1;
                COMPLEX_MUL_LID];
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[SLASH_PRODUCT; ETA_AX] THEN ASM_REWRITE_TAC[]]);;

let BOUNDED_AT_INFINITY_CPRODUCT = prove
 (`!(f:C->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> bounded_at_infinity (f i))
        ==> bounded_at_infinity (\z. cproduct s (\i. f i z))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; BOUNDED_AT_INFINITY_CONST; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN
  ASM_SIMP_TAC[ETA_AX]);;

let CPRODUCT_DELETE_SPLIT = prove
 (`!f (s:A->bool) a.
        FINITE s /\ a IN s ==> cproduct s f = f a * cproduct (s DELETE a) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
    [MATCH_MP (SET_RULE `(a:A) IN s ==> s = a INSERT (s DELETE a)`) th]) THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE]);;

let HOLOMORPHIC_MUL_EQ_0 = prove
 (`!f g s. open s /\ connected s /\ f holomorphic_on s /\ g holomorphic_on s /\
           (!z. z IN s ==> f z * g z = Cx(&0))
           ==> (!z. z IN s ==> f z = Cx(&0)) \/ (!z. z IN s ==> g z = Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> q) ==> p \/ q`) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `w:complex`; `s:complex->bool`;
                 `Cx(&0)`] CONTINUOUS_ON_OPEN_AVOID) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `w:complex` (REWRITE_RULE[OPEN_CONTAINS_BALL]
    (ASSUME `open(s:complex->bool)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC [`ball(w:complex,min d1 d2)`; `w:complex`] THEN
  ASM_SIMP_TAC[LIMPT_BALL; CENTRE_IN_CBALL; REAL_LT_MIN; REAL_LE_MIN;
               REAL_LT_IMP_LE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ball(w:complex,d2)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~((f:complex->complex) z = Cx(&0)) /\ z IN s`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[IN_BALL]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
                  check (free_in `g:complex->complex` o concl)) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE]]);;

let HOLOMORPHIC_CPRODUCT_EQ_0 = prove
 (`!(f:C->complex->complex) k s.
        open s /\ connected s /\ ~(s = {}) /\ FINITE k /\
        (!i. i IN k ==> f i holomorphic_on s) /\
        (!z. z IN s ==> cproduct k (\i. f i z) = Cx(&0))
        ==> ?i. i IN k /\ !z. z IN s ==> f i z = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`k:C->bool`,`k:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES; NOT_IN_EMPTY; CX_INJ; REAL_OF_NUM_EQ;
                ARITH_EQ] THEN
    ASM_MESON_TAC[MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `t:C->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FORALL_IN_INSERT; EXISTS_IN_INSERT] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(f:C->complex->complex) x`;
                 `\z. cproduct t (\i. (f:C->complex->complex) i z)`;
                 `s:complex->bool`] HOLOMORPHIC_MUL_EQ_0) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_CPRODUCT; ETA_AX] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[]);;

let SLASH_EQ_0 = prove
 (`!k A f. A IN group_carrier modular_group /\
  (!z. z IN upper_halfplane ==> modular_slash (&k) A f z = Cx(&0))
           ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear (mat2_adj A) z IN
      upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[MAT2_DET_ADJ; INT_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear A (fractional_linear (mat2_adj A) z) =
      z` ASSUME_TAC THENL
   [MP_TAC(SPECL [`A:mat2`; `mat2_adj A`; `z:complex`]
           FRACTIONAL_LINEAR_MUL_POS) THEN
    ASM_REWRITE_TAC[MAT2_DET_ADJ] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; FRACTIONAL_LINEAR_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear (mat2_adj A) z` o
                check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[SLASH_APPLY; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
                  COMPLEX_POW_EQ_0] THEN
  ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]);;

(* ------------------------------------------------------------------------- *)
(* Coset representatives for Gamma0(N) in SL2(Z) and the right action.       *)
(* ------------------------------------------------------------------------- *)

let g0rep = new_definition
 `g0rep N C = @g. g IN group_carrier modular_group /\
     C = right_coset modular_group (congruence_subgroup_0 N) g`;;

let G0REP = prove
 (`!N C. C IN group_cosets modular_group (congruence_subgroup_0 N)
         ==> g0rep N C IN group_carrier modular_group /\
             C =
             right_coset modular_group (congruence_subgroup_0 N) (g0rep N C)`,
  REWRITE_TAC[group_cosets; IN_ELIM_THM; g0rep] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:mat2` THEN ASM_REWRITE_TAC[]);;

let RIGHT_COSET_IN_GAMMA0_COSETS = prove
 (`!N g. g IN group_carrier modular_group
  ==> right_coset modular_group (congruence_subgroup_0 N) g IN
      group_cosets modular_group (congruence_subgroup_0 N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_cosets; IN_ELIM_THM] THEN
  EXISTS_TAC `g:mat2` THEN ASM_REWRITE_TAC[]);;

let G0REP_COSET = prove
 (`!N g. g IN group_carrier modular_group
         ==> g0rep N (right_coset modular_group (congruence_subgroup_0 N) g) IN
             group_carrier modular_group /\
             ?h. h IN congruence_subgroup_0 N /\
                 g = ring_matrix_mul integer_ring h
                       (g0rep N
                        (right_coset modular_group (congruence_subgroup_0 N)
                         g))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
         [`N:num`; `right_coset modular_group (congruence_subgroup_0 N) g`]
         G0REP) THEN
  ASM_SIMP_TAC[RIGHT_COSET_IN_GAMMA0_COSETS] THEN
  SPEC_TAC(`g0rep N
           (right_coset modular_group (congruence_subgroup_0 N) g)`,`r:mat2`)
           THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_matrix_mul integer_ring (g:mat2) (mat2_adj r)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `g:mat2`; `r:mat2`] RIGHT_COSET_GAMMA0_EQ) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    UNDISCH_TAC `(r:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; MAT2_MUL_ADJ_LEFT;
             INTEGER_MATRIX_MUL_RID]]);;

let G0REP_ID = prove
 (`!N. g0rep N
  (right_coset modular_group (congruence_subgroup_0 N)
   (ring_matrix_1 integer_ring)) IN congruence_subgroup_0 N`,
  GEN_TAC THEN
  MP_TAC(SPECL [`N:num`; `(ring_matrix_1 integer_ring:mat2)`] G0REP_COSET) THEN
  REWRITE_TAC[MAT2_ID_IN_SL2Z] THEN
  SPEC_TAC(`g0rep N
           (right_coset modular_group (congruence_subgroup_0 N)
            (ring_matrix_1 integer_ring))`,`r:mat2`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (h:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:mat2) IN congruence_subgroup_0 N` THEN
    SIMP_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `r = mat2_adj h` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (mat2_adj h) h) (r:mat2)` THEN
        CONJ_TAC THENL
     [SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_LID; ASSUME
               `ring_matrix_det integer_ring (h:mat2) = &1`];
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      UNDISCH_TAC `ring_matrix_1 integer_ring =
          ring_matrix_mul integer_ring (h:mat2) r` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INTEGER_MATRIX_MUL_RID]];
    MP_TAC(SPEC `N:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN ASM_MESON_TAC[]]);;

let g0act = new_definition
 `g0act N A C =
     right_coset modular_group (congruence_subgroup_0 N)
         (ring_matrix_mul integer_ring (g0rep N C) A)`;;

let G0ACT_IN = prove
 (`!N A C. C IN group_cosets modular_group (congruence_subgroup_0 N) /\
  A IN group_carrier modular_group
           ==> g0act N A C IN
               group_cosets modular_group (congruence_subgroup_0 N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[g0act] THEN
  MATCH_MP_TAC RIGHT_COSET_IN_GAMMA0_COSETS THEN
  ASM_MESON_TAC[MAT2_MUL_IN_SL2Z; G0REP]);;

let G0ACT_INJ = prove
 (`!N A C1 C2. C1 IN group_cosets modular_group (congruence_subgroup_0 N) /\
  C2 IN group_cosets modular_group (congruence_subgroup_0 N) /\
               A IN group_carrier modular_group /\ g0act N A C1 = g0act N A C2
               ==> C1 = C2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[g0act] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `C1:mat2->bool`] G0REP) THEN
  MP_TAC(SPECL [`N:num`; `C2:mat2->bool`] G0REP) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `right_coset modular_group (congruence_subgroup_0 N)
       (ring_matrix_mul integer_ring (g0rep N C1) A) =
    right_coset modular_group (congruence_subgroup_0 N)
        (ring_matrix_mul integer_ring (g0rep N C2) A)` THEN
  SPEC_TAC(`g0rep N C2`,`r2:mat2`) THEN SPEC_TAC(`g0rep N C1`,`r1:mat2`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  UNDISCH_TAC
   `right_coset modular_group (congruence_subgroup_0 N)
       (ring_matrix_mul integer_ring r1 (A:mat2)) =
    right_coset modular_group (congruence_subgroup_0 N)
        (ring_matrix_mul integer_ring r2 A)` THEN
  ASM_SIMP_TAC[RIGHT_COSET_GAMMA0_EQ; MAT2_MUL_IN_SL2Z] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (ring_matrix_mul integer_ring (r1:mat2) A)
       (mat2_adj (ring_matrix_mul integer_ring r2 A)) =
    ring_matrix_mul integer_ring r1 (mat2_adj r2)`
   (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN SPEC_TAC(`r2:mat2`,`r2:mat2`) THEN
  SPEC_TAC(`r1:mat2`,`r1:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
              mat2_adj; MAT2_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let G0ACT_PERMUTES = prove
 (`!N A. ~(N = 0) /\ A IN group_carrier modular_group
         ==> IMAGE (g0act N A)
             (group_cosets modular_group (congruence_subgroup_0 N)) =
                 group_cosets modular_group (congruence_subgroup_0 N)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[G0ACT_IN];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
    ASM_MESON_TAC[G0ACT_INJ]]);;

let G0ACT_SLASH = prove
 (`!N k f A C z.
        modular_form k (congruence_subgroup_0 N) f /\
            C IN group_cosets modular_group (congruence_subgroup_0 N) /\
                A IN group_carrier modular_group /\
        z IN upper_halfplane
        ==> modular_slash (&k) A (modular_slash (&k) (g0rep N C) f) z =
            modular_slash (&k) (g0rep N (g0act N A C)) f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `g0rep N C IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[G0REP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL_SL2Z] THEN REWRITE_TAC[g0act] THEN
  MP_TAC(SPECL [`N:num`; `ring_matrix_mul integer_ring (g0rep N C) (A:mat2)`]
         G0REP_COSET) THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
  SPEC_TAC(`g0rep N (right_coset modular_group (congruence_subgroup_0 N)
                     (ring_matrix_mul integer_ring (g0rep N C) A))`,`r:mat2`)
                     THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear r z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(r:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_slash (&k) h f (fractional_linear r z) =
      f(fractional_linear r z)` ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form k (congruence_subgroup_0 N) f` THEN
    REWRITE_TAC[MODULAR_FORM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_MUL_SL2Z] THEN
  GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SLASH_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* The norm from Gamma0(N) down to SL2(Z).                                   *)
(* ------------------------------------------------------------------------- *)

let gnorm = new_definition
 `gnorm N k f z =
     cproduct (group_cosets modular_group (congruence_subgroup_0 N))
         (\C. modular_slash (&k) (g0rep N C) f z)`;;

let GNORM_MODULAR_FORM = prove
 (`!N k f. ~(N = 0) /\ modular_form k (congruence_subgroup_0 N) f
           ==> modular_form
               (CARD (group_cosets modular_group (congruence_subgroup_0 N)) *
                k) (group_carrier modular_group) (gnorm N k f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group (congruence_subgroup_0 N))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gnorm N k f =
       \z. cproduct (group_cosets modular_group (congruence_subgroup_0 N))
           (\C. modular_slash (&k) (g0rep N C) f z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; gnorm]; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_REWRITE_TAC[ETA_AX] THEN
    X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP G0REP) THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
      ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC]];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[SLASH_CPRODUCT; ETA_AX] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `cproduct (group_cosets modular_group (congruence_subgroup_0 N))
               ((\C. modular_slash (&k) (g0rep N C) f z) o g0act N A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `C:mat2->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC G0ACT_SLASH THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`g0act N A`; `\C. modular_slash (&k) (g0rep N C) f z`;
                     `group_cosets modular_group (congruence_subgroup_0 N)`]
                     CPRODUCT_IMAGE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[G0ACT_INJ]; ALL_TAC] THEN
      ASM_SIMP_TAC[G0ACT_PERMUTES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[]];
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CPRODUCT THEN ASM_REWRITE_TAC[ETA_AX] THEN
    X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `modular_form k (congruence_subgroup_0 N) f` THEN
    REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[G0REP]]);;

let GNORM_SPLIT = prove
 (`!N k f z. ~(N = 0) /\ modular_form k (congruence_subgroup_0 N) f /\
  z IN upper_halfplane
             ==> gnorm N k f z =
                 f z *
                     cproduct
                         (group_cosets modular_group (congruence_subgroup_0 N)
                          DELETE
                                 right_coset modular_group
                                     (congruence_subgroup_0 N)
                                         (ring_matrix_1 integer_ring))
                                (\C. modular_slash (&k) (g0rep N C) f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gnorm] THEN
  MP_TAC(ISPECL
         [`\C. modular_slash (&k) (g0rep N C) f z`; `group_cosets modular_group
          (congruence_subgroup_0 N)`;
                 `right_coset modular_group (congruence_subgroup_0 N)
                     (ring_matrix_1 integer_ring)`]
    CPRODUCT_DELETE_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
                 RIGHT_COSET_IN_GAMMA0_COSETS;
                 MAT2_ID_IN_SL2Z];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `modular_form k (congruence_subgroup_0 N) f` THEN
  REWRITE_TAC[MODULAR_FORM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[G0REP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing order from a growth bound at infinity.                          *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_ORDER_CONVERSE = prove
 (`!h f a m c B.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. c <= Im z ==> norm(f z) <= B * norm(nome h z) pow m)
        ==> !n. n < m ==> a n = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (a:num->complex) i = Cx(&0)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `n:num`]
    QEXPANSION_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\z. (f:complex->complex) z / nome h z pow n`;
                 `\i. (a:num->complex)(i + n)`] QEXPANSION_VANISHING) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `min (&1) (e / (abs B + &1))`] QNOME_SMALL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_01; REAL_LT_DIV;
                 REAL_ARITH `&0 < abs B + &1`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max c c2` THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `norm((f:complex->complex) z) <= B * norm(nome h z) pow m /\
    norm(nome h z) < min (&1) (e / (abs B + &1)) /\
    &0 < norm(nome h z)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0; NOME_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `r = norm(nome h z)` THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (r:real) pow n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B:real) * r pow m` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(r:real) pow m = r pow (m - n) * r pow n` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs B * (r:real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs B * (r:real) pow (m - n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_ABS_LE; REAL_POW_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO_INV THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]];
    SUBGOAL_THEN `(r:real) * (abs B + &1) < e` MP_TAC THENL
     [SUBGOAL_THEN `(r:real) < e / (abs B + &1)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC;
        SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < abs B + &1`]];
      MP_TAC(SPEC `B:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound for Gamma0(N).                                            *)
(* ------------------------------------------------------------------------- *)

let STURM_GAMMA0 = prove
 (`!N k f. ~(N = 0) /\ modular_form k (congruence_subgroup_0 N) f /\
           (!n. 12 * n <=
            CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k
                ==> qcoefficient (&1) f n = Cx(&0))
           ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `m =
      (CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k) DIV
          12 + 1` THEN
  SUBGOAL_THEN
   `(!n. n < m
     ==> 12 * n <=
         CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k) /\
    (!n. 12 * n <=
     CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k
         ==> n < m)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(SPECL
           [`CARD (group_cosets modular_group (congruence_subgroup_0 N)) *
            k`; `12`] DIVISION) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group (congruence_subgroup_0 N))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
            (from 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_MULT_QEXPANSION THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `\A:mat2. Cx(&1)`] THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `m:num`]
    QEXPANSION_ORDER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `B:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`\C. modular_slash (&k) (g0rep N C) (f:complex->complex)`;
                 `group_cosets modular_group (congruence_subgroup_0 N) DELETE
                  right_coset modular_group (congruence_subgroup_0 N)
                      (ring_matrix_1 integer_ring)`]
    BOUNDED_AT_INFINITY_CPRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
    X_GEN_TAC `C:mat2->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `modular_form k (congruence_subgroup_0 N) f` THEN
    REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP G0REP);
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (X_CHOOSE_TAC `c2:real`)) THEN
  SUBGOAL_THEN
   `!z. max (&1) (max c1 c2) <= Im z
        ==> norm(gnorm N k f z) <= (B * B2) * norm(nome (&1) z) pow m`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GNORM_SPLIT; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(B * norm(nome (&1) z) pow m) * B2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form
      (CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k)
          (group_carrier modular_group) (gnorm N k f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GNORM_MODULAR_FORM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`&1`; `gnorm N k f`; `qcoefficient (&1) (gnorm N k f)`; `m:num`;
                 `max (&1) (max c1 c2)`; `(B:real) * B2`]
    QEXPANSION_ORDER_CONVERSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_QEXPANSION THEN
    EXISTS_TAC `CARD (group_cosets modular_group (congruence_subgroup_0 N)) *
        k` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> gnorm N k f z = Cx(&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC LEVEL_ONE_STURM THEN
    EXISTS_TAC `CARD (group_cosets modular_group (congruence_subgroup_0 N)) *
        k` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\C. modular_slash (&k) (g0rep N C) (f:complex->complex)`;
                 `group_cosets modular_group (congruence_subgroup_0 N)`;
                 `upper_halfplane`] HOLOMORPHIC_CPRODUCT_EQ_0) THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ii` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP G0REP) THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
        MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THEN
        MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_0 N`] THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[GSYM gnorm]];
    DISCH_THEN(X_CHOOSE_THEN `C:mat2->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC SLASH_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `g0rep N C`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP G0REP)]);;

let STURM_GAMMA0_EQ = prove
 (`!N k f g. ~(N = 0) /\ modular_form k (congruence_subgroup_0 N) f /\
             modular_form k (congruence_subgroup_0 N) g /\
             (!n. 12 * n <=
              CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k
                  ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
             ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `\z. (f:complex->complex) z - g z`]
    STURM_GAMMA0) THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORM_SUB] THEN
  SUBGOAL_THEN
   `!h:complex->complex.
        modular_form k (congruence_subgroup_0 N) h
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&1) h n * nome (&1) z pow n) sums h z)
                    (from 0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_QEXPANSION THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `\A:mat2. Cx(&1)`] THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `g:complex->complex`;
                 `qcoefficient (&1) f`; `qcoefficient (&1) g`] QCOEFF_SUB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_01]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* No cusp forms of weight 2 on Gamma0(2) or Gamma0(3).                      *)
(* ------------------------------------------------------------------------- *)

let PRIME_THREE_NUMERAL = prove
 (`prime 3`,
  (* Library/grouptheory.ml *)
  ACCEPT_TAC PRIME_3);;

let CUSP_FORM_GAMMA0_QCOEFF_0 = prove
 (`!k N f. cusp_form k (congruence_subgroup_0 N) f
  ==> qcoefficient (&1) f 0 = Cx(&0)`,
  REWRITE_TAC[CUSP_FORM_ALT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORM_MULT_QCOEFF_0 THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `\A:mat2. Cx(&1)`] THEN
  ASM_REWRITE_TAC[]);;

let CUSP_FORM_GAMMA0_STURM_SMALL = prove
 (`!N k f. ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f /\
  CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k < 12
           ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC STURM_GAMMA0 THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `k:num`] THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORM_GAMMA0_QCOEFF_0 THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

let S2_GAMMA0_2 = prove
 (`!f. cusp_form 2 (congruence_subgroup_0 2) f ==> !z. z IN upper_halfplane
  ==> f z = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CUSP_FORM_GAMMA0_STURM_SMALL THEN
  MAP_EVERY EXISTS_TAC [`2`; `2`] THEN
  ASM_SIMP_TAC[GAMMA0_INDEX_PRIME; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV);;
the_interface := mf_gamma0_saved_interface;;
