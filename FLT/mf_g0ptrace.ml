(* ========================================================================= *)
(* Lemmas for level one forms from forms on Gamma0(p) by the trace through   *)
(* the Fricke involution.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 16 theorems of this file are kept.   *)

needs "FLT/mf_gammah.ml";;

(* ------------------------------------------------------------------------- *)
(* Trace to level one: for G a subgroup of SL(2,Z), k even and s a set of    *)
(* representatives of the right cosets of +/-G, sum f|x over s is a modular  *)
(* form of level one.                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_LEVEL_ONE_VSUM_SLASH = prove
 (`!G k (f:complex->complex) s.
     G subgroup_of modular_group /\ EVEN k /\ modular_form k G f /\
     FINITE s /\ s SUBSET group_carrier modular_group /\
     (!g. g IN group_carrier modular_group
          ==> ?x. x IN s /\
                  (ring_matrix_mul integer_ring g (mat2_adj x) IN G \/
                   mat2_neg(ring_matrix_mul integer_ring g (mat2_adj x)) IN G))
                       /\
     (!x y. x IN s /\ y IN s /\
            (ring_matrix_mul integer_ring x (mat2_adj y) IN G \/
             mat2_neg(ring_matrix_mul integer_ring x (mat2_adj y)) IN G)
            ==> x = y)
     ==> modular_form k (group_carrier modular_group)
         (\z. vsum s (\x. modular_slash (&k) x f z))`,
  let CORE = prove
   (`!G k (f:complex->complex) s.
       G subgroup_of modular_group /\ modular_form k G f /\
       FINITE s /\ s SUBSET group_carrier modular_group /\
       (!g. g IN group_carrier modular_group
        ==> ?x. x IN s /\ ring_matrix_mul integer_ring g (mat2_adj x) IN G) /\
       (!x y. x IN s /\ y IN s /\
        ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y)
       ==> modular_form k (group_carrier modular_group)
           (\z. vsum s (\x. modular_slash (&k) x f z))`,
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
    SUBGOAL_THEN `!x. x IN group_carrier modular_group
        <=> ring_matrix_det integer_ring x = &1` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `!h w. h IN G /\ w IN upper_halfplane
        ==> modular_slash (&k) h f w = f w`
    ASSUME_TAC THENL
     [UNDISCH_TAC `modular_form k G (f:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `{}:mat2->bool`;
                   `\x:mat2. modular_slash (&k) x (f:complex->complex)`;
                   `\x:mat2. Cx(&1)`; `s:mat2->bool`] MODULAR_FORM_VSUM) THEN
    BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `{}:mat2->bool`; `x:mat2`;
                     `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY] THEN
        MATCH_MP_TAC SL2Z_DET_POS THEN ASM SET_TAC[];
        SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?sig. !x. x IN s
                ==> sig x IN s /\
                    ring_matrix_mul integer_ring
                        (ring_matrix_mul integer_ring x A) (mat2_adj (sig x))
                            IN G`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `(x:mat2) IN group_carrier modular_group` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_LID; INT_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN s
        ==> ring_matrix_det integer_ring x = &1 /\
            ring_matrix_det integer_ring((sig:mat2->mat2) x) = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:mat2) IN group_carrier modular_group /\
          (sig:mat2->mat2) x IN group_carrier modular_group`
      MP_TAC THENL
       [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:mat2. x IN s /\ y IN s /\ (sig:mat2->mat2) x = sig y ==> x = y`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_matrix_mul integer_ring x (mat2_adj y) =
        ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring x A)
             (mat2_adj (sig x)))
                 (mat2_adj
                  (ring_matrix_mul integer_ring
                   (ring_matrix_mul integer_ring y A) (mat2_adj (sig y))))`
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
         ==> modular_slash (&k) (ring_matrix_mul integer_ring x (A:mat2)) f z =
             modular_slash (&k) (sig x) f z`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul integer_ring x A =
        ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring x A)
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
      MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[INT_LT_01];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum s
        (\x. modular_slash (&k) (ring_matrix_mul integer_ring x (A:mat2))
         (f:complex->complex) z)` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN BETA_TAC THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; ASSUME `FINITE(s:mat2->bool)`] THEN
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (x:mat2) /\
          &0 < ring_matrix_det integer_ring (A:mat2)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[INT_LT_01]; ALL_TAC] THEN
      SIMP_TAC[SLASH_MUL; ASSUME `&0 <
               ring_matrix_det integer_ring (x:mat2)`; ASSUME `&0 <
                   ring_matrix_det integer_ring (A:mat2)`;
               ASSUME `z IN upper_halfplane`] THEN
      REWRITE_TAC[SLASH_APPLY];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (s:mat2->bool)
           (\x. modular_slash (&k) ((sig:mat2->mat2) x) (f:complex->complex)
            z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`sig:mat2->mat2`;
                   `\x:mat2. modular_slash (&k) x (f:complex->complex) z`;
                   `s:mat2->bool`] VSUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)) in
  let PMG = prove
   (`!G:mat2->bool.
        G subgroup_of modular_group
        ==> {g:mat2 | g IN G \/ mat2_neg g IN G} subgroup_of modular_group`,
    let ADJ_NEG = prove
     (`!A:mat2. mat2_adj(mat2_neg A) = mat2_neg(mat2_adj A)`,
      REWRITE_TAC[FORALL_MAT2; mat2_adj; mat2_neg]) in
    GEN_TAC THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:mat2` THEN STRIP_TAC THEN
      ASM_MESON_TAC[MAT2_NEG_IN_SL2Z];
      X_GEN_TAC `x:mat2` THEN STRIP_TAC THEN ASM_SIMP_TAC[GSYM ADJ_NEG];
      MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN
      FIRST_ASSUM(fun th ->
        MAP_EVERY (fun (a,b) -> MP_TAC(SPECL [a; b] th))
         [`x:mat2`,`y:mat2`; `mat2_neg(x:mat2)`,`y:mat2`;
          `x:mat2`,`mat2_neg(y:mat2)`; `mat2_neg(x:mat2)`,`mat2_neg(y:mat2)`])
            THEN
      REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG] THEN
      SMT_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_form k {g:mat2 | g IN G \/ mat2_neg g IN G} f`
  ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form k G (f:complex->complex)` THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:num`; `mat2_neg A`; `f:complex->complex`; `z:complex`]
      SLASH_NEG) THEN
    ASM_SIMP_TAC[MAT2_NEG_NEG; COMPLEX_POW_NEG; COMPLEX_POW_ONE;
                 COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC CORE THEN
  EXISTS_TAC `{g:mat2 | g IN G \/ mat2_neg g IN G}` THEN
  ASM_SIMP_TAC[PMG; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Norm from G to H (G <= H subgroups of SL(2,Z), s a finite set of          *)
(* representatives of the right cosets of G in H): the product of f|x over   *)
(* s; if f|h * g = f * g|h for all h in H, then some form Phi of weight      *)
(* CARD s * k for H has Phi * g = f * mf_norm k s g.                         *)
(* ------------------------------------------------------------------------- *)

(* mf_norm: the product of the slashes f|[k] x over a finite set s of        *)
(* right-coset representatives.                                              *)
let mf_norm = new_definition
 `mf_norm k s f z = cproduct s (\x. modular_slash (&k) x f z)`;;

(* ------------------------------------------------------------------------- *)
(* The norm mf_norm k s f of a form f of weight k for G (s as above) is a    *)
(* form of weight CARD s * k for H; it vanishes on the upper half-plane      *)
(* iff f does (by                                                            *)
(* ANALYTIC_CONTINUATION: the holomorphic functions on the connected open    *)
(* upper half-plane have no zero divisors).                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_NORM = prove
 (`!G H k (f:complex->complex) s.
     G subgroup_of modular_group /\ H subgroup_of modular_group /\
         G SUBSET H /\
     modular_form k G f /\ FINITE s /\ s SUBSET H /\
     (!h. h IN H
      ==> ?x. x IN s /\ ring_matrix_mul integer_ring h (mat2_adj x) IN G) /\
     (!x y. x IN s /\ y IN s /\
      ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y)
     ==> modular_form (CARD s * k) H (mf_norm k s f)`,
  let NM_MFX = prove
   (`!k G (f:complex->complex) X.
       G subgroup_of modular_group /\ modular_form k G f /\
           X IN group_carrier modular_group
       ==> modular_form k {} (modular_slash (&k) X f)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `{}:mat2->bool`; `X:mat2`;
                   `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SL2Z_DET_POS; EMPTY_SUBSET; NOT_IN_EMPTY];
      ASM_SIMP_TAC[]]) in
  let NM_CPROD_MF = prove
   (`!k (s:mat2->bool) (ff:mat2->complex->complex).
       FINITE s /\ (!x. x IN s ==> modular_form k {} (ff x))
       ==> modular_form (CARD s * k) {} (\z. cproduct s (\x. ff x z))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `modular_slash (&(CARD s * k)) A
         (\z. cproduct s (\x. (ff:mat2->complex->complex) x z)) =
      (\z. cproduct s (\x. modular_slash (&k) A (ff x) z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[SLASH_CPRODUCT]; ALL_TAC] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CPRODUCT THEN
    BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[]) in
  let NM_QSPLIT = prove
   (`!k (f:complex->complex) g (s:mat2->bool) y z.
       FINITE s /\ y IN s
       ==> cproduct s (\x. modular_slash (&k) x (if x = y then f else g) z) =
           modular_slash (&k) y f z *
               cproduct (s DELETE y) (\x. modular_slash (&k) x g z)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
           [`\x:mat2. modular_slash (&k) x (if x = y then f else g)
            (z:complex)`;
                   `s:mat2->bool`; `y:mat2`] CPRODUCT_DELETE_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    REWRITE_TAC[IN_DELETE] THEN BETA_TAC THEN SIMP_TAC[]) in
  let NM_SWAP = prove
   (`!G H k (f:complex->complex) g (s:mat2->bool) x0 y z.
       modular_form k G f /\ modular_form k G g /\
       FINITE s /\ s SUBSET H /\ x0 IN s /\ x0 IN G /\ y IN s /\
           z IN upper_halfplane /\
       (!h z. h IN H /\ z IN upper_halfplane
        ==> modular_slash (&k) h f z * g z = f z * modular_slash (&k) h g z)
       ==> cproduct s (\x. modular_slash (&k) x (if x = y then f else g) z) =
           cproduct s (\x. modular_slash (&k) x (if x = x0 then f else g) z)`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `y:mat2 = x0` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NM_QSPLIT] THEN
    SUBGOAL_THEN `modular_slash (&k) x0 f z = (f:complex->complex) z /\
                  modular_slash (&k) x0 g z = (g:complex->complex) z`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `modular_form k G (f:complex->complex)` THEN
      UNDISCH_TAC `modular_form k G (g:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:mat2. modular_slash (&k) x (g:complex->complex) z`;
                   `s DELETE (y:mat2)`; `x0:mat2`] CPRODUCT_DELETE_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\x:mat2. modular_slash (&k) x (g:complex->complex) z`;
                   `s DELETE (x0:mat2)`; `y:mat2`] CPRODUCT_DELETE_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(s DELETE y) DELETE x0 = (s DELETE x0) DELETE (y:mat2)`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:mat2`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]) in
  let NM_INV = prove
   (`!G H k (f:complex->complex) g (s:mat2->bool) x0 h z.
       G subgroup_of modular_group /\ H subgroup_of modular_group /\
           G SUBSET H /\
       modular_form k G f /\ modular_form k G g /\
       FINITE s /\ s SUBSET H /\
       (!h. h IN H
        ==> ?x. x IN s /\ ring_matrix_mul integer_ring h (mat2_adj x) IN G) /\
       (!x y. x IN s /\ y IN s /\
        ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y) /\
       (!h z. h IN H /\ z IN upper_halfplane
              ==> modular_slash (&k) h f z * g z =
                  f z * modular_slash (&k) h g z) /\
       x0 IN s /\ x0 IN G /\ h IN H /\ z IN upper_halfplane
       ==> modular_slash (&(CARD s * k)) h
           (\z. cproduct s
            (\x. modular_slash (&k) x (if x = x0 then f else g) z)) z =
           cproduct s (\x. modular_slash (&k) x (if x = x0 then f else g) z)`,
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
    SUBGOAL_THEN `!x. x IN group_carrier modular_group
        <=> ring_matrix_det integer_ring x = &1` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `!w t. w IN G /\ t IN upper_halfplane
                        ==> modular_slash (&k) w f t =
                            (f:complex->complex) t /\
                            modular_slash (&k) w g t = (g:complex->complex) t`
    ASSUME_TAC THENL
     [UNDISCH_TAC `modular_form k G (f:complex->complex)` THEN
      UNDISCH_TAC `modular_form k G (g:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?sig. !x. x IN s
                ==> sig x IN s /\
                    ring_matrix_mul integer_ring
                        (ring_matrix_mul integer_ring x h) (mat2_adj (sig x))
                            IN G`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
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
          ==> modular_slash (&k) (ring_matrix_mul integer_ring x (h:mat2))
              (if x = x0 then f else g) z =
              modular_slash (&k) (sig x) (if x = x0 then f else g) (z:complex)`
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
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `cproduct s
        (\x. modular_slash (&k) (ring_matrix_mul integer_ring x (h:mat2))
         (if x = x0 then f else g) (z:complex))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[SLASH_CPRODUCT; ETA_AX; ASSUME `FINITE(s:mat2->bool)`] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SLASH_MUL THEN
      ASM_SIMP_TAC[INT_LT_01];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `cproduct s
        (\x. modular_slash (&k) ((sig:mat2->mat2) x) (if x = x0 then f else g)
         (z:complex))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `cproduct s
        (\y. modular_slash (&k) y (if y = (sig:mat2->mat2) x0 then f else g)
         (z:complex))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`sig:mat2->mat2`;
                     `\y. modular_slash (&k) y
                         (if y = (sig:mat2->mat2) x0 then f else g)
                            (z:complex)`;
                     `s:mat2->bool`] CPRODUCT_IMAGE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `(sig:mat2->mat2) x = sig x0 <=> x = x0`
        (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NM_SWAP THEN
    MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `H:mat2->bool`] THEN
    ASM_SIMP_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN H /\
      H SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `H subgroup_of modular_group` THEN
    SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x0:mat2. x0 IN s /\ x0 IN G` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `?x0. x0 IN s /\
    ring_matrix_mul integer_ring (ring_matrix_1 integer_ring) (mat2_adj x0) IN
        G`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:mat2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `G subgroup_of modular_group` THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN ASM_MESON_TAC[MAT2_ADJ_ADJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `mf_norm k s f =
                (\z. cproduct s
                 (\x. modular_slash (&k) x (f:complex->complex) z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; mf_norm]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `s:mat2->bool`;
                 `\x:mat2. modular_slash (&k) x (f:complex->complex)`]
                 NM_CPROD_MF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC NM_MFX THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE) THEN
  REWRITE_TAC[MODULAR_FORM; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `H:mat2->bool`; `k:num`;
                 `f:complex->complex`; `f:complex->complex`; `s:mat2->bool`;
                 `x0:mat2`; `A:mat2`; `z:complex`] NM_INV) THEN
  ASM_REWRITE_TAC[COND_ID; COMPLEX_MUL_SYM]);;

let MODULAR_FORM_NORM_EQ_ZERO_IFF = prove
 (`!G H k (f:complex->complex) s.
     G subgroup_of modular_group /\ H subgroup_of modular_group /\
         G SUBSET H /\
     modular_form k G f /\ FINITE s /\ s SUBSET H /\
     (!h. h IN H
      ==> ?x. x IN s /\ ring_matrix_mul integer_ring h (mat2_adj x) IN G) /\
     (!x y. x IN s /\ y IN s /\
      ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y)
     ==> ((!z. z IN upper_halfplane ==> mf_norm k s f z = Cx(&0)) <=>
         (!z. z IN upper_halfplane ==> f z = Cx(&0)))`,
  let NZ_MFX = prove
   (`!k G (f:complex->complex) X.
       G subgroup_of modular_group /\ modular_form k G f /\
           X IN group_carrier modular_group
       ==> modular_form k {} (modular_slash (&k) X f)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; SL2Z_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `{}:mat2->bool`; `X:mat2`;
                   `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SL2Z_DET_POS; EMPTY_SUBSET; NOT_IN_EMPTY];
      ASM_SIMP_TAC[]]) in
  let NZ_MUL0 = prove
   (`!f g (a:complex->bool).
       open a /\ connected a /\ f holomorphic_on a /\ g holomorphic_on a /\
       (!z. z IN a ==> f z * g z = Cx(&0))
       ==> (!z. z IN a ==> f z = Cx(&0)) \/ (!z. z IN a ==> g z = Cx(&0))`,
    (* FLT/mf_gamma0.ml *)
    ACCEPT_TAC HOLOMORPHIC_MUL_EQ_0) in
  let NZ_CPROD0 = prove
   (`!(a:complex->bool) (ff:A->complex->complex) s.
       FINITE s /\ open a /\ connected a /\ ~(a = {}) /\
       (!x. x IN s ==> ff x holomorphic_on a) /\
       (!z. z IN a ==> cproduct s (\x. ff x z) = Cx(&0))
       ==> ?x. x IN s /\ !z. z IN a ==> ff x z = Cx(&0)`,
    GEN_TAC THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> p ==> q ==> r`] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[CPRODUCT_CLAUSES; NOT_IN_EMPTY; IN_INSERT] THEN CONJ_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN SET_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `t:A->bool`] THEN STRIP_TAC THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(ff:A->complex->complex) y`;
                   `\z. cproduct t (\x. (ff:A->complex->complex) x z)`;
                   `a:complex->bool`] NZ_MUL0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MESON_TAC[]) in
  let NZ_SLASH0 = prove
   (`!k A (f:complex->complex).
       A IN group_carrier modular_group /\
           (!z. z IN upper_halfplane ==> modular_slash (&k) A f z = Cx(&0))
       ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
    (* FLT/mf_gamma0.ml *)
    ACCEPT_TAC SLASH_EQ_0) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN H /\
      H SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `H subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x0:mat2. x0 IN s` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
           [`upper_halfplane`; `\x:mat2. modular_slash (&k) x
            (f:complex->complex)`;
                   `s:mat2->bool`] NZ_CPROD0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
      BETA_TAC THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ii` THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II] THEN REAL_ARITH_TAC;
        X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `f:complex->complex`;
                       `x:mat2`] NZ_MFX) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[MODULAR_FORM]];
        ASM_MESON_TAC[mf_norm]];
      ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `x:mat2` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NZ_SLASH0 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `x:mat2`] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[mf_norm; CPRODUCT_EQ_0] THEN
    EXISTS_TAC `x0:mat2` THEN ASM_REWRITE_TAC[SLASH_APPLY] THEN
    SUBGOAL_THEN `fractional_linear x0 z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SL2Z_DET_POS THEN ASM SET_TAC[];
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]]);;

let MODULAR_FORM_NORM_NE_ZERO = prove
 (`!G H k (f:complex->complex) s.
     G subgroup_of modular_group /\ H subgroup_of modular_group /\
         G SUBSET H /\
     modular_form k G f /\ FINITE s /\ s SUBSET H /\
     (!h. h IN H
      ==> ?x. x IN s /\ ring_matrix_mul integer_ring h (mat2_adj x) IN G) /\
     (!x y. x IN s /\ y IN s /\
      ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y) /\
     ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
     ==> ~(!z. z IN upper_halfplane ==> mf_norm k s f z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_FORM_NORM_EQ_ZERO_IFF) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A form of weight 0 for a subgroup G of SL(2,Z) of finite index is         *)
(* constant on the upper half-plane: the norm of f - f(ii) to level one      *)
(* is a constant (by                                                         *)
(* LEVEL_ONE_WEIGHT_ZERO_CONST) that vanishes at ii, so f - f(ii) vanishes.  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_EQ_CONST_OF_WEIGHT_ZERO = prove
 (`!G (f:complex->complex) s.
     G subgroup_of modular_group /\ modular_form 0 G f /\
     FINITE s /\ s SUBSET group_carrier modular_group /\
     (!h. h IN group_carrier modular_group
      ==> ?x. x IN s /\ ring_matrix_mul integer_ring h (mat2_adj x) IN G) /\
     (!x y. x IN s /\ y IN s /\
      ring_matrix_mul integer_ring x (mat2_adj y) IN G ==> x = y)
     ==> ?c. !z. z IN upper_halfplane ==> f z = c`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `(f:complex->complex) ii` THEN
  ABBREV_TAC `g = \z. (f:complex->complex) z - f ii` THEN
  SUBGOAL_THEN `modular_form 0 G (g:complex->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC MODULAR_FORM_SUB THEN
    ASM_REWRITE_TAC[MODULAR_FORM_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `ii IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier modular_group subgroup_of
      modular_group` ASSUME_TAC THENL
   [MP_TAC(ISPEC `modular_group` CARRIER_SUBGROUP_OF) THEN
    REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN group_carrier modular_group /\
      G SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `G subgroup_of modular_group` THEN
    UNDISCH_TAC `group_carrier modular_group subgroup_of modular_group` THEN
    SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x0:mat2. x0 IN s /\ x0 IN G` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `?x0. x0 IN s /\
    ring_matrix_mul integer_ring (ring_matrix_1 integer_ring) (mat2_adj x0) IN
        G`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:mat2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `G subgroup_of modular_group` THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN ASM_MESON_TAC[MAT2_ADJ_ADJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`G:mat2->bool`; `group_carrier modular_group`; `0`;
          `g:complex->complex`;
                 `s:mat2->bool`] MODULAR_FORM_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex` o
              MATCH_MP LEVEL_ONE_WEIGHT_ZERO_CONST) THEN
  SUBGOAL_THEN `c = Cx(&0)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[mf_norm; CPRODUCT_EQ_0] THEN
    EXISTS_TAC `x0:mat2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `modular_slash (&0) x0 (g:complex->complex) ii =
        g ii` SUBST1_TAC THENL
     [ASM_SMT_TAC[MODULAR_FORM]; ALL_TAC] THEN
    EXPAND_TAC "g" THEN REWRITE_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`G:mat2->bool`; `group_carrier modular_group`; `0`;
          `g:complex->complex`;
                 `s:mat2->bool`] MODULAR_FORM_NORM_EQ_ZERO_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXPAND_TAC "g" THEN BETA_TAC THEN REWRITE_TAC[COMPLEX_SUB_0]);;

(* ------------------------------------------------------------------------- *)
(* The slash of a form for Gamma_H(N,H) by an element of Gamma0(N) is again  *)
(* a form for Gamma_H(N,H) (Gamma0(N) normalizes Gamma_H(N,H)).              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMAH_SLASH_GAMMA0 = prove
 (`!N H k (f:complex->complex) s.
     modular_form k (gammaH N H) f /\ s IN congruence_subgroup_0 N
     ==> modular_form k (gammaH N H) (modular_slash (&k) s f)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!s A. s IN congruence_subgroup_0 N /\ A IN gammaH N H
          ==> ?B. B IN gammaH N H /\
              ring_matrix_mul integer_ring s A =
                  ring_matrix_mul integer_ring B s`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMAH] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                         `p:int`; `q:int`; `r:int`; `t:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (ring_mat2 a b c d) (ring_mat2 p q r t))
                         (mat2_adj (ring_mat2 a b c d))` THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; IN_GAMMAH; injectivity
                "mat2"] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
      UNDISCH_TAC `(p:int) * t - q * r = &1` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `&N divides (c:int)` THEN
      UNDISCH_TAC `&N divides (r:int)` THEN
      CONV_TAC INTEGER_RULE;
      EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((t:int) == &h) (mod &N)` THEN
      UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
      UNDISCH_TAC `&N divides (c:int)` THEN
      UNDISCH_TAC `&N divides (r:int)` THEN
      CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `gammaH N H`; `gammaH N H`; `s:mat2`;
                 `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN
    ASM_MESON_TAC[SL2Z_DET_POS; GAMMA0_SUBSET_SL2Z; SUBSET];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

(* For a prime l not dividing N, T_l in its Gamma_H(N,H) form preserves      *)
(* invariance under Gamma_H(N,H): U_l f plus f slashed by R * diag(l,1),     *)
(* where R in Gamma0(N) has lower-right entry l modulo N. The local lemmas:  *)
(* the matrices r(M) * M (r(diag(l,1)) = R, else the identity) for M in the  *)
(* Hermite normal forms of determinant l have upper-left entry 1 modulo N,   *)
(* and hact permutes them up to left factors in Gamma_H(N,H).                *)

let UOP_ADD_SLASH_INVARIANT_GAMMAH =
  let GAMMAH_DELTA_CONJ = prove
   (`!N H l X Y A h.
          coprime(l,N) /\
          ring_matrix_det integer_ring X = &l /\ &N divides X$2$1 /\
              (X$1$1 == &1) (mod &N) /\
          ring_matrix_det integer_ring Y = &l /\ &N divides Y$2$1 /\
              (Y$1$1 == &1) (mod &N) /\
          A IN gammaH N H /\ h IN group_carrier modular_group /\
              ring_matrix_mul integer_ring X A =
                  ring_matrix_mul integer_ring h Y
          ==> h IN gammaH N H`,
    REPEAT GEN_TAC THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,t))
     [`h:mat2`; `A:mat2`; `Y:mat2`; `X:mat2`] THEN
    REWRITE_TAC[FORALL_MAT2; gammaH; IN_ELIM_THM;
                IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_MODULAR_GROUP_MAT2;
                num_coprime;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`x1:int`; `x2:int`; `x3:int`; `x4:int`; `y1:int`; `y2:int`; `y3:int`;
      `y4:int`; `a1:int`; `b1:int`; `c1:int`; `d1:int`; `h1:int`; `h2:int`;
      `h3:int`; `h4:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `&l * (h3:int) = (x3 * a1 + x4 * c1) * y4 - (x3 * b1 + x4 * d1) * y3 /\
      &l * (h4:int) = (x3 * b1 + x4 * d1) * y1 - (x3 * a1 + x4 * c1) * y2`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(y1:int) * y4 - y2 * y3 = &l`;
        `(x3:int) * a1 + x4 * c1 = h3 * y1 + h4 * y3`;
        `(x3:int) * b1 + x4 * d1 = h3 * y2 + h4 * y4`] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`coprime(&l:int,&N)`; `&N divides (x3:int)`; `&N divides (y3:int)`;
        `&N divides (c1:int)`;
        `&l * (h3:int) =
         (x3 * a1 + x4 * c1) * y4 - (x3 * b1 + x4 * d1) * y3`] THEN
      CONV_TAC INTEGER_RULE;
      EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(&l * (h4:int) == &l * &h) (mod &N)` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(x1:int == &1) (mod &N)`; `(x1:int) * x4 - x2 * x3 = &l`;
          `&N divides (x3:int)`; `&N divides (c1:int)`;
          `(y1:int == &1) (mod &N)`; `(d1:int == &h) (mod &N)`;
          `&l * (h4:int) =
           (x3 * b1 + x4 * d1) * y1 - (x3 * a1 + x4 * c1) * y2`] THEN
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `coprime(&l:int,&N)` THEN CONV_TAC INTEGER_RULE]]) in
  let TW_DELTA = prove
   (`!N l R M.
          prime l /\ R IN congruence_subgroup_0 N /\ (R$2$2 == &l) (mod &N) /\
              M IN hecke_matrices l
          ==> ring_matrix_det integer_ring
              (ring_matrix_mul integer_ring
               (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                                  else ring_matrix_1 integer_ring) M) = &l /\
              &N divides
                  (ring_matrix_mul integer_ring
                   (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                                    else ring_matrix_1 integer_ring) M)$2$1 /\
              ((ring_matrix_mul integer_ring
                (if M =
                 (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R else ring_matrix_1
                     integer_ring)
                         M)$1$1 == &1) (mod &N)`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `prime l` THEN
    ASM_SIMP_TAC[HNF_PRIME] THEN
    REWRITE_TAC[IN_INSERT] THEN
    ASM_CASES_TAC `(M:mat2) = (ring_mat2 (&l) (&0) (&0) (&1):mat2)` THEN
    ASM_REWRITE_TAC[] THENL
     [SPEC_TAC(`R:mat2`,`R:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INTEGER_MATRIX_MUL_MAT2; INTEGER_MATRIX_DET_MAT2;
                  RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
        UNDISCH_TAC `&N divides (c:int)` THEN CONV_TAC INTEGER_RULE;
        MAP_EVERY UNDISCH_TAC
         [`(a:int) * d - b * c = &1`; `&N divides (c:int)`;
          `(d:int == &l) (mod &N)`] THEN
        CONV_TAC INTEGER_RULE];
      REWRITE_TAC[INTEGER_MATRIX_MUL_LID; IN_UPMATS] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
      CONV_TAC INTEGER_RULE]) in
  let TWIST_HACT_GAMMAH = prove
   (`!N H l R A M.
          prime l /\ ~(l divides N) /\ R IN congruence_subgroup_0 N /\
          (R$2$2 == &l) (mod &N) /\ A IN gammaH N H /\ M IN hecke_matrices l
          ==> ?h. h IN gammaH N H /\
                  ring_matrix_mul integer_ring
                      (ring_matrix_mul integer_ring
                       (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                                      else ring_matrix_1 integer_ring) M) A =
                  ring_matrix_mul integer_ring h
                      (ring_matrix_mul integer_ring
                       (if hact l A M = (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                        then R else ring_matrix_1 integer_ring)
                                            (hact l A M))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l,N)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(A:mat2) IN congruence_subgroup_0 N` ASSUME_TAC THENL
     [UNDISCH_TAC `(A:mat2) IN gammaH N H` THEN SIMP_TAC[gammaH; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group /\
        (R:mat2) IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `A:mat2`; `M:mat2`] HACT) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`hact l A M`,`M':mat2`) THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h0:mat2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`N:num`; `l:num`; `R:mat2`; `M':mat2`] TW_DELTA) THEN
    MP_TAC(SPECL [`N:num`; `l:num`; `R:mat2`; `M:mat2`] TW_DELTA) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(if (M:mat2) =
       (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R else ring_matrix_1
           integer_ring) IN
           group_carrier modular_group /\
      (if (M':mat2) =
       (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R else ring_matrix_1
           integer_ring) IN
           group_carrier modular_group`
    MP_TAC THENL
     [REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z]; ALL_TAC] THEN
    SPEC_TAC(`if (M':mat2) =
             (ring_mat2 (&l) (&0) (&0) (&1):mat2) then (R:mat2) else
                 ring_matrix_1
                 integer_ring`,`r':mat2`) THEN
    SPEC_TAC(`if (M:mat2) =
             (ring_mat2 (&l) (&0) (&0) (&1):mat2) then (R:mat2) else
                 ring_matrix_1
                 integer_ring`,`r:mat2`) THEN
    REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring (mat2_adj r')
        (ring_matrix_mul integer_ring r' (M':mat2)) = M'` ASSUME_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
      SUBGOAL_THEN `ring_matrix_det integer_ring (r':mat2) =
          &1` ASSUME_TAC THENL
       [UNDISCH_TAC `(r':mat2) IN group_carrier modular_group` THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
        ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_matrix_mul integer_ring (r:mat2) M)
         (A:mat2) =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring r h0)
           (mat2_adj r')) (ring_matrix_mul integer_ring r' M')`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (r:mat2) h0) (mat2_adj r')` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMAH_DELTA_CONJ THEN
    MAP_EVERY EXISTS_TAC
     [`l:num`; `ring_matrix_mul integer_ring (r:mat2) (M:mat2)`;
      `ring_matrix_mul integer_ring (r':mat2) (M':mat2)`; `A:mat2`] THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z]) in
  let TWIST_SLASH_GAMMAH = prove
   (`!N H k l f R A M z.
          prime l /\ ~(l divides N) /\ R IN congruence_subgroup_0 N /\
          (R$2$2 == &l) (mod &N) /\
          (!B w. B IN gammaH N H /\ w IN upper_halfplane
           ==> modular_slash (&k) B f w = f w) /\
          A IN gammaH N H /\ M IN hecke_matrices l /\ z IN upper_halfplane
          ==> modular_slash (&k) A
              (modular_slash (&k)
               (ring_matrix_mul integer_ring
                (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                 else ring_matrix_1 integer_ring) M) f) z =
              modular_slash (&k)
                  (ring_matrix_mul integer_ring
                   (if hact l A M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                                            else ring_matrix_1 integer_ring)
                                                (hact l A M)) f z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(A:mat2) IN congruence_subgroup_0 N` ASSUME_TAC THENL
     [UNDISCH_TAC `(A:mat2) IN gammaH N H` THEN SIMP_TAC[gammaH; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `H:num->bool`; `l:num`; `R:mat2`; `A:mat2`;
                  `M:mat2`] TWIST_HACT_GAMMAH) THEN
    MP_TAC(SPECL [`l:num`; `A:mat2`; `M:mat2`] HACT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`N:num`; `l:num`; `R:mat2`; `hact l A M`] TW_DELTA) THEN
    MP_TAC(SPECL [`N:num`; `l:num`; `R:mat2`; `M:mat2`] TW_DELTA) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_matrix_mul integer_ring
             (if hact l A M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                        else ring_matrix_1 integer_ring)
                            (hact l A M)`,`Y:mat2`) THEN
    SPEC_TAC(`ring_matrix_mul integer_ring
             (if M =
              (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R else ring_matrix_1
                  integer_ring) M`,
             `X:mat2`) THEN
    REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [UNDISCH_TAC `(h:mat2) IN gammaH N H` THEN
      SIMP_TAC[gammaH; IN_ELIM_THM] THEN
      MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < ring_matrix_det integer_ring (A:mat2) /\
         &0 < ring_matrix_det integer_ring (X:mat2) /\
             &0 < ring_matrix_det integer_ring (h:mat2) /\
      &0 < ring_matrix_det integer_ring (Y:mat2)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
      ASM_SMT_TAC[SL2Z_DET_POS; LT_NZ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
    GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN
    SUBGOAL_THEN `fractional_linear Y z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SLASH_APPLY]) in
  prove
   (`!N H k l f R A z.
          prime l /\ ~(l divides N) /\ R IN congruence_subgroup_0 N /\
          (R$2$2 == &l) (mod &N) /\
          (!B w. B IN gammaH N H /\ w IN upper_halfplane
           ==> modular_slash (&k) B f w = f w) /\
          A IN gammaH N H /\ z IN upper_halfplane
          ==> modular_slash (&k) A (\w. uop l k f w +
                                Cx(&l) pow (k - 1) *
                                modular_slash (&k)
                                    (ring_matrix_mul integer_ring R
                                     (ring_mat2 (&l) (&0) (&0) (&1):mat2)) f w)
                                         z =
              uop l k f z +
              Cx(&l) pow (k - 1) *
              modular_slash (&k)
                  (ring_matrix_mul integer_ring R
                   (ring_mat2 (&l) (&0) (&0) (&1):mat2)) f z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [UNDISCH_TAC `(A:mat2) IN gammaH N H` THEN
      SIMP_TAC[gammaH; IN_ELIM_THM] THEN
      MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. uop l k f w +
          Cx(&l) pow (k - 1) *
              modular_slash (&k)
                  (ring_matrix_mul integer_ring R
                   (ring_mat2 (&l) (&0) (&0) (&1):mat2)) f w =
          Cx(&l) pow (k - 1) *
          vsum (hecke_matrices l)
              (\M. modular_slash (&k)
               (ring_matrix_mul integer_ring
                (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                                        then R else
                                                            ring_matrix_1
                                                                integer_ring)
                                                                    M) f w)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `~((ring_mat2 (&l) (&0) (&0) (&1):mat2) IN upmats l)`
      ASSUME_TAC
      THENL
       [REWRITE_TAC[IN_UPMATS; MAT2_EQ; INT_OF_NUM_EQ] THEN
        ASM_MESON_TAC[PRIME_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[HNF_PRIME; VSUM_CLAUSES; FINITE_UPMATS] THEN
      REWRITE_TAC[uop] THEN
      SUBGOAL_THEN
       `vsum (upmats l)
          (\M. modular_slash (&k)
           (ring_matrix_mul integer_ring
            (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                                             else ring_matrix_1 integer_ring)
                                                 M) f w) =
        vsum (upmats l) (\M. modular_slash (&k) M f w)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
        BETA_TAC THEN
        SUBGOAL_THEN `~((M:mat2) = (ring_mat2 (&l) (&0) (&0) (&1):mat2))`
         (fun th -> REWRITE_TAC[th; INTEGER_MATRIX_MUL_LID]) THEN
        ASM_MESON_TAC[];
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `Cx(&l) pow (k - 1) *
      vsum (hecke_matrices l)
          (\M. modular_slash (&k) A
           (modular_slash (&k)
            (ring_matrix_mul integer_ring
             (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                                        then R else
                                                            ring_matrix_1
                                                                integer_ring)
                                                                    M) f) z)`
                                                                    THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SLASH_APPLY] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
      REWRITE_TAC[COMPLEX_MUL_AC];
      AP_TERM_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (hecke_matrices l)
       ((\M. modular_slash (&k)
         (ring_matrix_mul integer_ring
          (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                                           else ring_matrix_1 integer_ring) M)
                                               f z) o hact l A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN MATCH_MP_TAC TWIST_SLASH_GAMMAH THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `H:num->bool`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`hact l A`;
        `\M. modular_slash (&k)
            (ring_matrix_mul integer_ring
             (if M = (ring_mat2 (&l) (&0) (&0) (&1):mat2) then R
                                           else ring_matrix_1 integer_ring) M)
                                               f z`;
        `hecke_matrices l`] VSUM_IMAGE) THEN
      ASM_SIMP_TAC[FINITE_HECKE_MATRICES; HACT_PERMUTES] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[HACT_INJ]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[]]);;
