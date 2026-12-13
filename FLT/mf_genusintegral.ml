(* ========================================================================= *)
(* The interface is saved after the needs lines, then prioritize_num(),      *)
(* prioritize_real() and prioritize_complex() are called, and the saved      *)
(* interface is restored at the end of the file, so that its terms parse     *)
(* alike whatever numeral priority was set before.                           *)
(* ========================================================================= *)
(* ========================================================================= *)
(* The integral structure of S_2(Gamma0(N)) from GENUS_LB, with GENUS_LB     *)
(* (gamma0_genus_formula_le_dim_s2, mf_parlattice.ml) as its only            *)
(* hypothesis.                                                               *)
(*                                                                           *)
(*   HECKEOPS_CONJFORM: the reflected conjugate conjform f (z) =             *)
(*   cnj(f(-cnj z)) of f in S_2(Gamma0(N)) commutes on the upper half plane  *)
(*   with every member of heckeops N.                                        *)
(*                                                                           *)
(*   GAMMA0_HECKEOPS_INTEGER_RELATION_GENUS_LB: under GENUS_LB a nonzero     *)
(*   complex relation among members of heckeops N on S_2(Gamma0(N)) gives    *)
(*   a nonzero integer one.                                                  *)
(*                                                                           *)
(*   GAMMA0_HECKE_SUBRING_LINEAR_INDEPENDENT_GENUS_LB: under GENUS_LB,       *)
(*   elements of the ring of a Hecke family that are linearly independent    *)
(*   over Z are linearly independent over C; hence gamma0_hecke_zc           *)
(*   (GAMMA0_GENUS_LB_HECKE_ZC).                                             *)
(*                                                                           *)
(*   GAMMA0_INTEGRAL_STRUCTURE_GENUS_LB:                                     *)
(*   GENUS_LB implies gamma0_integral_structure N 2.                         *)
(*                                                                           *)
(* Z-to-C. Let w_k be integer-valued parabolic homomorphisms that span all   *)
(* of them (GAMMA0_PARABOLIC_HOMS_INTEGER_SPAN), each eperiod F_k + cnj o    *)
(* eperiod G_k under GENUS_LB, and M_j the integer matrices of s_j on        *)
(* periods at the generators (HECKEOPS_MATRIX). The vectors v_j(k,g) = sum_h *)
(* M_j(g,h) w_k(h) are integral. A complex relation c among the s_j and its  *)
(* conjugate relation (HECKEOPS_RELATION_CNJ, through conjform) give sum_j   *)
(* c_j v_j = 0 (HECKEOPS_RELATION_EPERIOD), so the v_j satisfy an integer    *)
(* relation m (COMPLEX_RELATION_INTEGER). Since eperiod f is a combination   *)
(* of the w_k, the periods of sum_j m_j s_j f at the generators vanish, and  *)
(* sum_j m_j s_j f = 0 (EPERIOD_GENS_INJECTIVE).                             *)
(*                                                                           *)
(* Integral structure. Let B be a finite Z-spanning set of the Hecke ring    *)
(* (GAMMA0_HECKE_SUBRING_FINITE). The integer relations among the members of *)
(* B form an integer system, and INTEGER_LINEAR_SYSTEM_SPAN gives integer    *)
(* solutions y_1, ..., y_n that span the complex ones. Each y_k extends to a *)
(* Z-linear functional on the ring                                           *)
(* (GAMMA0_HECKE_SUBRING_FUNCTIONAL_OF_VALUES), which is x |-> a(1) of x f_k *)
(* for a cusp form f_k (GAMMA0_HECKE_SUBRING_FUNCTIONAL_FORM under           *)
(* gamma0_hecke_zc); a(n) of f_k = a(1) of s_n f_k (GAMMA0_HECKEOPS_QCOEFF)  *)
(* is an integer. For f in S_2, (a(1) of b f)_b is a complex solution sum_k  *)
(* c_k y_k, and comparing coefficients gives f = sum_k c_k f_k.              *)
(* ========================================================================= *)

needs "FLT/mf_parlattice.ml";;
needs "FLT/mf_heckeduality.ml";;

let mf_genusintegral_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The reflected conjugate f*(z) = cnj f(-cnj z) commutes with the Hecke     *)
(* operators on S_2(Gamma0(N)), so complex relations among them come with    *)
(* their conjugates.                                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONJFORM = prove
 (`!n f. ~(n = 0) /\ qexp1 f
         ==> !z. z IN upper_halfplane
                 ==> conjform (hecke n 2 f) z = hecke n 2 (conjform f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g:complex->complex. heckew (\j. Cx(&1)) n 2 g = hecke n 2 g`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; heckew; hecke; COMPLEX_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\j:num. Cx(&1)`; `n:num`; `2`; `f:complex->complex`]
    HECKEW_CONJFORM) THEN
  ASM_REWRITE_TAC[CNJ_CX; ARITH] THEN MESON_TAC[]);;

let UOP_CONJFORM =
  let qexp1_uop = prove
   (`!p k f. ~(p = 0) /\ 1 <= k /\ qexp1 f ==> qexp1 (uop p k f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `k:num`; `f:complex->complex`]
      UOP_QCOEFF_QEXP1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[qexp1] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN
    ASM_REWRITE_TAC[GSYM qexp1]) in
  prove
 (`!p f. ~(p = 0) /\ qexp1 f
         ==> !z. z IN upper_halfplane
                 ==> conjform (uop p 2 f) z = uop p 2 (conjform f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:complex->complex` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (uop p 2 f) /\ qexp1 (uop p 2 (conjform f))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC qexp1_uop THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPEC `uop p 2 f` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC QCOEFF_EQ_QEXP1 THEN REWRITE_TAC[ETA_AX] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[UOP_QCOEFF_QEXP1; ARITH]);;

let HECKEOPS_CONJFORM = prove
 (`!N s. heckeops N s
         ==> !f. cusp_form 2 (congruence_subgroup_0 N) f
                 ==> !z. z IN upper_halfplane
                     ==> conjform (s f) z = s (conjform f) z`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!s. heckeops N s
        ==> heckeops N s /\
            !f. cusp_form 2 (congruence_subgroup_0 N) f
                ==> !z. z IN upper_halfplane
                    ==> conjform (s f) z = s (conjform f) z`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC heckeops_INDUCT THEN CONJ_TAC THENL
   [SIMP_TAC[HECKEOPS_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `!f. cusp_form 2 (congruence_subgroup_0 N) f
      ==> qexp1 f` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_GAMMA0 THEN
    MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_HECKE] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKE_CONJFORM) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_UOP] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] UOP_CONJFORM) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_SUB] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `conjform (\z. (s1:(complex->complex)->complex->complex) f z -
                    s2 f z) z =
      conjform (s1 f) z - conjform (s2 f) z`
    SUBST1_TAC THENL
     [REWRITE_TAC[conjform; CNJ_SUB]; ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_COMPOSE] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
                    ((s2:(complex->complex)->complex->complex) f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_CUSP) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(s1:(complex->complex)->complex->complex)
        (conjform ((s2:(complex->complex)->complex->complex) f)) z` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKEOPS_UHP_EQ) THEN
    EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[]]);;

let HECKEOPS_RELATION_CNJ =
  let cusp_form_gamma0_conjform = prove
   (`!k N f. cusp_form k (congruence_subgroup_0 N) f
    ==> cusp_form k (congruence_subgroup_0 N) (conjform f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
     [MATCH_MP_TAC QEXP1_GAMMA0 THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
      ALL_TAC] THEN
    UNDISCH_TAC `cusp_form k (congruence_subgroup_0 N) f` THEN
    REWRITE_TAC[CUSP_FORM] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CONJFORM_HOLOMORPHIC];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[SLASH_CONJFORM] THEN REWRITE_TAC[conjform] THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[MAT2_REFL_IN_GAMMA0; UHP_NEG_CNJ];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[SLASH_CONJFORM] THEN MATCH_MP_TAC VANISHING_CONJFORM THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MAT2_REFL_IN_SL2Z]]) in
  prove
 (`!N (J:K->bool) (s:K->(complex->complex)->complex->complex) c.
        FINITE J /\ (!j. j IN J ==> heckeops N (s j)) /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum J (\j. c j * s j f z) = Cx(&0))
        ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
            z IN upper_halfplane
                  ==> vsum J (\j. cnj(c j) * s j f z) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`conjform (f:complex->complex)`; `--cnj(z:complex)`]) THEN
  ASM_SIMP_TAC[cusp_form_gamma0_conjform; UHP_NEG_CNJ] THEN
  DISCH_THEN(MP_TAC o AP_TERM `cnj:complex->complex`) THEN
  ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL; CNJ_CX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`N:num`; `(s:K->(complex->complex)->complex->complex) j`]
    HECKEOPS_CONJFORM) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `--cnj(z:complex)` o C MATCH_MP
    (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)) THEN
  ASM_REWRITE_TAC[UHP_NEG_CNJ] THEN
  REWRITE_TAC[conjform; CNJ_NEG; CNJ_CNJ; COMPLEX_NEG_NEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[CNJ_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* Z-to-C independence in the Hecke ring under GENUS_LB: a complex relation  *)
(* among Hecke operators on S_2(Gamma0(N)) gives an integer one, through the *)
(* integer-valued parabolic homomorphisms.                                   *)
(* ------------------------------------------------------------------------- *)

let HECKEOPS_RELATION_EPERIOD = prove
 (`!N (J:K->bool) (s:K->(complex->complex)->complex->complex) c f A.
        FINITE J /\ (!j. j IN J ==> heckeops N (s j)) /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum J (\j. c j * s j f z) = Cx(&0)) /\
        cusp_form 2 (congruence_subgroup_0 N) f /\ A IN congruence_subgroup_0 N
        ==> vsum J (\j. c j * eperiod (s j f) A) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. j IN J
                    ==> cusp_form 2 (congruence_subgroup_0 N)
                          ((s:K->(complex->complex)->complex->complex) j f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKEOPS_CUSP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `J:K->bool`;
                 `\j:K. (s:K->(complex->complex)->complex->complex) j f`;
                 `c:K->complex`; `A:mat2`] EPERIOD_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `eperiod (\z. Cx(&0)) A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`;
                   `\j:K. (s:K->(complex->complex)->complex->complex) j f`;
                   `c:K->complex`; `J:K->bool`] CUSP_FORM_VSUM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[CUSP_FORM];
    ASM_SIMP_TAC[EPERIOD_ZERO]]);;

let VSUM_TRIPLE_SWAP = prove
 (`!(J:A->bool) (H:B->bool) (K:C->bool) (a:A->complex) b d e.
        FINITE J /\ FINITE H /\ FINITE K
        ==> vsum J (\j. a j * vsum H (\h. b j h * vsum K (\k. d k * e k h))) =
            vsum K (\k. d k * vsum J (\j. a j * vsum H (\h. b j h * e k h)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum J (\j:A. vsum K (\k:C. vsum H (\h:B.
        (a:A->complex) j * (b:A->B->complex) j h * (d:C->complex) k *
        (e:C->B->complex) k h)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\(h:B) (k:C). (a:A->complex) j * (b:A->B->complex) j h *
                                   (d:C->complex) k * (e:C->B->complex) k h`;
                   `H:B->bool`; `K:C->bool`] VSUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\(j:A) (k:C). vsum (H:B->bool) (\h:B.
        (a:A->complex) j * (b:A->B->complex) j h * (d:C->complex) k *
        (e:C->B->complex) k h)`; `J:A->bool`; `K:C->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:C` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let GAMMA0_HECKEOPS_INTEGER_RELATION_GENUS_LB = prove
 (`!N (J:K->bool) (s:K->(complex->complex)->complex->complex) c.
        ~(N = 0) /\ gamma0_genus_formula_le_dim_s2 N /\ FINITE J /\
        (!j. j IN J ==> heckeops N (s j)) /\
        (?j. j IN J /\ ~(c j = Cx(&0))) /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum J (\j. c j * s j f z) = Cx(&0))
        ==> ?m. (!j. j IN J ==> integer(m j)) /\
                (?j. j IN J /\ ~(m j = &0)) /\
                (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                 z IN upper_halfplane
                       ==> vsum J (\j. Cx(m j) * s j f z) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "C")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAMMA0GENS) THEN
  SUBGOAL_THEN `!g. g IN gamma0gens N
      ==> g IN congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `J:K->bool`;
                 `s:K->(complex->complex)->complex->complex`;
                 `c:K->complex`] HECKEOPS_RELATION_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "C2") THEN
  MP_TAC(SPEC `N:num` GAMMA0_PARABOLIC_HOMS_INTEGER_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:num->mat2->real`
    (CONJUNCTS_THEN2 (LABEL_TAC "W") (LABEL_TAC "WS")))) THEN
  SUBGOAL_THEN
   `?(fp:num->complex->complex) (gp:num->complex->complex).
       !k. k IN 1..n
           ==> cusp_form 2 (congruence_subgroup_0 N) (fp k) /\
               cusp_form 2 (congruence_subgroup_0 N) (gp k) /\
               !A. A IN congruence_subgroup_0 N
                   ==> Cx((w:num->mat2->real) k A) =
                       eperiod (fp k) A + cnj(eperiod (gp k) A)`
  (X_CHOOSE_THEN `fp:num->complex->complex`
    (X_CHOOSE_THEN `gp:num->complex->complex` (LABEL_TAC "FG"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. !j. j IN J
            ==> !f g. cusp_form 2 (congruence_subgroup_0 N) f /\
                g IN gamma0gens N
                      ==> eperiod ((s:K->(complex->complex)->complex->complex)
                                     j f) g =
                          vsum (gamma0gens N)
                            (\h. Cx(real_of_int
                                     ((M:K->mat2->mat2->int) j g h)) *
                                 eperiod f h)`
  (X_CHOOSE_THEN `M:K->mat2->mat2->int` (LABEL_TAC "M")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC HECKEOPS_MATRIX THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j f g. j IN J /\ cusp_form 2 (congruence_subgroup_0 N) f /\
       g IN gamma0gens N
            ==> cnj(eperiod ((s:K->(complex->complex)->complex->complex)
                               j f) g) =
                vsum (gamma0gens N)
                  (\h. Cx(real_of_int((M:K->mat2->mat2->int) j g h)) *
                       cnj(eperiod f h))`
  (LABEL_TAC "Mc") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "M" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL; CNJ_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`J:K->bool`;
    `\(j:K) (kg:num#mat2).
        if FST kg IN 1..n /\ SND kg IN gamma0gens N
        then sum (gamma0gens N)
                 (\h. real_of_int((M:K->mat2->mat2->int) j (SND kg) h) *
                      (w:num->mat2->real) (FST kg) h)
        else &0`;
    `c:K->complex`] COMPLEX_RELATION_INTEGER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:K`; `k:num`; `g:mat2`] THEN DISCH_TAC THEN
      ASM_CASES_TAC `k IN 1..n /\ (g:mat2) IN gamma0gens N` THEN
      ASM_REWRITE_TAC[INTEGER_CLOSED] THEN
      MATCH_MP_TAC INTEGER_SUM THEN X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC INTEGER_MUL THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
      USE_THEN "W" (MP_TAC o SPEC `k:num`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `g:mat2`] THEN
    ASM_CASES_TAC `k IN 1..n /\ (g:mat2) IN gamma0gens N` THEN
    ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0; VSUM_0]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `vsum J (\j:K. (c:K->complex) j *
        (eperiod ((s:K->(complex->complex)->complex->complex) j
                    ((fp:num->complex->complex) k)) g +
         cnj(eperiod (s j ((gp:num->complex->complex) k)) g)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "FG" (MP_TAC o C MATCH_MP (ASSUME `k IN 1..n`)) THEN
      STRIP_TAC THEN
      USE_THEN "Mc" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "M" (MP_TAC o C MATCH_MP (ASSUME `(j:K) IN J`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[GSYM VSUM_ADD; GSYM VSUM_CX] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[CX_MUL] THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN ASM_SIMP_TAC[VSUM_ADD] THEN
    SUBGOAL_THEN
     `vsum J (\j:K. (c:K->complex) j *
         cnj(eperiod ((s:K->(complex->complex)->complex->complex) j
                        ((gp:num->complex->complex) k)) g)) =
      cnj(vsum J (\j. cnj(c j) * eperiod (s j (gp k)) g))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL; CNJ_CNJ]; ALL_TAC] THEN
    USE_THEN "FG" (MP_TAC o C MATCH_MP (ASSUME `k IN 1..n`)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `J:K->bool`;
                   `s:K->(complex->complex)->complex->complex`;
                   `c:K->complex`; `(fp:num->complex->complex) k`; `g:mat2`]
      HECKEOPS_RELATION_EPERIOD) THEN
    MP_TAC(ISPECL [`N:num`; `J:K->bool`;
                   `s:K->(complex->complex)->complex->complex`;
                   `\j:K. cnj((c:K->complex) j)`;
                   `(gp:num->complex->complex) k`; `g:mat2`]
      HECKEOPS_RELATION_EPERIOD) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[CNJ_CX; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:K->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "MZ")))) THEN
  EXISTS_TAC `m:K->real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN J ==> cusp_form 2 (congruence_subgroup_0 N)
                     ((s:K->(complex->complex)->complex->complex) j f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKEOPS_CUSP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`;
                 `\z. vsum J (\j:K. Cx((m:K->real) j) *
                       (s:K->(complex->complex)->complex->complex) j f z)`]
    EPERIOD_GENS_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`;
                     `\j:K. (s:K->(complex->complex)->complex->complex) j f`;
                     `\j:K. Cx((m:K->real) j)`; `J:K->bool`]
        CUSP_FORM_VSUM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `J:K->bool`;
                   `\j:K. (s:K->(complex->complex)->complex->complex) j f`;
                   `\j:K. Cx((m:K->real) j)`; `g:mat2`] EPERIOD_VSUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    USE_THEN "WS" (MP_TAC o SPEC `eperiod f`) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`N:num`; `f:complex->complex`] EPERIOD_PARABOLIC_HOM) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `d:num->complex`)] THEN
    TRANS_TAC EQ_TRANS
     `vsum J (\j:K. Cx((m:K->real) j) *
        vsum (gamma0gens N)
          (\h. Cx(real_of_int((M:K->mat2->mat2->int) j g h)) *
               vsum (1..n) (\k. (d:num->complex) k *
                                Cx((w:num->mat2->real) k h))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "M" (MP_TAC o C MATCH_MP (ASSUME `(j:K) IN J`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_TRIPLE_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    REMOVE_THEN "MZ" (MP_TAC o SPEC `(k:num,g:mat2)`) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
    SIMP_TAC[GSYM VSUM_CX; CX_MUL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]);
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]);;

let GAMMA0_HECKE_SUBRING_LINEAR_INDEPENDENT_GENUS_LB = prove
 (`!N Q (J:K->bool) x.
        ~(N = 0) /\ gamma0_hecke_family N Q /\
        gamma0_genus_formula_le_dim_s2 N /\ FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_subring N Q)) /\
        (!m. ring_sum (gamma0_hecke_subring N Q) J
               (\j. ring_mul (gamma0_hecke_subring N Q)
                      (ring_of_int (gamma0_hecke_subring N Q) (m j)) (x j)) =
             ring_0 (gamma0_hecke_subring N Q)
             ==> !j. j IN J ==> m j = &0)
        ==> !c.
            (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
             z IN upper_halfplane
                       ==> vsum J (\j. c j * x j f z) = Cx(&0))
                ==> !j. j IN J ==> c j = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "X") (LABEL_TAC "I")))))) THEN
  X_GEN_TAC `c:K->complex` THEN DISCH_THEN(LABEL_TAC "C") THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:K` STRIP_ASSUME_TAC o
             REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN
   `?s. !j. j IN J
            ==> Q((s:K->(complex->complex)->complex->complex) j) /\
                x j = heckerest N (s j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                   `(x:K->(complex->complex)->complex->complex) j`]
       IN_GAMMA0_HECKE_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J ==> heckeops N ((s:K->(complex->complex)->complex->complex) j)`
  (LABEL_TAC "H") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_HECKE_FAMILY_IN_HECKEOPS THEN
    EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
          ==> vsum J (\j. (c:K->complex) j *
                          (s:K->(complex->complex)->complex->complex) j f z) =
              Cx(&0)`
  (LABEL_TAC "C'") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "C" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[HECKEREST_UHP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `J:K->bool`;
                 `s:K->(complex->complex)->complex->complex`;
                 `c:K->complex`]
    GAMMA0_HECKEOPS_INTEGER_RELATION_GENUS_LB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `j0:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:K->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j1:K` STRIP_ASSUME_TAC)
      (LABEL_TAC "Z")))) THEN
  USE_THEN "I" (MP_TAC o SPEC `\j:K. int_of_real((m:K->real) j)`) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `j1:K` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((m:K->real) j1 = &0)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `integer((m:K->real) j1)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[int_tybij] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[int_of_num_th]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (gamma0_hecke_subring N Q) J
     (\j. ring_mul (gamma0_hecke_subring N Q)
            (ring_of_int (gamma0_hecke_subring N Q)
               (int_of_real((m:K->real) j)))
            (heckerest N
               ((s:K->(complex->complex)->complex->complex) j)))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                 `\j:K. int_of_real((m:K->real) j)`;
                 `s:K->(complex->complex)->complex->complex`; `J:K->bool`]
    GAMMA0_HECKE_SUBRING_SUM_INT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_CLAUSES] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HECKEREST_ZERO] THEN
  REWRITE_TAC[HECKEREST_EQ] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum J (\j:K. Cx((m:K->real) j) *
                  (s:K->(complex->complex)->complex->complex) j f z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[int_tybij];
    USE_THEN "Z" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GAMMA0_GENUS_LB_HECKE_ZC = prove
 (`!N Q (k:K->bool).
        ~(N = 0) /\ gamma0_hecke_family N Q /\
        gamma0_genus_formula_le_dim_s2 N
        ==> gamma0_hecke_zc N Q k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_hecke_zc] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GAMMA0_HECKE_SUBRING_LINEAR_INDEPENDENT_GENUS_LB THEN
  EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral structure of S_2(Gamma0(N)) under GENUS_LB.                  *)
(* ------------------------------------------------------------------------- *)

let VSUM_CX_SWAP = prove
 (`!(s:A->bool) (B:B->bool) (a:A->real) (c:A->B->real) (w:B->complex).
        FINITE s /\ FINITE B
        ==> vsum s (\i. Cx(a i) * vsum B (\b. Cx(c i b) * w b)) =
            vsum B (\b. Cx(sum s (\i. a i * c i b)) * w b)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum s (\i:A. vsum B (\b:B. Cx((a:A->real) i) * Cx((c:A->B->real) i b) *
                               (w:B->complex) b))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\(i:A) (b:B). Cx((a:A->real) i) * Cx((c:A->B->real) i b) *
                                (w:B->complex) b`;
                 `s:A->bool`; `B:B->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VSUM_CX; CX_MUL] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let GAMMA0_HECKE_SUBRING_FUNCTIONAL_OF_VALUES = prove
 (`!N Q (B:((complex->complex)->complex->complex) -> bool) v.
        gamma0_hecke_family N Q /\ FINITE B /\
        B SUBSET ring_carrier(gamma0_hecke_subring N Q) /\
        (!x. x IN ring_carrier(gamma0_hecke_subring N Q)
             ==> ?c. x = ring_sum (gamma0_hecke_subring N Q) B
                           (\b. ring_mul (gamma0_hecke_subring N Q)
                                  (ring_of_int (gamma0_hecke_subring N Q)
                                     (c b))
                                  b)) /\
        (!n. (!b. b IN B ==> integer(n b)) /\
             (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
              z IN upper_halfplane
                    ==> vsum B (\b. Cx(n b) * b f z) = Cx(&0))
             ==> vsum B (\b. Cx(n b) * v b) = Cx(&0))
        ==> ?ev. (!s (m:((complex->complex)->complex->complex) -> int) y.
                    FINITE s /\
                    (!i. i IN s
                         ==> y i IN ring_carrier(gamma0_hecke_subring N Q))
                    ==> ev(ring_sum (gamma0_hecke_subring N Q) s
                             (\i. ring_mul (gamma0_hecke_subring N Q)
                                    (ring_of_int (gamma0_hecke_subring N Q)
                                       (m i))
                                    (y i))) =
                        vsum s (\i. Cx(real_of_int(m i)) * ev(y i))) /\
                 (!b. b IN B ==> ev b = v b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "SP")
     (LABEL_TAC "ORTH"))))) THEN
  SUBGOAL_THEN
   `!c1 c2. (!b:((complex->complex)->complex->complex). b IN B ==>
     integer(c1 b) /\ integer(c2 b)) /\
            (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
             z IN upper_halfplane
                   ==> vsum B (\b. Cx(c1 b) * b f z) =
                       vsum B (\b. Cx(c2 b) * b f z))
            ==> vsum B (\b. Cx(c1 b) *
              (v:((complex->complex)->complex->complex) -> complex) b) =
                vsum B (\b. Cx(c2 b) * v b)`
  (LABEL_TAC "EQ") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ORTH" (MP_TAC o SPEC `\b:((complex->complex)->complex->complex).
      (c1 b - c2 b):real`) THEN
    REWRITE_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
    SIMP_TAC[VSUM_SUB; ASSUME `FINITE(B:((complex->complex)->complex->complex)
      -> bool)`; COMPLEX_SUB_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGER_CLOSED]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:((complex->complex)->complex->complex). b IN B ==> b IN
     ring_carrier(gamma0_hecke_subring N Q)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(gamma0_hecke_subring N Q)
        ==> ?c. !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
            z IN upper_halfplane
                      ==> x f z =
                          vsum B (\b:((complex->complex)->complex->complex).
                            Cx(real_of_int(c b)) * b f z)`
  MP_TAC THENL
   [X_GEN_TAC `x:((complex->complex)->complex->complex)` THEN DISCH_TAC THEN
    USE_THEN "SP" (MP_TAC o C MATCH_MP (ASSUME
      `(x:((complex->complex)->complex->complex)) IN
        ring_carrier(gamma0_hecke_subring N Q)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((complex->complex)->complex->complex) -> int`
      SUBST1_TAC) THEN
    EXISTS_TAC `c:((complex->complex)->complex->complex) -> int` THEN REPEAT
      STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex) ->
      bool`; `B:((complex->complex)->complex->complex) -> bool`;
        `\b:((complex->complex)->complex->complex). b`;
                   `c:((complex->complex)->complex->complex) -> int`;
                     `f:complex->complex`; `z:complex`]
      GAMMA0_HECKE_SUBRING_SUM_INT_APPLY) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `coef:((complex->complex)->complex->complex) ->
    ((complex->complex)->complex->complex) -> int` (LABEL_TAC "COEF")) THEN
  SUBGOAL_THEN
   `!x f z. x IN ring_carrier(gamma0_hecke_subring N Q) /\
            cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
            ==> vsum B (\b:((complex->complex)->complex->complex).
              Cx(real_of_int((coef:((complex->complex)->complex->complex) ->
                ((complex->complex)->complex->complex) -> int) x b)) *
                                b f z) = x f z`
  (LABEL_TAC "COEF'") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "COEF" (MP_TAC o C MATCH_MP (ASSUME
      `(x:((complex->complex)->complex->complex)) IN
        ring_carrier(gamma0_hecke_subring N Q)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "COEF" (K ALL_TAC) THEN
  EXISTS_TAC
   `\x. vsum B (\b:((complex->complex)->complex->complex).
     Cx(real_of_int((coef:((complex->complex)->complex->complex) ->
       ((complex->complex)->complex->complex) -> int) x b)) *
                        (v:((complex->complex)->complex->complex) ->
                          complex) b)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:((complex->complex)->complex->complex) -> bool`;
     `m:((complex->complex)->complex->complex) -> int`;
       `y:((complex->complex)->complex->complex) ->
         ((complex->complex)->complex->complex)`] THEN
    STRIP_TAC THEN
    ABBREV_TAC
     `X = ring_sum (gamma0_hecke_subring N Q) s
            (\i. ring_mul (gamma0_hecke_subring N Q)
                   (ring_of_int (gamma0_hecke_subring N Q)
                     ((m:((complex->complex)->complex->complex) -> int) i))
                   ((y:((complex->complex)->complex->complex) ->
                     ((complex->complex)->complex->complex)) i))` THEN
    SUBGOAL_THEN `(X:((complex->complex)->complex->complex)) IN
      ring_carrier(gamma0_hecke_subring N Q)`
    ASSUME_TAC THENL [EXPAND_TAC "X" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SIMP_TAC[VSUM_CX_SWAP; ASSUME
      `FINITE(s:((complex->complex)->complex->complex) -> bool)`;
             ASSUME `FINITE(B:((complex->complex)->complex->complex) ->
               bool)`] THEN
    USE_THEN "EQ" MATCH_MP_TAC THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGER_SUM THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC INTEGER_MUL THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`s:((complex->complex)->complex->complex) -> bool`;
      `B:((complex->complex)->complex->complex) -> bool`;
                   `\i:((complex->complex)->complex->complex).
                     real_of_int((m:((complex->complex)->complex->complex)
                       -> int) i)`;
                   `\(i:((complex->complex)->complex->complex))
                     (b:((complex->complex)->complex->complex)).
                       real_of_int(coef
                         ((y:((complex->complex)->complex->complex) ->
                           ((complex->complex)->complex->complex)) i) b)`;
                   `\b:((complex->complex)->complex->complex). b
                     (f:complex->complex) (z:complex)`]
      VSUM_CX_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "COEF'" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(X:((complex->complex)->complex->complex)) IN
        ring_carrier(gamma0_hecke_subring N Q)`)
      (CONJ (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)
       (ASSUME `z IN upper_halfplane`)))]) THEN
    EXPAND_TAC "X" THEN
    MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex) ->
      bool`; `s:((complex->complex)->complex->complex) -> bool`;
        `y:((complex->complex)->complex->complex) ->
          ((complex->complex)->complex->complex)`;
                   `m:((complex->complex)->complex->complex) -> int`;
                     `f:complex->complex`; `z:complex`]
      GAMMA0_HECKE_SUBRING_SUM_INT_APPLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
      `i:((complex->complex)->complex->complex)` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "COEF'" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `b0:((complex->complex)->complex->complex)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b0:((complex->complex)->complex->complex)) IN
      ring_carrier(gamma0_hecke_subring N Q)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum B (\b:((complex->complex)->complex->complex).
       Cx(if b = b0 then &1 else &0) *
         (v:((complex->complex)->complex->complex) -> complex) b)` THEN
    CONJ_TAC THENL
     [USE_THEN "EQ" MATCH_MP_TAC THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
      STRIP_TAC THEN USE_THEN "COEF'" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `(b0:((complex->complex)->complex->complex)) IN
          ring_carrier(gamma0_hecke_subring N Q)`)
        (CONJ (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)
         (ASSUME `z IN upper_halfplane`)))]) THEN
      REWRITE_TAC[COND_RAND; COND_RATOR; COMPLEX_MUL_LID;
                  COMPLEX_MUL_LZERO] THEN
      SUBGOAL_THEN
       `vsum B (\b:((complex->complex)->complex->complex). if b = b0 then b f
         z else Cx(&0)) =
        vsum B (\b. if b = b0 then b0 (f:complex->complex) (z:complex)
                    else vec 0)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0];
        ASM_REWRITE_TAC[VSUM_DELTA]];
      REWRITE_TAC[COND_RAND; COND_RATOR; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                  CX_INJ] THEN
      SUBGOAL_THEN
       `vsum B (\b:((complex->complex)->complex->complex). if b = b0 then
         (v:((complex->complex)->complex->complex) -> complex) b else Cx(&0)) =
        vsum B (\b. if b = b0 then v b0 else vec 0)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0];
        ASM_REWRITE_TAC[VSUM_DELTA]]]]);;

let GAMMA0_INTEGRAL_STRUCTURE_GENUS_LB = prove
 (`!N. ~(N = 0) /\ gamma0_genus_formula_le_dim_s2 N
       ==> gamma0_integral_structure N 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gamma0_hecke_zc N (heckeops N)
    (:((complex->complex)->complex->complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_GENUS_LB_HECKE_ZC THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_FAMILY_HECKEOPS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `heckeops N`] GAMMA0_HECKE_SUBRING_FINITE) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_FAMILY_HECKEOPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:((complex->complex)->complex->complex) -> bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SP")))) THEN
  SUBGOAL_THEN
   `!b:((complex->complex)->complex->complex). b IN B ==> b IN
     ring_carrier(gamma0_hecke_subring N (heckeops N))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(b:((complex->complex)->complex->complex)) ff. b IN B /\ cusp_form 2
     (congruence_subgroup_0 N) ff
                ==> cusp_form 2 (congruence_subgroup_0 N) (b ff) /\
                    qexp1 (b ff)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
      ((b:((complex->complex)->complex->complex)) ff)` ASSUME_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CUSP THEN
      EXISTS_TAC `heckeops N` THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_FAMILY_HECKEOPS];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXP1_GAMMA0 THEN
      MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> ?d. !ff. cusp_form 2 (congruence_subgroup_0 N) ff
                     ==> qcoefficient (&1) ff n =
                         vsum B (\b:((complex->complex)->complex->complex).
                           Cx(real_of_int(d b)) *
                                        qcoefficient (&1) (b ff) 1)`
  (LABEL_TAC "QN") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `n:num`] GAMMA0_HECKEOPS_QCOEFF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sn:((complex->complex)->complex->complex)`
      (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "SN"))) THEN
    SUBGOAL_THEN
     `heckerest N (sn:((complex->complex)->complex->complex)) IN
      ring_carrier(gamma0_hecke_subring N (heckeops N))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GAMMA0_HECKE_SUBRING; GAMMA0_HECKE_FAMILY_HECKEOPS] THEN
      EXISTS_TAC `sn:((complex->complex)->complex->complex)` THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "SP" (MP_TAC o C MATCH_MP (ASSUME
     `heckerest N (sn:((complex->complex)->complex->complex)) IN
      ring_carrier(gamma0_hecke_subring N (heckeops N))`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `d:((complex->complex)->complex->complex) ->
      int`) THEN EXISTS_TAC `d:((complex->complex)->complex->complex)
        -> int` THEN
    X_GEN_TAC `ff:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "SN" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `cusp_form 2 (congruence_subgroup_0 N) ff`)]) THEN
    TRANS_TAC EQ_TRANS `qcoefficient (&1) (heckerest N
      (sn:((complex->complex)->complex->complex)) ff) 1` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[HECKEREST_UHP];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1) (\z. vsum B (\b:((complex->complex)->complex->complex).
       Cx(real_of_int(d b)) * b ff z)) 1` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      MP_TAC(ISPECL [`N:num`; `heckeops N`;
        `B:((complex->complex)->complex->complex) -> bool`;
          `\b:((complex->complex)->complex->complex). b`;
                     `d:((complex->complex)->complex->complex) -> int`;
                       `ff:complex->complex`; `z:complex`]
        GAMMA0_HECKE_SUBRING_SUM_INT_APPLY) THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_FAMILY_HECKEOPS; ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\b:((complex->complex)->complex->complex).
      (b:((complex->complex)->complex->complex)) ff`;
                   `\b:((complex->complex)->complex->complex).
                     Cx(real_of_int((d:((complex->complex)->complex->complex)
                       -> int) b))`;
                   `B:((complex->complex)->complex->complex) -> bool`]
                     QCOEFF_VSUM_QEXP1) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `B:((complex->complex)->complex->complex) -> bool`
    INTEGER_LINEAR_SYSTEM_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{n:((complex->complex)->complex->complex) -> real |
     (!b. b IN B ==> integer(n b)) /\
                  (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                   z IN upper_halfplane
                         ==> vsum B (\b. Cx(n b) * b f z) = Cx(&0))}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:num` (X_CHOOSE_THEN `y:num ->
    ((complex->complex)->complex->complex) -> real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "YS")
      (LABEL_TAC "YSPAN"))))) THEN
  SUBGOAL_THEN
   `?fk:num->complex->complex.
      !k. k IN 1..nn
          ==> cusp_form 2 (congruence_subgroup_0 N) (fk k) /\
              (!b. b IN B ==> qcoefficient (&1) (b (fk k)) 1 =
                              Cx((y:num ->
                                ((complex->complex)->complex->complex) ->
                                  real) k b))`
  (X_CHOOSE_THEN `fk:num->complex->complex` (LABEL_TAC "FK")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `heckeops N`;
      `B:((complex->complex)->complex->complex) -> bool`;
                   `\b:((complex->complex)->complex->complex).
                     Cx((y:num -> ((complex->complex)->complex->complex) ->
                       real) k b)`]
      GAMMA0_HECKE_SUBRING_FUNCTIONAL_OF_VALUES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GAMMA0_HECKE_FAMILY_HECKEOPS] THEN
      X_GEN_TAC `n:((complex->complex)->complex->complex) -> real` THEN
        STRIP_TAC THEN
      REWRITE_TAC[GSYM CX_MUL; VSUM_CX; CX_INJ] THEN
      USE_THEN "YS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ev:((complex->complex)->complex->complex) ->
      complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`N:num`; `heckeops N`;
      `ev:((complex->complex)->complex->complex) -> complex`]
      GAMMA0_HECKE_SUBRING_FUNCTIONAL_FORM) THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_FAMILY_HECKEOPS] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g:complex->complex` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k IN 1..nn ==> qexp1((fk:num->complex->complex) k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_GAMMA0 THEN
    MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[gamma0_integral_structure] THEN
  EXISTS_TAC `IMAGE (fk:num->complex->complex) (1..nn)` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[ZQEXP_IFF_QCOEFF] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
     [EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[INTEGER_CLOSED] THEN
      MATCH_MP_TAC CUSP_FORM_GAMMA0_QCOEFF_0 THEN
      MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "QN" (MP_TAC o C MP (ASSUME `~(n = 0)`) o SPEC `n:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:((complex->complex)->complex->complex) -> int`
      (MP_TAC o SPEC
      `(fk:num->complex->complex) k`)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `sum B (\b:((complex->complex)->complex->complex).
      real_of_int((d:((complex->complex)->complex->complex) -> int) b) *
                              (y:num -> ((complex->complex)->complex->complex)
                                -> real) k b)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGER_SUM THEN X_GEN_TAC
       `b:((complex->complex)->complex->complex)` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC INTEGER_MUL THEN
      ASM_SIMP_TAC[INTEGER_REAL_OF_INT];
      REWRITE_TAC[GSYM VSUM_CX; CX_MUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  USE_THEN "YSPAN" (MP_TAC o SPEC `\b:((complex->complex)->complex->complex).
    qcoefficient (&1) (b f) 1`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:((complex->complex)->complex->complex) -> real` THEN
     STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\b:((complex->complex)->complex->complex).
      (b:((complex->complex)->complex->complex)) f`;
        `\b:((complex->complex)->complex->complex).
          Cx((n:((complex->complex)->complex->complex) -> real) b)`;
                   `B:((complex->complex)->complex->complex) -> bool`]
                     QCOEFF_VSUM_QEXP1) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `1`) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z:complex. Cx(&0)) 1` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01; ARITH]];
    DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (LABEL_TAC "CC"))] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> f z = vsum (1..nn) (\k. c k * (fk:num->complex->complex) k z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:complex->complex`;
                   `\z. vsum (1..nn) (\k. (c:num->complex) k *
                                         (fk:num->complex->complex) k z)`]
      QCOEFF_EQ_QEXP1) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `qexp1 (\z. vsum (1..nn) (\k. (c:num->complex) k *
                                  (fk:num->complex->complex) k z)) /\
      qcoefficient (&1) (\z. vsum (1..nn) (\k. c k * fk k z)) =
      \n. vsum (1..nn) (\k. c k * qcoefficient (&1) (fk k) n)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC QEXP1_VSUM; MATCH_MP_TAC QCOEFF_VSUM_QEXP1] THEN
      ASM_SIMP_TAC[FINITE_NUMSEG];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_GAMMA0 THEN MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
      MP_TAC(ISPECL [`2`; `N:num`; `f:complex->complex`]
        CUSP_FORM_GAMMA0_QCOEFF_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      MP_TAC(ISPECL [`2`; `N:num`; `(fk:num->complex->complex) k`]
        CUSP_FORM_GAMMA0_QCOEFF_0) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    USE_THEN "QN" (MP_TAC o C MP (ASSUME `~(n = 0)`) o SPEC `n:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:((complex->complex)->complex->complex) -> int`
      (LABEL_TAC "D")) THEN
    USE_THEN "D" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)]) THEN
    TRANS_TAC EQ_TRANS
     `vsum (1..nn) (\k. (c:num->complex) k *
        vsum B (\b:((complex->complex)->complex->complex).
          Cx(real_of_int((d:((complex->complex)->complex->complex)
            -> int) b)) *
                       Cx((y:num -> ((complex->complex)->complex->complex) ->
                         real) k b)))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum B (\b:((complex->complex)->complex->complex).
         Cx(real_of_int((d:((complex->complex)->complex->complex) -> int) b)) *
          vsum (1..nn) (\k. (c:num->complex) k *
                            Cx((y:num ->
                              ((complex->complex)->complex->complex) -> real)
                                k b)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
         `b:((complex->complex)->complex->complex)` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN AP_TERM_TAC THEN
        USE_THEN "CC" (MP_TAC o C MATCH_MP
          (ASSUME `(b:((complex->complex)->complex->complex)) IN B`)) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG;
               ASSUME `FINITE(B:((complex->complex)->complex->complex) ->
                 bool)`] THEN
      MP_TAC(ISPECL
       [`\(b:((complex->complex)->complex->complex)) (k:num).
         Cx(real_of_int((d:((complex->complex)->complex->complex) -> int) b)) *
                          (c:num->complex) k *
                            Cx((y:num ->
                              ((complex->complex)->complex->complex) ->
                                real) k b)`;
        `B:((complex->complex)->complex->complex) -> bool`; `1..nn`]
          VSUM_SWAP) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "FK" (MP_TAC o C MATCH_MP (ASSUME `k IN 1..nn`)) THEN
      STRIP_TAC THEN
      USE_THEN "D" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `cusp_form 2 (congruence_subgroup_0 N)
         ((fk:num->complex->complex) k)`)]) THEN
      MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\g:complex->complex.
                vsum {k | k IN 1..nn /\ (fk:num->complex->complex) k = g}
                     (c:num->complex)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
                REWRITE_TAC[MATCH_MP th (ASSUME `z IN upper_halfplane`)]) THEN
  MP_TAC(ISPECL [`fk:num->complex->complex`;
                 `\k. (c:num->complex) k * (fk:num->complex->complex) k z`;
                 `1..nn`] VSUM_IMAGE_GEN) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_RESTRICT; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

the_interface := mf_genusintegral_saved_interface;;
