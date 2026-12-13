(* ========================================================================= *)
(* Let G be a subgroup of SL2(Z) of finite index with T^h in G (h > 0) and S *)
(* T S^-1 in G, and R a subring of C. Let g and th be forms of weights k and *)
(* w for G with width-h coefficients in R, k + w even, w < 12 m0, the        *)
(* width-1 coefficients of th|S in R, zero below m0 and a unit at m0, and    *)
(* th|b = O(exp(-2 pi (m0 + d) Im z)) (d > 0) for every b in SL2(Z) with no  *)
(* b T^j and no b S^-1 in +-G. Then the width-1 coefficients of g|S lie in   *)
(* R.                                                                        *)
(*                                                                           *)
(* Theorem:                                                                  *)
(*   QEXPANSION_SLASH_COEFF_MEM_OF_PEAKED_AUXILIARY                          *)
(*     (the weights are num; the subring is a set R with Cx(&1) IN R closed  *)
(*     under +, * and negation, as in LEVEL_ONE_QCOEFF_SUBRING; finite index *)
(*     is the finiteness of the right cosets; the O hypothesis is the        *)
(*     explicit exp bound of QCOEFF_ZERO_EXP_BOUND)                          *)
(*                                                                           *)
(* The helpers QPA_ are local lets of the theorem.                           *)
(* QPA_UNITDIV is the complex version of COEFF_MEM_SUBRING_OF_COEFF_MUL_MEM; *)
(* QPA_VTRANS copies QCOEFF_VSUM_TRANSLATES (modcurve_qparam.ml) and         *)
(* QPA_NMW copies QCOEFF_NAT_MUL_WIDTH (mf_qcoeffwidth.ml): those files      *)
(* are outside the needs closure.                                            *)
(* Route: if S T^j is in +-G for some j, then T is in G and g|S = +-g        *)
(* (QPA_DEGEN). Else let h0 be the width of +-G (QPA_WIDTH) and r, a, b,     *)
(* e as in QPA_PARAMS. X = g th^r has weight K = k + r w, and the sum Y      *)
(* of the X|x over an adapted transversal is level one (QPA_FCPART);         *)
(* below r (m0 + d) its coefficients are those of the T-part (QPA_TPART)     *)
(* plus the S-part (QPA_SPART), as the far part vanishes there               *)
(* (QPA_FAR, QPA_FARB). So Y has coefficients in R (QPA_YCOEF, with an       *)
(* integral form E of weight 4a + 6b and LEVEL_ONE_QCOEFF_SUBRING), and      *)
(* dividing the S-part by the unit (th|S)^r gives the claim (QPA_SFIN).      *)
(* ========================================================================= *)

needs "FLT/mf_qorder.ml";;
needs "FLT/mf_g0gens.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/mf_levelonesmall.ml";;

let QEXPANSION_SLASH_COEFF_MEM_OF_PEAKED_AUXILIARY =
  let QPA_PARAMS = prove
   (`!k w m0 n (d:real). EVEN (k + w) /\ w < 12 * m0 /\ &0 < d
         ==> ?r a b e. ODD r /\ 4 * a + 6 * b + k + r * w = 12 * e /\
                       e < r * m0 /\ &n < &r * d`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `&n / d` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
    ABBREV_TAC `r = 2 * (N0 + k + 16) + 1` THEN
    SUBGOAL_THEN `EVEN((k:num) + r * w)` MP_TAC THENL
     [EXPAND_TAC "r" THEN
      SUBGOAL_THEN `(k:num) + (2 * (N0 + k + 16) + 1) * w =
                    (k + w) + 2 * ((N0 + k + 16) * w)` SUBST1_TAC THENL
       [ARITH_TAC; ASM_REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]];
      ALL_TAC] THEN
    REWRITE_TAC[EVEN_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `M0:num`) THEN
    ABBREV_TAC `e = (k + r * w + 15) DIV 12` THEN
    MP_TAC(SPECL [`k + r * w + 15`; `12`] DIVISION) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(k:num) + 15 < r` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(r:num) * w + r <= 12 * r * m0` ASSUME_TAC THENL
     [SUBGOAL_THEN `(r:num) * (w + 1) <= r * (12 * m0)` MP_TAC THENL
       [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `?M. 12 * e = (k + r * w) + 2 * M /\ 2 <= M` STRIP_ASSUME_TAC
        THENL
     [EXISTS_TAC `6 * e - M0` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `?a b. 4 * a + 6 * b = 2 * M` STRIP_ASSUME_TAC THENL
     [DISJ_CASES_TAC(SPEC `M:num` EVEN_OR_ODD) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EVEN_EXISTS; ODD_EXISTS]) THEN
      STRIP_TAC THENL
       [MAP_EVERY EXISTS_TAC [`m:num`; `0`] THEN ASM_ARITH_TAC;
        MAP_EVERY EXISTS_TAC [`m - 1`; `1`] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`r:num`; `a:num`; `b:num`; `e:num`] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH];
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      SUBGOAL_THEN `&n / d < &r` MP_TAC THENL
       [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&N0:real` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN EXPAND_TAC "r" THEN ARITH_TAC;
        ASM_SIMP_TAC[REAL_LT_LDIV_EQ]]]) in
  let QPA_PM = prove
   (`!G. G subgroup_of modular_group
         ==> (!x y. (x IN G \/ mat2_neg x IN G) /\ (y IN G \/ mat2_neg y IN G)
                    ==> ring_matrix_mul integer_ring x y IN G \/
                        mat2_neg(ring_matrix_mul integer_ring x y) IN G) /\
             (!x. x IN G \/ mat2_neg x IN G
                  ==> mat2_adj x IN G \/ mat2_neg(mat2_adj x) IN G)`,
    GEN_TAC THEN REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!A. mat2_adj(mat2_neg A) = mat2_neg(mat2_adj A)` ASSUME_TAC
    THENL
     [REWRITE_TAC[FORALL_MAT2; mat2_neg; mat2_adj; MAT2_EQ] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[];
      DISJ2_TAC THEN ONCE_REWRITE_TAC[GSYM MAT2_NEG_MUL_RIGHT] THEN
      ASM_SIMP_TAC[];
      DISJ2_TAC THEN ONCE_REWRITE_TAC[GSYM MAT2_NEG_MUL_LEFT] THEN
      ASM_SIMP_TAC[];
      DISJ1_TAC THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring x y =
          ring_matrix_mul integer_ring (mat2_neg x) (mat2_neg y)`
      SUBST1_TAC THENL
       [REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG];
        ASM_SIMP_TAC[]];
      DISJ1_TAC THEN ASM_SIMP_TAC[];
      DISJ2_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `x:mat2`) THEN
      ASM_SIMP_TAC[]]) in
  let QPA_WIDTH = prove
   (`!G h. G subgroup_of modular_group /\ 0 < h /\
    (ring_mat2 (&1) (&h) (&0) (&1):mat2) IN G
           ==> ?h0. 0 < h0 /\ h0 divides h /\
                    ((ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G \/
                     mat2_neg(ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G) /\
                    (!j. 0 < j /\ j < h0
                         ==> ~((ring_mat2 (&1) (&j) (&0) (&1):mat2) IN G) /\
                             ~(mat2_neg(ring_mat2 (&1) (&j) (&0) (&1):mat2) IN
                               G))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QPA_PM) THEN
    SUBGOAL_THEN `ring_matrix_1 integer_ring IN
        (G:mat2->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SL2Z_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `?n. 0 < n /\ ((ring_mat2 (&1) (&n) (&0) (&1):mat2) IN G \/
                               mat2_neg(ring_mat2 (&1) (&n) (&0) (&1):mat2) IN
                                   G)`
                               MP_TAC THENL
     [EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h0:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
      (LABEL_TAC "min")) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; REMOVE_THEN "min" (fun th -> MESON_TAC[th])] THEN
    SUBGOAL_THEN `!q. (ring_mat2 (&1) (&(q * h0)) (&0) (&1):mat2) IN G \/
                      mat2_neg(ring_mat2 (&1) (&(q * h0)) (&0) (&1):mat2) IN G`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [ASM_REWRITE_TAC[MULT_CLAUSES; MAT2_TPOW_0];
        REWRITE_TAC[ADD1; RIGHT_ADD_DISTRIB; MULT_CLAUSES;
                    GSYM INT_OF_NUM_ADD; MAT2_TPOW_ADD] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(SPECL [`h:num`; `h0:num`] DIVISION) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `q = h DIV h0` THEN ABBREV_TAC `t = h MOD h0` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(ring_mat2 (&1) (&t) (&0) (&1):mat2) IN G \/
        mat2_neg(ring_mat2 (&1) (&t) (&0) (&1):mat2) IN G`
    MP_TAC THENL
     [SUBGOAL_THEN `(ring_mat2 (&1) (&t) (&0) (&1):mat2) =
                    ring_matrix_mul integer_ring
                        (ring_mat2 (&1) (&h) (&0) (&1):mat2)
                            (mat2_adj(ring_mat2 (&1) (&(q * h0)) (&0)
                                      (&1):mat2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM MAT2_TPOW_NEG; GSYM MAT2_TPOW_ADD] THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[INT_ARITH `(t:int) = h + --x <=> h = x + t`] THEN
        REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
        ASM_SMT_TAC[]];
      REMOVE_THEN "min" (MP_TAC o SPEC `t:num`) THEN
      ASM_REWRITE_TAC[LT_NZ] THEN MESON_TAC[]]) in
  let QPA_UNITDIV = prove
   (`!(R:complex->bool) (p:num->complex) (u:num->complex) m0 L n.
       Cx(&1) IN R /\
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       (!x. x IN R ==> --x IN R) /\
       (!i. i < m0 ==> u i = Cx(&0)) /\
       (?v. v IN R /\ v * u m0 = Cx(&1)) /\
       (!i. u i IN R) /\
       (!k. k < L ==> vsum(0..k) (\i. p i * u(k - i)) IN R) /\
       n + m0 < L
       ==> p n IN R`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `v:complex` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    SUBGOAL_THEN `!x y. x IN (R:complex->bool) /\ y IN R ==> x * y IN R`
    (LABEL_TAC "rmul") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&0) IN R` ASSUME_TAC THENL
     [SUBGOAL_THEN `Cx(&0) = Cx(&1) + --Cx(&1)` SUBST1_TAC THENL
       [CONV_TAC COMPLEX_RING; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN (R:complex->bool) /\ y IN R ==> x - y IN R`
    (LABEL_TAC "rsub") THENL
     [REWRITE_TAC[complex_sub] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!(f:num->complex) s. FINITE s /\ (!i. i IN s ==> f i IN R)
                                       ==> vsum s f IN R` (LABEL_TAC "rvsum")
    THENL
     [GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; FORALL_IN_INSERT] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. n + m0 < (L:num) ==> (p:num->complex) n IN R`
      (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `vsum(0..j + m0) (\i. (p:num->complex) i * (u:num->complex)((j + m0) - i))
         =
      vsum(0..j) (\i. p i * u((j + m0) - i))` ASSUME_TAC THENL
     [MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG; COMPLEX_VEC_0] THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(u:num->complex)(((j:num) + m0) - x) = Cx(&0)` SUBST1_TAC
      THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[COMPLEX_MUL_RZERO]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?S. S IN R /\
          (p:num->complex) j * (u:num->complex) m0 =
          vsum(0..j + m0) (\i. p i * u((j + m0) - i)) - S`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC)
        (SPEC `j:num` num_CASES) THENL
       [EXISTS_TAC `Cx(&0)` THEN
        ASM_REWRITE_TAC[VSUM_SING_NUMSEG; ADD_CLAUSES; SUB_0] THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
      EXISTS_TAC `vsum(0..n') (\i. (p:num->complex) i *
                                   (u:num->complex)((SUC n' + m0) - i))` THEN
      CONJ_TAC THENL
       [USE_THEN "rvsum" MATCH_MP_TAC THEN
        REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
        REPEAT STRIP_TAC THEN USE_THEN "rmul" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN ASM_ARITH_TAC;
        REWRITE_TAC[ARITH_RULE `(SUC n' + m0) - SUC n' = m0`] THEN
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(p:num->complex) j = v * (vsum(0..j + m0) (\i. p i * u((j + m0) - i)) -
         S)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(v:complex) * (u:num->complex) m0 = Cx(&1)` THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    USE_THEN "rmul" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "rsub" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(ASSUME `!k. k < (L:num) ==> vsum(0..k)
      (\i. (p:num->complex) i * (u:num->complex)(k - i)) IN R`) THEN
    ASM_REWRITE_TAC[]) in
  let QPA_XSLASH = prove
   (`!k w r A (g:complex->complex) (th:complex->complex).
       modular_slash (&(k + r * w)) A (\z. g z * th z pow r) =
       \z. modular_slash (&k) A g z * modular_slash (&w) A th z pow r`,
    REWRITE_TAC[SLASH_PRODUCT; SLASH_POW]) in
  let QPA_XFORM = prove
   (`!k w r G (g:complex->complex) (th:complex->complex).
       modular_form k G g /\ modular_form w G th
       ==> modular_form (k + r * w) G (\z. g z * th z pow r)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
    ASM_SIMP_TAC[MODULAR_FORM_POW]) in
  let QPA_TPOW_FACTS = prove
   (`(!i j. (ring_mat2 (&1) (&i) (&0) (&1):mat2) =
      (ring_mat2 (&1) (&j) (&0) (&1):mat2)
      <=> i = j) /\
     (!j. ~(sl2_s = (ring_mat2 (&1) j (&0) (&1):mat2)))`,
    REWRITE_TAC[sl2_s; MAT2_EQ; INT_OF_NUM_EQ; ARITH_EQ]) in
  let QPA_W1H =
    let sparse_vsum =
      prove
       (`!a w M n. ~(M = 0)
                    ==> vsum(0..n) (\k. (if M divides k then a(k DIV M) else
                        Cx(&0)) * w pow k) =
                        vsum(0..n DIV M) (\j. a j * (w pow M) pow j)`,
        REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC `vsum {k | k IN 0..n
            /\ M divides k} (\k. a(k DIV M) * (w:complex) pow k)` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
          X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
          ALL_TAC] THEN
        SUBGOAL_THEN `{k | k IN 0..n
            /\ M divides k} = IMAGE (\j. M * j) (0..n DIV M)` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; divides;
             LE_0] THEN
          ASM_SIMP_TAC[LE_RDIV_EQ] THEN X_GEN_TAC `k:num` THEN EQ_TAC THENL
           [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
               `j:num` SUBST_ALL_TAC)) THEN
            EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
            DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST1_TAC
                ASSUME_TAC)) THEN
            CONJ_TAC THENL [ASM_REWRITE_TAC[]; EXISTS_TAC `j:num` THEN
                REWRITE_TAC[]]];
          ALL_TAC] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG; EQ_MULT_LCANCEL]; DISCH_THEN
            SUBST1_TAC] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[o_THM; DIV_MULT; COMPLEX_POW_POW]) in
    let sparse_sums =
      prove
       (`!a w M l. ~(M = 0) /\ ((\n. a n * (w pow M) pow n) sums l) (from 0)
                    ==> ((\n. (if M divides n then a(n DIV M) else Cx(&0)) * w
                        pow n) sums l) (from 0)`,
        REPEAT GEN_TAC THEN REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN
            STRIP_TAC THEN
        ASM_SIMP_TAC[sparse_vsum] THEN
        REWRITE_TAC[LIM_SEQUENTIALLY] THEN BETA_TAC THEN
        X_GEN_TAC `e:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o REWRITE_RULE[LIM_SEQUENTIALLY])
            THEN
        ASM_REWRITE_TAC[] THEN BETA_TAC THEN
        DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `M * N:num` THEN
        X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[LE_RDIV_EQ]) in
    let qnome_pow =
      prove
       (`!h M z. ~(h = &0) /\ ~(M = 0) ==> nome (&M * h) z pow M = nome h z`,
        REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N; CX_MUL] THEN
            AP_TERM_TAC THEN
        SUBGOAL_THEN `~(Cx(&M) = Cx(&0)) /\ ~(Cx h = Cx(&0))` MP_TAC THENL
         [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]) in
    prove
     (`!k G (g:complex->complex) (h:num).
         0 < h /\ (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
             modular_form k G g
         ==> !n. qcoefficient (&h) g (h * n) = qcoefficient (&1) g n`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `qcoefficient (&h) (g:complex->complex) =
        (\m. if h divides m then qcoefficient (&1) g (m DIV h) else Cx(&0))`
       SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFF_UNIQUE THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC sparse_sums THEN
        MP_TAC(ISPECL [`&1:real`; `h:num`; `z:complex`] qnome_pow) THEN
        REWRITE_TAC[REAL_MUL_RID] THEN
        ANTS_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `g:complex->complex`; `1`]
          MODULAR_FORM_QEXPANSION_WIDTH) THEN
        ASM_REWRITE_TAC[LE_REFL] THEN
        DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:num) divides h * n /\ (h * n) DIV h = n`
        (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[divides] THEN MESON_TAC[MULT_SYM];
        MATCH_MP_TAC DIV_MULT THEN ASM_ARITH_TAC]) in
  let QPA_DEGEN = prove
   (`!G (h:num) (R:complex->bool) (k:num) (g:complex->complex) (j:int).
       G subgroup_of modular_group /\ 0 < h /\
           (ring_mat2 (&1) (&h) (&0) (&1):mat2) IN G /\
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
           (mat2_adj sl2_s) IN G /\
       (!x. x IN R ==> --x IN R) /\
       modular_form k G g /\ (!i. qcoefficient (&h) g i IN R) /\
       (ring_matrix_mul integer_ring sl2_s (ring_mat2 (&1) j (&0) (&1):mat2) IN
        G \/
        mat2_neg
            (ring_matrix_mul integer_ring sl2_s
             (ring_mat2 (&1) j (&0) (&1):mat2))
                IN G)
       ==> !n. qcoefficient (&1) (modular_slash (&k) sl2_s g) n IN R`,
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN G ==> mat2_adj x IN G) /\
      (!x y. x IN G /\ y IN G ==> ring_matrix_mul integer_ring x y IN G)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(G:mat2->bool) subgroup_of modular_group` THEN
      REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
        (G:mat2->bool)` ASSUME_TAC THENL
     [FIRST_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [SUBGOAL_THEN
         `(ring_mat2 (&1) (&1) (&0) (&1):mat2) =
          ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring
            (mat2_adj
             (ring_matrix_mul integer_ring sl2_s
              (ring_mat2 (&1) j (&0) (&1):mat2)))
             (ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring sl2_s sl2_t) (mat2_adj sl2_s)))
           (ring_matrix_mul integer_ring sl2_s
            (ring_mat2 (&1) j (&0) (&1):mat2))`
        SUBST1_TAC THENL
         [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; sl2_s; sl2_t; 
                      MAT2_EQ] THEN
          INT_ARITH_TAC;
          ASM_SIMP_TAC[]];
        SUBGOAL_THEN
         `(ring_mat2 (&1) (&1) (&0) (&1):mat2) =
          ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring
             (mat2_adj
              (mat2_neg
               (ring_matrix_mul integer_ring sl2_s
                (ring_mat2 (&1) j (&0) (&1):mat2))))
             (ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring sl2_s sl2_t) (mat2_adj sl2_s)))
           (mat2_neg
            (ring_matrix_mul integer_ring sl2_s
             (ring_mat2 (&1) j (&0) (&1):mat2)))`
        SUBST1_TAC THENL
         [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; mat2_neg; sl2_s;
                      sl2_t;
                      MAT2_EQ] THEN
          INT_ARITH_TAC;
          ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(m:int) z. z IN upper_halfplane
                  ==> (g:complex->complex)(z + Cx(real_of_int m)) = g z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`g:complex->complex`; `&1:real`]
        PERIODIC_INTEGER_MULTIPLE) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `g:complex->complex`; `1`;
                       `w:complex`] MODULAR_FORM_TPOW_PERIODIC) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPECL [`real_of_int m`; `z:complex`]) THEN
        ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; REAL_MUL_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!A w. A IN G /\ w IN upper_halfplane
         ==> modular_slash (&k) A g w = (g:complex->complex) w`
    ASSUME_TAC THENL
     [UNDISCH_TAC `modular_form k G (g:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c. (c = Cx(&1) \/ c = (--Cx(&1)) pow k) /\
          !w. w IN upper_halfplane
              ==> modular_slash (&k)
                  (ring_matrix_mul integer_ring sl2_s
                   (ring_mat2 (&1) j (&0) (&1):mat2)) g w =
                  c * (g:complex->complex) w`
    (X_CHOOSE_THEN `c:complex`
      (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "slashB"))) THENL
     [FIRST_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [EXISTS_TAC `Cx(&1)` THEN ASM_SIMP_TAC[COMPLEX_MUL_LID];
        EXISTS_TAC `(--Cx(&1)) pow k` THEN REWRITE_TAC[] THEN
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL
          [`mat2_neg
           (ring_matrix_mul integer_ring sl2_s
            (ring_mat2 (&1) j (&0) (&1):mat2))`;
           `w:complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SLASH_NEG]] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_MUL;
                    COMPLEX_NEG_MUL2; COMPLEX_MUL_LID; COMPLEX_POW_ONE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
         ==> modular_slash (&k) sl2_s g z = c * (g:complex->complex) z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `z - Cx(real_of_int j) IN upper_halfplane` ASSUME_TAC THENL
       [UNDISCH_TAC `z IN upper_halfplane` THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE; IM_SUB; IM_CX; REAL_SUB_RZERO];
        ALL_TAC] THEN
      USE_THEN "slashB" (MP_TAC o SPEC `z - Cx(real_of_int j)`) THEN
      SIMP_TAC[SLASH_MUL_SL2Z; MAT2_S_IN_SL2Z; MODULAR_GROUP_TRANSLATION;
               SLASH_TPOW;
               ASSUME `z - Cx(real_of_int j) IN upper_halfplane`] THEN
      REWRITE_TAC[COMPLEX_RING `(z - a) + a:complex = z`] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`--j:int`; `z:complex`]) THEN
      REWRITE_TAC[int_neg_th; CX_NEG; GSYM complex_sub] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (modular_slash (&k) sl2_s g) =
      qcoefficient (&1) (\z. c * (g:complex->complex) z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`&1:real`; `g:complex->complex`;
                   `qcoefficient (&1) (g:complex->complex)`; `c:complex`]
      QCOEFF_CMUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01] THEN
      MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `g:complex->complex`; `1`]
        MODULAR_FORM_QEXPANSION_WIDTH) THEN
      ASM_REWRITE_TAC[LE_REFL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `g:complex->complex`; `h:num`]
      QPA_W1H) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "c" (DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[COMPLEX_POW_NEG; COMPLEX_POW_ONE] THEN
    TRY COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LNEG] THEN ASM_SIMP_TAC[]) in
  let QPA_VTRANS =
    let VT_ROOT_EQ_ONE = prove
     (`!h n. ~(h = 0)
             ==> (cexp(Cx(&2 * pi * &n / &h) * ii) = Cx(&1) <=> h divides n)`,
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[CEXP_EQ_1; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0]
          THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `&n = &h * (k:real)` MP_TAC THENL
         [UNDISCH_TAC `&2 * pi * &n / &h = &2 * k * pi` THEN
          UNDISCH_TAC `~(h = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
          MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
          ALL_TAC] THEN
        UNDISCH_TAC `integer k` THEN REWRITE_TAC[INTEGER_CASES] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
         [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
          REWRITE_TAC[divides] THEN MESON_TAC[];
          REWRITE_TAC[REAL_MUL_RNEG; REAL_OF_NUM_MUL;
            REAL_ARITH `x:real = --y <=> x + y = &0`; REAL_OF_NUM_ADD;
            REAL_OF_NUM_EQ; ADD_EQ_0] THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_0]];
        REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC)
          THEN
        EXISTS_TAC `&t:real` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
        UNDISCH_TAC `~(h = 0)` THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
        CONV_TAC REAL_FIELD]) in
    let VT_ROOT_POWER_SUM = prove
     (`!h n. ~(h = 0)
             ==> vsum(0..h-1)
                   (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&n) / Cx(&h)) pow j) =
                 if h divides n then Cx(&h) else Cx(&0)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx(&n) / Cx(&h) =
                    Cx(&2 * pi * &n / &h) * ii` SUBST1_TAC THENL
       [REWRITE_TAC[complex_div; real_div; CX_MUL; CX_INV; COMPLEX_MUL_AC];
        ALL_TAC] THEN
      ABBREV_TAC `w = cexp(Cx(&2 * pi * &n / &h) * ii)` THEN
      SUBGOAL_THEN `(w:complex) pow h = Cx(&1)` ASSUME_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC[GSYM CEXP_N] THEN
        SUBGOAL_THEN `Cx(&h) * Cx(&2 * pi * &n / &h) * ii =
                      Cx(&2 * &n * pi) * ii` SUBST1_TAC THENL
         [REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
          UNDISCH_TAC `~(h = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
          CONV_TAC REAL_FIELD;
          MATCH_MP_TAC CEXP_INTEGER_2PI THEN REWRITE_TAC[INTEGER_CLOSED]];
        ALL_TAC] THEN
      SUBGOAL_THEN `w = Cx(&1) <=> (h:num) divides n` ASSUME_TAC THENL
       [EXPAND_TAC "w" THEN ASM_SIMP_TAC[VT_ROOT_EQ_ONE]; ALL_TAC] THEN
      REWRITE_TAC[VSUM_GP; ARITH_RULE `~(h - 1 < 0)`] THEN
      SUBGOAL_THEN `SUC(h - 1) = h` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[complex_pow; COMPLEX_SUB_REFL; complex_div;
                      COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC) in
    let VT_SUMS_VSUM = prove
     (`!(f:A->num->real^N) l k s.
            FINITE k /\ (!j. j IN k ==> ((f j) sums (l j)) s)
            ==> ((\n. vsum k (\j. f j n)) sums vsum k l) s`,
      (* FLT/mf_hecke.ml *)
      ACCEPT_TAC SUMS_VSUM_FAMILY) in
    let VT_TRANSLATE_TERM = prove
     (`!h c z i. ~(h = 0)
                 ==> vsum(0..h-1) (\j. c * nome (&h) (z + Cx(&j)) pow i) =
                     if h divides i then Cx(&h) * c * nome (&h) z pow i
                     else Cx(&0)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `!j. nome (&h) (z + Cx(&j)) pow i =
            nome (&h) z pow i *
            cexp(Cx(&2) * Cx pi * ii * Cx(&i) / Cx(&h)) pow j`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD] THEN
        AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ABBREV_TAC `w = cexp(Cx(&2) * Cx pi * ii * Cx(&i) / Cx(&h))` THEN
      SIMP_TAC[COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      EXPAND_TAC "w" THEN ASM_SIMP_TAC[VT_ROOT_POWER_SUM] THEN COND_CASES_TAC
          THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN CONV_TAC COMPLEX_RING) in
    prove
     (`!f h m. ~(h = 0) /\ f holomorphic_on upper_halfplane /\
               (!z. z IN upper_halfplane ==> f(z + Cx(&h)) = f z) /\
                   bounded_at_infinity f
               ==> qcoefficient (&1) (\z. vsum(0..h-1) (\j. f(z + Cx(&j)))) m =
                   Cx(&h) * qcoefficient (&h) f (h * m)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`&h:real`; `f:complex->complex`] QEXPANSION_EXISTS) THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ANTS_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->complex`
        (ASSUME_TAC o MATCH_MP QCOEFF_EXPANSION o
         CONJ (REWRITE_RULE[GSYM LT_NZ; GSYM REAL_OF_NUM_LT]
                (ASSUME `~(h = 0)`)))) THEN
      ABBREV_TAC `c = qcoefficient (&h) (f:complex->complex)` THEN
      SUBGOAL_THEN
       `qcoefficient (&1)
           (\z. vsum(0..h-1) (\j. (f:complex->complex)(z + Cx(&j)))) =
        (\m. Cx(&h) * c(h * m))` SUBST1_TAC THENL
       [ALL_TAC; BETA_TAC THEN REFL_TAC] THEN
      MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP QNOME_1_POW th]) THEN
      MP_TAC(ISPECL
       [`\n. (Cx(&h) * (c:num->complex)(h * n)) * (nome (&h) z pow h) pow n`;
        `vsum(0..h-1) (\j. (f:complex->complex)(z + Cx(&j)))`; `h:num`]
       SUMS_DILATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`\j n. (c:num->complex) n * nome (&h) (z + Cx(&j)) pow n`;
        `\j. (f:complex->complex)(z + Cx(&j))`; `0..h-1`; `from 0`]
       VT_SUMS_VSUM) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
        ALL_TAC] THEN
      BETA_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[VT_TRANSLATE_TERM] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_POW_POW] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] th]) THEN
      CONV_TAC COMPLEX_RING) in
  let QPA_NMW =
    let sparse_vsum =
      prove
       (`!a w M n. ~(M = 0)
                    ==> vsum(0..n) (\k. (if M divides k then a(k DIV M) else
                        Cx(&0)) * w pow k) =
                        vsum(0..n DIV M) (\j. a j * (w pow M) pow j)`,
        REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC `vsum {k | k IN 0..n
            /\ M divides k} (\k. a(k DIV M) * (w:complex) pow k)` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
          X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
          ALL_TAC] THEN
        SUBGOAL_THEN `{k | k IN 0..n
            /\ M divides k} = IMAGE (\j. M * j) (0..n DIV M)` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; divides;
             LE_0] THEN
          ASM_SIMP_TAC[LE_RDIV_EQ] THEN X_GEN_TAC `k:num` THEN EQ_TAC THENL
           [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
               `j:num` SUBST_ALL_TAC)) THEN
            EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
            DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST1_TAC
                ASSUME_TAC)) THEN
            CONJ_TAC THENL [ASM_REWRITE_TAC[]; EXISTS_TAC `j:num` THEN
                REWRITE_TAC[]]];
          ALL_TAC] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG; EQ_MULT_LCANCEL]; DISCH_THEN
            SUBST1_TAC] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[o_THM; DIV_MULT; COMPLEX_POW_POW]) in
    let sparse_sums =
      prove
       (`!a w M l. ~(M = 0) /\ ((\n. a n * (w pow M) pow n) sums l) (from 0)
                    ==> ((\n. (if M divides n then a(n DIV M) else Cx(&0)) * w
                        pow n) sums l) (from 0)`,
        REPEAT GEN_TAC THEN REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN
            STRIP_TAC THEN
        ASM_SIMP_TAC[sparse_vsum] THEN
        REWRITE_TAC[LIM_SEQUENTIALLY] THEN BETA_TAC THEN
        X_GEN_TAC `e:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o REWRITE_RULE[LIM_SEQUENTIALLY])
            THEN
        ASM_REWRITE_TAC[] THEN BETA_TAC THEN
        DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `M * N:num` THEN
        X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[LE_RDIV_EQ]) in
    let qnome_pow =
      prove
       (`!h M z. ~(h = &0) /\ ~(M = 0) ==> nome (&M * h) z pow M = nome h z`,
        REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N; CX_MUL] THEN
            AP_TERM_TAC THEN
        SUBGOAL_THEN `~(Cx(&M) = Cx(&0)) /\ ~(Cx h = Cx(&0))` MP_TAC THENL
         [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]) in
    prove
     (`!h f M. &0 < h /\ f holomorphic_on upper_halfplane /\
               (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
               bounded_at_infinity f /\ ~(M = 0)
               ==> !n. qcoefficient (&M * h) f n =
                       if M divides
                           n then qcoefficient h f (n DIV M) else Cx(&0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!m z. z IN upper_halfplane
          ==> (f:complex->complex)(z + Cx(&m * h)) = f z` ASSUME_TAC THENL
       [INDUCT_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_ADD_RID;
           GSYM REAL_OF_NUM_SUC] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; CX_ADD;
            COMPLEX_ADD_ASSOC] THEN
        SUBGOAL_THEN `z + Cx(&m * h) IN upper_halfplane` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
             ASM_MESON_TAC[IN_UPPER_HALFPLANE];
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `qcoefficient (&M * h) f =
           (\n. if M divides n then qcoefficient h f (n DIV M) else
           Cx(&0))`
       (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC QCOEFF_UNIQUE THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC sparse_sums THEN
      ASM_SIMP_TAC[qnome_pow; REAL_LT_IMP_NZ] THEN
      MP_TAC(ISPECL [`h:real`; `f:complex->complex`] QCOEFF) THEN
          ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]) in
  let QPA_PERX = prove
   (`!K G (X:complex->complex) (h0:num).
       EVEN K /\ modular_form K G X /\
       ((ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G \/
        mat2_neg (ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G)
       ==> X holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> X(z + Cx(&h0)) = X z) /\
           bounded_at_infinity X`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [X_GEN_TAC `z:complex` THEN DISCH_TAC;
       ASM_MESON_TAC[SLASH_ID; MAT2_ID_IN_SL2Z]]) THENL
    [FIRST_X_ASSUM(MP_TAC o SPECL
                   [`(ring_mat2 (&1) (&h0) (&0) (&1):mat2)`; `z:complex`]) THEN
     ASM_SIMP_TAC[SLASH_TPOW; int_of_num_th; COMPLEX_MUL_LID];
     FIRST_X_ASSUM(MP_TAC o SPECL
                   [`mat2_neg(ring_mat2 (&1) (&h0) (&0) (&1):mat2)`;
                    `z:complex`])
         THEN
     ASM_SIMP_TAC[SLASH_NEG; SLASH_TPOW; int_of_num_th; COMPLEX_MUL_LID;
                  COMPLEX_POW_NEG; COMPLEX_POW_ONE]]) in
  let QPA_TPART = prove
   (`!K G (X:complex->complex) (h:num) (h0:num) (i:num).
       EVEN K /\ modular_form K G X /\
       0 < h /\ 0 < h0 /\ h0 divides h /\
       ((ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G \/
        mat2_neg (ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G)
       ==> qcoefficient (&1)
           (\z. vsum (0..h0-1)
            (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2) X z))
                   i =
           Cx(&h0) * qcoefficient (&h) X (h * i)`,
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:num`; `G:mat2->bool`; `X:complex->complex`; `h0:num`]
      QPA_PERX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 < h0 * 0` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. vsum (0..h0-1)
       (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2) X z)) =
      (\z. vsum (0..h0-1) (\j. (X:complex->complex)(z + Cx(&j))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; SLASH_TPOW; int_of_num_th]; ALL_TAC] THEN
    MP_TAC(ISPECL [`X:complex->complex`; `h0:num`; `i:num`] QPA_VTRANS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `((h0:num) * M) * i = M * (h0 * i) /\ h0 * M = M * h0`
      (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`&h0:real`; `X:complex->complex`; `M:num`] QPA_NMW) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_MUL] THEN
    DISCH_THEN(MP_TAC o SPEC `(M:num) * (h0 * i)`) THEN
    SUBGOAL_THEN `(M:num) divides M * (h0 * i)` (fun th -> REWRITE_TAC[th])
        THENL
     [REWRITE_TAC[divides] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])) in
  let QPA_SPOW = prove
   (`!(R:complex->bool) (U:complex->complex) (m0:num).
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       qexp1 U /\ (!i. qcoefficient (&1) U i IN R) /\
       (!i. i < m0 ==> qcoefficient (&1) U i = Cx(&0))
       ==> !r. 1 <= r
               ==> qexp1 (\z. U z pow r) /\
                   (!i. qcoefficient (&1) (\z. U z pow r) i IN R) /\
                   (!i. i < r * m0
                        ==> qcoefficient (&1) (\z. U z pow r) i = Cx(&0)) /\
                   qcoefficient (&1) (\z. U z pow r) (r * m0) =
                   qcoefficient (&1) U m0 pow r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!(f:num->complex) i. (!j. f j IN R) ==> vsum(0..i) f IN R`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[VSUM_CLAUSES_NUMSEG; LE_0];
      ALL_TAC] THEN
    INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN
    REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `r = 0` THENL
     [ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_RID; MULT_CLAUSES;
                      ADD_CLAUSES; ETA_AX];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`U:complex->complex`;
                   `\z. (U:complex->complex) z pow r`] QEXP1_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM complex_pow] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN FIRST_ASSUM MATCH_MP_TAC THEN
      X_GEN_TAC `j:num` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN
      STRIP_TAC THEN
      ASM_CASES_TAC `(j:num) < m0` THENL
       [ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
      SUBGOAL_THEN `(i:num) - j < r * m0` ASSUME_TAC THENL
       [UNDISCH_TAC `i < SUC r * m0` THEN REWRITE_TAC[MULT_CLAUSES] THEN
        ASM_ARITH_TAC;
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      REWRITE_TAC[complex_pow] THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `vsum {m0} (\i. qcoefficient (&1) U i *
                       qcoefficient (&1) (\z. (U:complex->complex) z pow r)
                         (SUC r * m0 - i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_SUPERSET THEN
        REWRITE_TAC[SING_SUBSET; IN_NUMSEG; IN_SING; COMPLEX_VEC_0; LE_0] THEN
        CONJ_TAC THENL [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        ASM_CASES_TAC `(j:num) < m0` THENL
         [ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
        SUBGOAL_THEN `SUC r * m0 - j < r * m0` ASSUME_TAC THENL
         [REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
          ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
        REWRITE_TAC[VSUM_SING; MULT_CLAUSES; ADD_SUB] THEN
        ASM_REWRITE_TAC[]]]) in
  let QPA_SQEXP = prove
   (`!k G (f:complex->complex).
       G subgroup_of modular_group /\
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
           (mat2_adj sl2_s) IN G /\
       modular_form k G f
       ==> qexp1 (modular_slash (&k) sl2_s f) /\
           modular_slash (&k) sl2_s f holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane
                ==> modular_slash (&k) sl2_s f (z + Cx(&1)) =
                    modular_slash (&k) sl2_s f z) /\
           bounded_at_infinity (modular_slash (&k) sl2_s f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(G:mat2->bool) SUBSET
        group_carrier modular_group` ASSUME_TAC THENL
     [UNDISCH_TAC `(G:mat2->bool) subgroup_of modular_group` THEN
      REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `H = {A | A IN group_carrier modular_group /\
               ring_matrix_mul integer_ring
                   (ring_matrix_mul integer_ring sl2_s A) (mat2_adj sl2_s) IN
                       G}` THEN
    SUBGOAL_THEN `modular_form k H
        (modular_slash (&k) sl2_s (f:complex->complex))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `H:mat2->bool`; `sl2_s`;
                     `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN CONJ_TAC THENL
         [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; sl2_s] THEN
          INT_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `A:mat2` THEN STRIP_TAC THEN
        EXISTS_TAC `ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring sl2_s A) (mat2_adj sl2_s)` THEN
        ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN
        SPEC_TAC(`A:mat2`, `A:mat2`) THEN
        REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; mat2_adj; sl2_s;
                    MAT2_EQ] THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN H` ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN
      REWRITE_TAC[IN_ELIM_THM; MODULAR_GROUP_TRANSLATION] THEN
      SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) =
          sl2_t` SUBST1_TAC THENL
       [REWRITE_TAC[sl2_t]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[qexp1] THEN
      MP_TAC(ISPECL [`k:num`; `H:mat2->bool`;
                     `modular_slash (&k) sl2_s (f:complex->complex)`; `1`]
        MODULAR_FORM_QEXPANSION_WIDTH) THEN
      ASM_REWRITE_TAC[LE_REFL];
      ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:num`; `H:mat2->bool`;
                     `modular_slash (&k) sl2_s (f:complex->complex)`; `1`;
                     `z:complex`]
        MODULAR_FORM_TPOW_PERIODIC) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `modular_form k H
          (modular_slash (&k) sl2_s (f:complex->complex))` THEN
      REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
      MESON_TAC[SLASH_ID; MAT2_ID_IN_SL2Z]]) in
  let QPA_SPART = prove
   (`!(k:num) (w:num) (r:num) G (g:complex->complex) (th:complex->complex)
      (R:complex->bool) (m0:num).
       G subgroup_of modular_group /\
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
           (mat2_adj sl2_s) IN G /\
       modular_form k G g /\ modular_form w G th /\ 1 <= r /\
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       (!i. qcoefficient (&1) (modular_slash (&w) sl2_s th) i IN R) /\
       (!i. i < m0
        ==> qcoefficient (&1) (modular_slash (&w) sl2_s th) i = Cx(&0))
       ==> qexp1 (modular_slash (&(k + r * w)) sl2_s (\z. g z * th z pow r)) /\
           (!n. qcoefficient (&1)
            (modular_slash (&(k + r * w)) sl2_s (\z. g z * th z pow r))
                  n =
                vsum (0..n)
                  (\i. qcoefficient (&1) (modular_slash (&k) sl2_s g) i *
                       qcoefficient (&1)
                           (\z. modular_slash (&w) sl2_s th z pow r)
                           (n - i))) /\
           (!n. n < r * m0
                ==> qcoefficient (&1)
                      (modular_slash (&(k + r * w)) sl2_s
                       (\z. g z * th z pow r)) n =
                    Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[QPA_XSLASH] THEN
    MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `g:complex->complex`]
      QPA_SQEXP) THEN
    MP_TAC(ISPECL [`w:num`; `G:mat2->bool`; `th:complex->complex`]
      QPA_SQEXP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
           [`R:complex->bool`; `modular_slash (&w) sl2_s
            (th:complex->complex)`;
                   `m0:num`] QPA_SPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `r:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`modular_slash (&k) sl2_s (g:complex->complex)`;
                   `\z. modular_slash (&w) sl2_s (th:complex->complex) z pow
                       r`]
      QEXP1_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(n:num) - i < r * m0` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]) in
  let QPA_EXPB = prove
   (`!(f:complex->complex) a.
       (?M c. !z. c <= Im z ==> norm(f z) <= M * exp(--a * Im z)) <=>
       bounded_at_infinity (\z. f z * cexp(--(Cx a * ii * z)))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[BOUNDED_AT_INFINITY_ALT; COMPLEX_NORM_MUL; NORM_CEXP; RE_NEG;
                RE_MUL_CX; RE_MUL_II; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
    SUBGOAL_THEN
     `!M y x. x <= M * exp(--a * y) <=> x * exp(a * y) <= M`
     (fun th -> REWRITE_TAC[th]) THEN
    REPEAT GEN_TAC THEN SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_EXP_POS_LT] THEN
    REWRITE_TAC[real_div; GSYM REAL_EXP_NEG; REAL_MUL_LNEG]) in
  let QPA_FARB = prove
   (`!(C:mat2->bool) (P:mat2->complex->complex) (Th:mat2->complex->complex)
      (r:num) (L:real).
       FINITE C /\
       (!x. x IN C ==> bounded_at_infinity (P x)) /\
       (!x. x IN C
            ==> ?M c. !z. c <= Im z
                          ==> norm(Th x z) <= M * exp(--(&2 * pi * L) * Im z))
       ==> ?M c. !z. c <= Im z
                     ==> norm(vsum C (\x. P x z * Th x z pow r)) <=
                         M * exp(--(&2 * pi * (&r * L)) * Im z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN C
          ==> bounded_at_infinity
                (\z. (Th:mat2->complex->complex) x z *
                     cexp(--(Cx(&2 * pi * L) * ii * z)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM QPA_EXPB] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. vsum C (\x. (P:mat2->complex->complex) x z *
                       (Th:mat2->complex->complex) x z pow r)`;
      `&2 * pi * (&r * L)`] QPA_EXPB) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(\z. vsum C (\x. (P:mat2->complex->complex) x z *
                       (Th:mat2->complex->complex) x z pow r) *
           cexp(--(Cx(&2 * pi * (&r * L)) * ii * z))) =
      (\z. vsum C (\x. P x z *
                       (Th x z * cexp(--(Cx(&2 * pi * L) * ii * z))) pow r))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_POW_MUL; GSYM CEXP_N] THEN
      SUBGOAL_THEN
       `Cx(&r) * --(Cx(&2 * pi * L) * ii * z) =
        --(Cx(&2 * pi * (&r * L)) * ii * z)`
      SUBST1_TAC THENL
       [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x z. (P:mat2->complex->complex) x z *
             ((Th:mat2->complex->complex) x z *
              cexp(--(Cx(&2 * pi * L) * ii * z))) pow r`;
      `C:mat2->bool`] BOUNDED_AT_INFINITY_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(P:mat2->complex->complex) x`;
      `\z. ((Th:mat2->complex->complex) x z *
            cexp(--(Cx(&2 * pi * L) * ii * z))) pow r`]
      BOUNDED_AT_INFINITY_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`\z. (Th:mat2->complex->complex) x z *
           cexp(--(Cx(&2 * pi * L) * ii * z))`; `r:num`]
      BOUNDED_AT_INFINITY_POW) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]) in
  let QPA_FAR = prove
   (`!(f:complex->complex) (C:mat2->bool) (P:mat2->complex->complex)
      (Th:mat2->complex->complex) (r:num) (L:real) (n:num).
       f holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
       (!z. z IN upper_halfplane ==> f z = vsum C (\x. P x z * Th x z pow r))
           /\
       FINITE C /\
       (!x. x IN C ==> bounded_at_infinity (P x)) /\
       (!x. x IN C
            ==> ?M c. !z. c <= Im z
                          ==> norm(Th x z) <= M * exp(--(&2 * pi * L) * Im z))
                              /\
       &n < &r * L
       ==> qcoefficient (&1) f n = Cx(&0)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_ZERO_EXP_BOUND THEN
    EXISTS_TAC `&r * L:real` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`C:mat2->bool`; `P:mat2->complex->complex`;
                   `Th:mat2->complex->complex`; `r:num`; `L:real`] QPA_FARB)
                       THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_TAC `c:real`)) THEN
    MAP_EVERY EXISTS_TAC [`M:real`; `max (c:real) (&1)`] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC) in
  let QPA_FAEXP =
    let shift = prove
     (`!(g:num->complex) m. g(m + 1) = g 0
          ==> vsum(0..m) (\j. g(j + 1)) = vsum(0..m) g`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`1`; `g:num->complex`; `0`; `m:num`] VSUM_OFFSET) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `vsum(0..m+1) (g:num->complex) = vsum(0..m) g + g(m + 1)`
        MP_TAC THENL
       [REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; LE_0]; ALL_TAC] THEN
      MP_TAC(ISPECL [`g:num->complex`; `0`; `m + 1`] VSUM_CLAUSES_LEFT) THEN
      REWRITE_TAC[LE_0; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC VECTOR_ARITH) in
    prove
     (`!K G (X:complex->complex) (h0:num).
         EVEN K /\ modular_form K G X /\ 0 < h0 /\
         ((ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G \/
          mat2_neg (ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G)
         ==> qexp1
             (\z. vsum (0..h0-1)
              (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2) X
               z)) /\
             (\z. vsum (0..h0-1)
              (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2) X
               z))
               holomorphic_on upper_halfplane /\
             (!z. z IN upper_halfplane
                  ==> vsum (0..h0-1)
                        (\j. modular_slash (&K)
                         (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                         X (z + Cx(&1))) =
                      vsum (0..h0-1)
                          (\j. modular_slash (&K)
                           (ring_mat2 (&1) (&j) (&0) (&1):mat2) X z)) /\
             bounded_at_infinity
               (\z. vsum (0..h0-1)
                (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2) X
                 z))`,
      REPEAT GEN_TAC THEN
      REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`K:num`; `G:mat2->bool`; `X:complex->complex`; `h0:num`]
        QPA_PERX) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `(\z. vsum (0..h0-1)
         (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2) X z))
          holomorphic_on upper_halfplane /\
        bounded_at_infinity
          (\z. vsum (0..h0-1)
           (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2) X z))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL
                 [`\j z. modular_slash (&K)
                  (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                  (X:complex->complex)
             z`;
                         `upper_halfplane`; `0..h0-1`] HOLOMORPHIC_ON_VSUM)
                         THEN
          REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
          REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
          ASM_SIMP_TAC[SL2Z_DET_POS; MODULAR_GROUP_TRANSLATION];
          MP_TAC(ISPECL
                 [`\j z. modular_slash (&K)
                  (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                  (X:complex->complex)
              z`;
                         `0..h0-1`] BOUNDED_AT_INFINITY_VSUM) THEN
          REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
          REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
          FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULAR_FORM] o
            check (fun th -> concl th = `modular_form K G
                (X:complex->complex)`))
          THEN MESON_TAC[MODULAR_GROUP_TRANSLATION]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!z. z IN upper_halfplane
            ==> vsum (0..h0-1)
                  (\j. modular_slash (&K) (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                   (X:complex->complex)
                         (z + Cx(&1))) =
                vsum (0..h0-1)
                    (\j. modular_slash (&K)
                     (ring_mat2 (&1) (&j) (&0) (&1):mat2) X
                     z)`
      ASSUME_TAC THENL
       [REWRITE_TAC[SLASH_TPOW; int_of_num_th] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `?m. h0 = m + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
         [EXISTS_TAC `h0 - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[ADD_SUB] THEN
        SUBGOAL_THEN `!j. (z + Cx(&1)) + Cx(&j) = z + Cx(&(j + 1))`
          (fun th -> REWRITE_TAC[th]) THENL
         [REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        MP_TAC(SPECL [`\j. (X:complex->complex)(z + Cx(&j))`; `m:num`] shift)
            THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_RID] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[qexp1] THEN
      MP_TAC(ISPECL [`&1:real`; `\z. vsum (0..h0-1)
                       (\j. modular_slash (&K)
                        (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                        (X:complex->complex) z)`]
        QCOEFF) THEN
      ASM_REWRITE_TAC[REAL_LT_01]) in
  let QPA_RING = prove
   (`!R:complex->bool.
       Cx(&1) IN R /\
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       (!x. x IN R ==> --x IN R)
       ==> Cx(&0) IN R /\
           (!n. Cx(&n) IN R) /\
           (!m. Cx(real_of_int m) IN R) /\
           (!x y. x IN R /\ y IN R ==> x - y IN R) /\
           (!x r. x IN R ==> x pow r IN R) /\
           (!(f:num->complex) n. (!i. i <= n ==> f i IN R)
                                 ==> vsum(0..n) f IN R)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x y. x IN (R:complex->bool) /\ y IN R ==> x + y IN R) /\
      (!x y. x IN R /\ y IN R ==> x * y IN R)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:complex`; `y:complex`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&0) IN R` ASSUME_TAC THENL
     [SUBGOAL_THEN `Cx(&0) = Cx(&1) + --Cx(&1)` SUBST1_TAC THENL
       [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. Cx(&n) IN R` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN STRIP_ASSUME_TAC(SPEC `m:int` INT_IMAGE) THEN
      ASM_SIMP_TAC[int_of_num_th; int_neg_th; CX_NEG];
      ASM_SIMP_TAC[complex_sub];
      GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow];
      GEN_TAC THEN INDUCT_TAC THENL
       [REWRITE_TAC[VSUM_CLAUSES_NUMSEG] THEN SIMP_TAC[LE_REFL];
        DISCH_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_ARITH_TAC;
          DISCH_TAC THEN ASM_SIMP_TAC[LE_REFL]]]]) in
  let QPA_XH = prove
   (`!k w G (g:complex->complex) (th:complex->complex) (h:num)
      (R:complex->bool).
       0 < h /\ (ring_mat2 (&1) (&h) (&0) (&1):mat2) IN G /\
       Cx(&1) IN R /\
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       (!x. x IN R ==> --x IN R) /\
       modular_form k G g /\ (!i. qcoefficient (&h) g i IN R) /\
       modular_form w G th /\ (!i. qcoefficient (&h) th i IN R)
       ==> !r i. qcoefficient (&h) (\z. g z * th z pow r) i IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QPA_RING) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[complex_pow; COMPLEX_MUL_RID; ETA_AX] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `(\z. (g:complex->complex) z * th z pow SUC r) =
      (\z. (g z * th z pow r) * th z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_pow] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`(k:num) + r * w`; `G:mat2->bool`;
                  `\z. (g:complex->complex) z * th z pow r`; `h:num`]
      MODULAR_FORM_QEXPANSION_WIDTH) THEN
    MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `th:complex->complex`; `h:num`]
      MODULAR_FORM_QEXPANSION_WIDTH) THEN
    ASM_SIMP_TAC[QPA_XFORM; ARITH_RULE `0 < h ==> 1 <= h`] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`&h:real`; `\z. (g:complex->complex) z * th z pow r`;
                   `th:complex->complex`;
                   `qcoefficient (&h)
                       (\z. (g:complex->complex) z * th z pow r)`;
                   `qcoefficient (&h) (th:complex->complex)`] QCOEFF_MUL) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> try fst(dest_const(rator(rator t))) = "vsum"
                               with Failure _ -> false)) (concl th))) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[]) in
  let QPA_YCOEF = prove
   (`!K (Y:complex->complex) (R:complex->bool) a b e m.
       modular_form K (group_carrier modular_group) Y /\
           4 * a + 6 * b + K = 12 * e /\ e < m /\
       Cx(&1) IN R /\
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       (!x. x IN R ==> --x IN R) /\
       (!i. i < m ==> qcoefficient (&1) Y i IN R)
       ==> !n. qcoefficient (&1) Y n IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QPA_RING) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    X_CHOOSE_THEN `E:complex->complex` STRIP_ASSUME_TAC
      (SPECL [`a:num`; `b:num`] LEVEL_ONE_INTEGRAL_QEXP_CONST_1) THEN
    SUBGOAL_THEN `qexp1 (Y:complex->complex) /\ qexp1 (E:complex->complex)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
       [MAP_EVERY EXISTS_TAC [`K:num`; `group_carrier modular_group`];
        MAP_EVERY EXISTS_TAC [`4 * a + 6 * b`; `group_carrier modular_group`]]
        THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. qcoefficient (&1) (E:complex->complex) i IN
        R` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN
      FIRST_ASSUM(CHOOSE_THEN SUBST1_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Y:complex->complex`; `E:complex->complex`] QEXP1_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`e:num`; `\z. (Y:complex->complex) z * E z`;
                  `R:complex->bool`] LEVEL_ONE_QCOEFF_SUBRING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `12 * e = K + (4 * a + 6 * b)` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term (fun t -> try fst(dest_const(rator(rator t))) = "vsum"
                                   with Failure _ -> false)) (concl th))) THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `i < m:num` ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`R:complex->bool`; `qcoefficient (&1) (Y:complex->complex)`;
                   `qcoefficient (&1) (E:complex->complex)`; `0`; `n +
                       1`; `n:num`]
      QPA_UNITDIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT1 LT; ARITH_RULE `n + 0 < n + 1`] THEN
    EXISTS_TAC `Cx(&1)` THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID]) in
  let QPA_SFIN = prove
   (`!k w r G (g:complex->complex) (th:complex->complex) (R:complex->bool)
      m0 L n v.
       G subgroup_of modular_group /\
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
           (mat2_adj sl2_s) IN G /\
       modular_form k G g /\ modular_form w G th /\ 1 <= r /\
       Cx(&1) IN R /\
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       (!x. x IN R ==> --x IN R) /\
       (!i. qcoefficient (&1) (modular_slash (&w) sl2_s th) i IN R) /\
       (!i. i < m0
        ==> qcoefficient (&1) (modular_slash (&w) sl2_s th) i = Cx(&0)) /\
       v IN R /\
           v * qcoefficient (&1) (modular_slash (&w) sl2_s th) m0 = Cx(&1) /\
       (!i. i < L
            ==> qcoefficient (&1)
                (modular_slash (&(k + r * w)) sl2_s (\z. g z * th z pow r)) i
                IN R) /\
       n + r * m0 < L
       ==> qcoefficient (&1) (modular_slash (&k) sl2_s g) n IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:complex->bool` QPA_RING) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `w:num`; `r:num`; `G:mat2->bool`;
                  `g:complex->complex`; `th:complex->complex`;
                  `R:complex->bool`; `m0:num`] QPA_SPART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `th:complex->complex`] QPA_SQEXP)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
           [`R:complex->bool`; `modular_slash (&w) sl2_s
            (th:complex->complex)`;
                  `m0:num`] QPA_SPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `r:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `L:num`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:complex->bool`;
                   `qcoefficient (&1)
                       (modular_slash (&k) sl2_s (g:complex->complex))`;
                   `qcoefficient (&1)
                       (\z. modular_slash (&w) sl2_s (th:complex->complex) z
                                     pow r)`;
                   `(r:num) * m0`; `L:num`; `n:num`] QPA_UNITDIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(v:complex) pow r` THEN
    ASM_SIMP_TAC[GSYM COMPLEX_POW_MUL; COMPLEX_POW_ONE]) in
  let QPA_SPLIT = prove
   (`!(f:mat2->complex) s h0.
       FINITE s /\ 0 < h0 /\
           (!j. j < h0 ==> (ring_mat2 (&1) (&j) (&0) (&1):mat2) IN s) /\
       sl2_s IN s
       ==> vsum s f =
           vsum (0..h0-1) (\j. f (ring_mat2 (&1) (&j) (&0) (&1):mat2)) +
               f sl2_s +
           vsum
               {x | x IN s /\
                (!j. j < h0 ==> ~(x = (ring_mat2 (&1) (&j) (&0) (&1):mat2))) /\
                     ~(x = sl2_s)} f`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `A =
        IMAGE (\j. (ring_mat2 (&1) (&j) (&0) (&1):mat2)) (0..h0-1)` THEN
    SUBGOAL_THEN `!j. j <= h0 - 1 <=> j < h0` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN s /\
       (!j. j < h0 ==> ~(x = (ring_mat2 (&1) (&j) (&0) (&1):mat2))) /\
           ~(x = sl2_s)} = s DIFF (sl2_s INSERT A)`
    SUBST1_TAC THENL
     [EXPAND_TAC "A" THEN
      ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_INSERT; IN_IMAGE;
                      IN_NUMSEG; LE_0] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (A:mat2->bool) /\ A SUBSET s /\ ~(sl2_s IN A)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "A" THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IN_NUMSEG; LE_0] THEN
      MESON_TAC[QPA_TPOW_FACTS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_DIFF; INSERT_SUBSET; FINITE_INSERT; VSUM_CLAUSES] THEN
    EXPAND_TAC "A" THEN
    MP_TAC(ISPECL
           [`\j. (ring_mat2 (&1) (&j) (&0) (&1):mat2)`; `f:mat2->complex`;
            `0..h0-1`]
      VSUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[QPA_TPOW_FACTS; FINITE_NUMSEG] THEN MESON_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_ACCEPT_TAC(VECTOR_ARITH
     `!a b c:complex. a = b + c + (a - (c + b))`)) in
  let QPA_FCPART = prove
   (`!k w r G (g:complex->complex) (th:complex->complex) h0 m0 d.
       G subgroup_of modular_group /\
       FINITE
           {right_coset modular_group G x | x IN group_carrier modular_group}
           /\
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
           (mat2_adj sl2_s) IN G /\
       (!j.
        ~(ring_matrix_mul integer_ring sl2_s (ring_mat2 (&1) j (&0) (&1):mat2)
          IN G)
            /\
            ~(mat2_neg
              (ring_matrix_mul integer_ring sl2_s
               (ring_mat2 (&1) j (&0) (&1):mat2))
                  IN G)) /\
       0 < h0 /\
       ((ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G \/
        mat2_neg (ring_mat2 (&1) (&h0) (&0) (&1):mat2) IN G) /\
       (!j:num. 0 < j /\ j < h0
                ==> ~((ring_mat2 (&1) (&j) (&0) (&1):mat2) IN G) /\
                    ~(mat2_neg (ring_mat2 (&1) (&j) (&0) (&1):mat2) IN
                    G)) /\
       EVEN (k + r * w) /\ modular_form k G g /\ modular_form w G th /\
       (!b. b IN group_carrier modular_group /\
            (!j.
             ~(ring_matrix_mul integer_ring b (ring_mat2 (&1) j (&0) (&1):mat2)
               IN
               G) /\
                 ~(mat2_neg
                   (ring_matrix_mul integer_ring b
                    (ring_mat2 (&1) j (&0) (&1):mat2)) IN G)) /\
            ~(ring_matrix_mul integer_ring b (mat2_adj sl2_s) IN G) /\
            ~(mat2_neg (ring_matrix_mul integer_ring b (mat2_adj sl2_s)) IN G)
            ==> ?M c. !z. c <= Im z
                          ==> norm(modular_slash (&w) b th z) <=
                              M * exp(--(&2 * pi * (&m0 + d)) * Im z))
       ==> ?Y. modular_form (k + r * w) (group_carrier modular_group) Y /\
               !i. &i < &r * (&m0 + d)
                   ==> qcoefficient (&1) Y i =
                       qcoefficient (&1)
                         (\z. vsum (0..h0-1)
                                (\j. modular_slash (&(k + r * w))
                                 (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                                     (\z. g z * th z pow r) z)) i +
                       qcoefficient (&1)
                           (modular_slash (&(k + r * w)) sl2_s
                            (\z. g z * th z pow r)) i`,
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`G:mat2->bool`; `h0:num`]
      EXISTS_FINSET_TRANSVERSAL_ADAPTED_T_S) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
      (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
    ABBREV_TAC `X = \z. (g:complex->complex) z * th z pow r` THEN
    SUBGOAL_THEN `modular_form (k + r * w) G (X:complex->complex)` ASSUME_TAC
    THENL [EXPAND_TAC "X" THEN ASM_SIMP_TAC[QPA_XFORM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_form (k + r * w) (group_carrier modular_group)
        (\z. vsum s
         (\x. modular_slash (&(k + r * w)) x (X:complex->complex) z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_VSUM_SLASH THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `\z. vsum s
        (\x. modular_slash (&(k + r * w)) x (X:complex->complex) z)`
        THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`(k:num) + r * w`; `G:mat2->bool`; `X:complex->complex`;
        `h0:num`]
      QPA_FAEXP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(k:num) + r * w`; `G:mat2->bool`; `X:complex->complex`]
      QPA_SQEXP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(k:num) + r * w`; `group_carrier modular_group`;
                  `\z. vsum s
                      (\x. modular_slash (&(k + r * w)) x (X:complex->complex)
                       z)`;
                  `1`] QPA_PERX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `qexp1
         (\z. vsum s
          (\x. modular_slash (&(k + r * w)) x (X:complex->complex) z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`(k:num) + r * w`; `group_carrier modular_group`]
      THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. vsum s (\x. modular_slash (&(k + r * w)) x (X:complex->complex) z)`;
      `\z. vsum (0..h0-1)
          (\j. modular_slash (&(k + r * w))
           (ring_mat2 (&1) (&j) (&0) (&1):mat2)
           (X:complex->complex) z)`] QEXP1_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\z. vsum s (\x. modular_slash (&(k + r * w)) x (X:complex->complex) z) -
           vsum (0..h0-1)
               (\j. modular_slash (&(k + r * w))
                (ring_mat2 (&1) (&j) (&0) (&1):mat2) X z)`;
      `modular_slash (&(k + r * w)) sl2_s (X:complex->complex)`] QEXP1_SUB)
      THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\z.
      (vsum s (\x. modular_slash (&(k + r * w)) x (X:complex->complex) z) -
            vsum (0..h0-1)
                (\j. modular_slash (&(k + r * w))
                 (ring_mat2 (&1) (&j) (&0) (&1):mat2) X z)) -
           modular_slash (&(k + r * w)) sl2_s X z`;
      `{x | x IN s /\
        (!j. j < h0 ==> ~(x = (ring_mat2 (&1) (&j) (&0) (&1):mat2))) /\
            ~(x = sl2_s)}`;
      `\x. modular_slash (&k) x (g:complex->complex)`;
      `\x. modular_slash (&w) x (th:complex->complex)`;
      `r:num`; `&m0 + d:real`; `i:num`] QPA_FAR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[ETA_AX]];
        ASM_SIMP_TAC[];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
               [`\x. modular_slash (&(k + r * w)) x (X:complex->complex) z`;
                       `s:mat2->bool`; `h0:num`] QPA_SPLIT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        EXPAND_TAC "X" THEN REWRITE_TAC[QPA_XSLASH] THEN
        MATCH_ACCEPT_TAC(VECTOR_ARITH
         `!a b c:complex. ((a + b + c) - a) - b = c`);
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:mat2->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULAR_FORM] o
          check (fun th -> concl th = `modular_form k G (g:complex->complex)`))
        THEN ASM_SMT_TAC[SUBSET];
        REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `exp`)) (concl th))) THEN
        ASM_SMT_TAC[SUBSET];
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]) in
  prove
   (`!G h (R:complex->bool) k w g th m0 d n.
       G subgroup_of modular_group /\
       FINITE
           {right_coset modular_group G x | x IN group_carrier modular_group}
           /\
       0 < h /\ (ring_mat2 (&1) (&h) (&0) (&1):mat2) IN G /\
       ring_matrix_mul integer_ring (ring_matrix_mul integer_ring sl2_s sl2_t)
           (mat2_adj sl2_s) IN G /\
       Cx(&1) IN R /\
       (!x y. x IN R /\ y IN R ==> x + y IN R /\ x * y IN R) /\
       (!x. x IN R ==> --x IN R) /\
       EVEN (k + w) /\
       modular_form k G g /\ (!i. qcoefficient (&h) g i IN R) /\
       modular_form w G th /\ (!i. qcoefficient (&h) th i IN R) /\
       w < 12 * m0 /\
       (!i. i < m0
        ==> qcoefficient (&1) (modular_slash (&w) sl2_s th) i = Cx(&0)) /\
       (?v. v IN R /\
        v * qcoefficient (&1) (modular_slash (&w) sl2_s th) m0 = Cx(&1)) /\
       (!i. qcoefficient (&1) (modular_slash (&w) sl2_s th) i IN R) /\
       &0 < d /\
       (!b. b IN group_carrier modular_group /\
            (!j.
             ~(ring_matrix_mul integer_ring b (ring_mat2 (&1) j (&0) (&1):mat2)
               IN
               G) /\
                 ~(mat2_neg
                   (ring_matrix_mul integer_ring b
                    (ring_mat2 (&1) j (&0) (&1):mat2)) IN G)) /\
            ~(ring_matrix_mul integer_ring b (mat2_adj sl2_s) IN G) /\
            ~(mat2_neg (ring_matrix_mul integer_ring b (mat2_adj sl2_s)) IN G)
            ==> ?M c. !z. c <= Im z
                          ==> norm(modular_slash (&w) b th z) <=
                              M * exp(--(&2 * pi * (&m0 + d)) * Im z))
       ==> qcoefficient (&1) (modular_slash (&k) sl2_s g) n IN R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `?j. ring_matrix_mul integer_ring sl2_s (ring_mat2 (&1) j (&0) (&1):mat2)
         IN
         G \/
          mat2_neg
              (ring_matrix_mul integer_ring sl2_s
               (ring_mat2 (&1) j (&0) (&1):mat2))
                  IN G`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `j:int`) THEN
      MP_TAC(SPECL [`G:mat2->bool`; `h:num`; `R:complex->bool`; `k:num`;
                    `g:complex->complex`; `j:int`] QPA_DEGEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM]) THEN
    MP_TAC(SPEC `R:complex->bool` QPA_RING) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`G:mat2->bool`; `h:num`] QPA_WIDTH) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN(X_CHOOSE_THEN `h0:num`
      (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
    MP_TAC(SPECL [`k:num`; `w:num`; `m0:num`; `n:num`; `d:real`] QPA_PARAMS)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `a:num`
      (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `EVEN (k + r * w) /\ 1 <= r` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `EVEN (k + w)` THEN UNDISCH_TAC `ODD r` THEN
        REWRITE_TAC[EVEN_ADD; EVEN_MULT; GSYM NOT_EVEN] THEN CONV_TAC TAUT;
        REWRITE_TAC[ARITH_RULE `1 <= r <=> ~(r = 0)`] THEN
        DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[ODD]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:num`; `w:num`; `r:num`; `G:mat2->bool`;
                  `g:complex->complex`; `th:complex->complex`; `h0:num`;
                  `m0:num`; `d:real`] QPA_FCPART) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Y:complex->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`k:num`; `w:num`; `r:num`; `G:mat2->bool`;
                  `g:complex->complex`; `th:complex->complex`;
                  `R:complex->bool`; `m0:num`] QPA_SPART) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN `!i. qcoefficient (&h)
        (\z. (g:complex->complex) z * th z pow r) i
        IN R`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`k:num`; `w:num`; `G:mat2->bool`; `g:complex->complex`;
                    `th:complex->complex`; `h:num`; `R:complex->bool`] QPA_XH)
                        THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. &i < &r * (&m0 + (d:real))
          ==> qcoefficient (&1)
                (\z. vsum (0..h0-1)
                       (\j. modular_slash (&(k + r * w))
                        (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                            (\z. (g:complex->complex) z * th z pow r) z)) i
              IN R`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`(k:num) + r * w`; `G:mat2->bool`;
                    `\z. (g:complex->complex) z * th z pow r`; `h:num`;
                        `h0:num`;
                    `i:num`] QPA_TPART) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[QPA_XFORM];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. qcoefficient (&1) (Y:complex->complex) i IN
        R` ASSUME_TAC THENL
     [MATCH_MP_TAC QPA_YCOEF THEN
      MAP_EVERY EXISTS_TAC [`(k:num) + r * w`; `a:num`; `b:num`; `e:num`;
          `(r:num) * m0`]
          THEN
      ASM_REWRITE_TAC[] THEN
       (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&i < &r * (&m0 + (d:real))` ASSUME_TAC THENL
         [REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
          MATCH_MP_TAC(REAL_ARITH `(x:real) < a /\ &0 <= b ==> x < a + b`) THEN
          CONJ_TAC THENL
           [ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LT];
            MATCH_MP_TAC REAL_LE_MUL THEN
            ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE]];
          ASM_SIMP_TAC[COMPLEX_ADD_RID]]);
      ALL_TAC] THEN
    MATCH_MP_TAC QPA_SFIN THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `r:num`; `G:mat2->bool`;
      `th:complex->complex`; `m0:num`; `n + r * m0 + 1`; `v:complex`] THEN
    ASM_REWRITE_TAC[ARITH_RULE `n + r * m0 < n + r * m0 + 1`] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&i < &r * (&m0 + (d:real))` ASSUME_TAC THENL
     [UNDISCH_TAC `i < n + r * m0 + 1` THEN
      REWRITE_TAC[ARITH_RULE `i < n + r * m0 + 1 <=> i <= n + r * m0`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD;
                  GSYM REAL_OF_NUM_MUL] THEN
      UNDISCH_TAC `&n < &r * (d:real)` THEN REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (modular_slash (&(k + r * w)) sl2_s
          (\z. (g:complex->complex) z * th z pow r)) i =
      qcoefficient (&1) (Y:complex->complex) i -
      qcoefficient (&1)
        (\z. vsum (0..h0-1)
               (\j. modular_slash (&(k + r * w))
                (ring_mat2 (&1) (&j) (&0) (&1):mat2)
                    (\z. (g:complex->complex) z * th z pow r) z)) i`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]]);;
