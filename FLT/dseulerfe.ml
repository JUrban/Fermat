(* ========================================================================= *)
(* Strong multiplicity one for L-series with Euler products and functional   *)
(* equations: two Deligne-Serre comparison theorems.                         *)
(*                                                                           *)
(* The theorems are DS_EQ_OF_FINITE_EULER_PRODUCT_FE_NORM_COEFF_TWO and      *)
(* DS_EQ_OF_EULER_PRODUCT_FE_RAT_LEVEL, which applies the first. Polynomials *)
(* are in poly_ring complex_ring (:1); helpers are local lets.               *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/ringtheory.ml";;
needs "Library/prime.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/mf_lseries.ml";;

(* ------------------------------------------------------------------------- *)
(* Finite Euler products related by a functional equation coincide under     *)
(* the root-norm and quadratic-coefficient conditions.                       *)
(* ------------------------------------------------------------------------- *)

let DS_EQ_OF_FINITE_EULER_PRODUCT_FE_NORM_COEFF_TWO =
  let DS_CPRODUCT_SEPARATE = prove
   (`!(S:num->bool) (ff:num->complex->complex) (gg:num->complex->complex)
      (w:complex) (p:num).
       FINITE S /\ p IN S /\ ~(w = Cx(&0)) /\
       (!z:num->complex.
          cproduct S (\q. ff q (z q)) = w * cproduct S (\q. gg q (z q))) /\
       (!q. q IN S ==> ?a. ~(ff q a = Cx(&0)) /\ ~(gg q a = Cx(&0)))
       ==> ?c. ~(c = Cx(&0)) /\ !x. ff p x = c * gg p x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM]) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
    ABBREV_TAC `KF = cproduct (S DELETE p) (\q. (ff:num->complex->complex) q (a
      q))` THEN
    ABBREV_TAC `KG = cproduct (S DELETE p) (\q. (gg:num->complex->complex) q (a
      q))` THEN
    SUBGOAL_THEN `~(KF = Cx(&0)) /\ ~(KG = Cx(&0))` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["KF"; "KG"] THEN
      ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE; IN_DELETE] THEN
        ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `w * KG / KF:complex` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ENTIRE; complex_div; COMPLEX_INV_EQ_0];
      ALL_TAC] THEN
    X_GEN_TAC `x:complex` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\q:num. if q = p then x else (a:num->complex)
      q`) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `S = (p:num) INSERT (S DELETE p)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV o DEPTH_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    SUBGOAL_THEN
     `!H:num->complex->complex.
        cproduct (S DELETE p) (\q. H q (if q = p then x else (a:num->complex)
          q)) =
        cproduct (S DELETE p) (\q. H q (a q))`
     (fun th -> REWRITE_TAC[th])
    THENL [GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE];
           ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(KF = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD) in
  let DS_FINITE_DIRICHLET_UNIQUE = prove
   (`!(N:num->bool) (d:num->complex) (s0:real).
       FINITE N /\ (!n. n IN N ==> 1 <= n) /\
       (!s. s0 <= s ==> vsum N (\n. d n / Cx(&n) cpow Cx s) = Cx(&0))
       ==> !n. n IN N ==> d n = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[]
     `~(?n. n IN N /\ ~((d:num->complex) n = Cx(&0)))
      ==> !n. n IN N ==> d n = Cx(&0)`) THEN
    GEN_REWRITE_TAC RAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
    ABBREV_TAC `(a:real) = abs s0` THEN
    SUBGOAL_THEN `!n. n IN N ==> ~(Cx(&n) = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
      ALL_TAC] THEN
    ABBREV_TAC
     `u = \j. vsum N (\n. (d:num->complex) n *
                  ((Cx(&(m:num)) cpow Cx a / Cx(&n) cpow Cx a) *
                   (Cx(&(m:num)) / Cx(&n)) pow j))` THEN
    SUBGOAL_THEN `!j. (u:num->complex) j = Cx(&0)` ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN EXPAND_TAC "u" THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a + &j:real`) THEN
      ANTS_TAC THENL [EXPAND_TAC "a" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `( * ) (Cx(&(m:num)) cpow Cx(a + &j))`) THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; COMPLEX_MUL_RZERO] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[BETA_THM; CX_ADD; CPOW_ADD; CPOW_N; COMPLEX_POW_DIV] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `~(Cx(&n) cpow Cx a = Cx(&0)) /\ ~(Cx(&n) pow j = Cx(&0))`
      MP_TAC THENL [ASM_SIMP_TAC[CPOW_EQ_0; COMPLEX_POW_EQ_0]; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `((u:num->complex) --> (d:num->complex) m) sequentially` MP_TAC
      THENL
     [ALL_TAC;
      SUBGOAL_THEN `u = (\j:num. Cx(&0))` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      REWRITE_TAC[LIM_CONST_EQ; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
      ASM_SMT_TAC[]] THEN
    EXPAND_TAC "u" THEN
    SUBGOAL_THEN
     `(d:num->complex) m = vsum N (\n. if n = m then d m else Cx(&0))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `n:num = m` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[COMPLEX_DIV_REFL; CPOW_EQ_0; COMPLEX_POW_ONE;
                   COMPLEX_MUL_LID; COMPLEX_MUL_RID; LIM_CONST];
      ALL_TAC] THEN
    ASM_CASES_TAC `(d:num->complex) n = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; LIM_CONST] THEN
    SUBGOAL_THEN `(m:num) < n` ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_CASES]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    MATCH_MP_TAC LIM_POWN THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `(&0:real) < &n` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT]) in
  let DS_NPRODUCT_EXP_INJ = prove
   (`!(S:num->bool) (k:num->num) (k':num->num).
       FINITE S /\ (!p. p IN S ==> prime p) /\
       (!p. ~(p IN S) ==> k p = 0 /\ k' p = 0) /\
       nproduct S (\p. p EXP k p) = nproduct S (\p. p EXP k' p)
       ==> k = k'`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `q:num` THEN
    ASM_CASES_TAC `(q:num) IN S` THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `prime q` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!f:num->num i. i IN S ==> ~(i EXP f i = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `!f:num->num. index q (nproduct S (\p. p EXP f p)) = f q`
     (fun th -> FIRST_X_ASSUM(MP_TAC o AP_TERM `index q`) THEN
                REWRITE_TAC[th])
    THEN
    X_GEN_TAC `f:num->num` THEN ASM_SIMP_TAC[INDEX_NPRODUCT] THEN
    TRANS_TAC EQ_TRANS `nsum S (\i. if i = q then (f:num->num) q else 0)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[NSUM_DELTA]] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime i` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INDEX_EXP; INDEX_PRIME] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES]) in
  let DS_PRIME_MONOMIAL_INDEP = prove
   (`!(S:num->bool) (K:(num->num)->bool) (c:(num->num)->complex) (s0:real).
       FINITE S /\ (!p. p IN S ==> prime p) /\ FINITE K /\
       (!k p. k IN K /\ ~(p IN S) ==> k p = 0) /\
       (!s. s0 <= s
            ==> vsum K (\k. c k * cproduct S
                                    (\p. (Cx(&p) cpow --Cx s) pow (k p))) =
                Cx(&0))
       ==> !k. k IN K ==> c k = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!k k'. k IN K /\ k' IN K /\
             nproduct S (\p. p EXP k p) = nproduct S (\p. p EXP k' p)
             ==> k = k'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC DS_NPRODUCT_EXP_INJ THEN
      EXISTS_TAC `S:num->bool` THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `d = \n. (c:(num->num)->complex)
                          (@k. k IN K /\ nproduct S (\p. p EXP k p) = n)` THEN
    SUBGOAL_THEN
     `!k. k IN K ==> (d:num->complex) (nproduct S (\p. p EXP k p)) = c k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`IMAGE (\k. nproduct S (\p. p EXP k p)) (K:(num->num)->bool)`;
      `d:num->complex`; `s0:real`] DS_FINITE_DIRICHLET_UNIQUE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
      ASM_SIMP_TAC[NPRODUCT_EQ_0; EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`\k:num->num. nproduct S (\p. p EXP k p)`;
      `\n. (d:num->complex) n / Cx(&n) cpow Cx s`;
      `K:(num->num)->bool`] VSUM_IMAGE) THEN
    ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_SMT_TAC[];
                   DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num->num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[CPOW_NPRODUCT; CPOW_NUM_EXP; CPOW_NEG; COMPLEX_POW_INV;
                 CPRODUCT_INV; complex_div]) in
  let CPRODUCT_VSUM_NUMSEG_EXPAND = prove
   (`!s (f:A->num->complex) E.
          FINITE s
          ==> cproduct s (\i. vsum(0..E) (f i)) =
              vsum {e | (!i. i IN s ==> e i <= E) /\
                        (!i. ~(i IN s) ==> e i = 0)}
                   (\e. cproduct s (\i. f i (e i)))`,
    let cross_lemma = prove
     (`!s t (f:num->complex) (g:(A->num)->complex).
            FINITE s /\ FINITE t
            ==> vsum (s CROSS t) (\z. f(FST z) * g(SND z)) =
                vsum s f * vsum t g`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_VSUM_PRODUCT o rand o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CROSS] THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]) in
    REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[CPRODUCT_CLAUSES; NOT_IN_EMPTY] THEN
      SUBGOAL_THEN `{e:A->num | !i. e i = 0} = {\i. 0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_SING] THEN
        REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM];
        ALL_TAC] THEN
      REWRITE_TAC[VSUM_SING; CPRODUCT_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`f:A->num->complex`; `E:num`] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    ABBREV_TAC
     `Ft = {e | (!i. i IN t ==> e i <= E) /\ (!i:A. ~(i IN t) ==> e i = 0)}`
       THEN
    SUBGOAL_THEN `FINITE(Ft:(A->num)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Ft" THEN
      MP_TAC(ISPECL [`0`; `E + 1`; `0..E`; `CARD(t:A->bool)`; `t:A->bool`]
        HAS_SIZE_FUNSPACE) THEN
      ASM_REWRITE_TAC[HAS_SIZE; CARD_NUMSEG; FINITE_NUMSEG; IN_NUMSEG; LE_0]
        THEN
      ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{e | (!i. i IN a INSERT t ==> e i <= E) /\
           (!i:A. ~(i IN a INSERT t) ==> e i = 0)} =
      IMAGE (\(j,e) i. if i = a then j else e i) ((0..E) CROSS Ft)`
    SUBST1_TAC THENL
     [EXPAND_TAC "Ft" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                  IN_NUMSEG; LE_0; IN_INSERT] THEN
      X_GEN_TAC `e:A->num` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC
          [`(e:A->num) a`; `\i. if i = a then 0 else (e:A->num) i`] THEN
        REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[];
        REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`j:num`; `g:A->num`] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`j1:num`; `f1:A->num`; `j2:num`; `f2:A->num`] THEN
      EXPAND_TAC "Ft" THEN REWRITE_TAC[IN_ELIM_THM; PAIR_EQ; FUN_EQ_THM] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN REWRITE_TAC[];
        X_GEN_TAC `i:A` THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN
        ASM_CASES_TAC `i:A = a` THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum ((0..E) CROSS Ft)
          (\z. (f:A->num->complex) a (FST z) * cproduct t
           (\i. f i (SND z i)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[cross_lemma; FINITE_NUMSEG] THEN REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; o_DEF]
        THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `g:A->num`] THEN
      EXPAND_TAC "Ft" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[]]) in
  let DS_EULER_POLY_IDENTITY_EXTEND = prove
   (`!(S:num->bool) (a:num->num->complex) (b:num->num->complex) (w:complex)
      (E:num) (s0:real).
       FINITE S /\ (!p. p IN S ==> prime p) /\
       (!s. s0 <= s
            ==> cproduct S
                  (\p. vsum(0..E) (\i. a p i * (Cx(&p) cpow --Cx s) pow i)) =
                w * cproduct S
                  (\p. vsum(0..E) (\i. b p i * (Cx(&p) cpow --Cx s) pow i)))
       ==> !z:num->complex.
             cproduct S (\p. vsum(0..E) (\i. a p i * z p pow i)) =
             w * cproduct S (\p. vsum(0..E) (\i. b p i * z p pow i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `K = {e:num->num | (!i. i IN S ==> e i <= E) /\
                        (!i. ~(i IN S) ==> e i = 0)}` THEN
    SUBGOAL_THEN `FINITE(K:(num->num)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN
      MP_TAC(ISPECL [`0`; `E + 1`; `0..E`; `CARD(S:num->bool)`; `S:num->bool`]
        HAS_SIZE_FUNSPACE) THEN
      ASM_REWRITE_TAC[HAS_SIZE; CARD_NUMSEG; FINITE_NUMSEG; IN_NUMSEG; LE_0]
        THEN
      ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k:num->num. k IN K
          ==> cproduct S (\p. (a:num->num->complex) p (k p)) -
              w * cproduct S (\p. (b:num->num->complex) p (k p)) = Cx(&0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DS_PRIME_MONOMIAL_INDEP THEN
      MAP_EVERY EXISTS_TAC [`S:num->bool`; `s0:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "K" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CPRODUCT_VSUM_NUMSEG_EXPAND; CPRODUCT_MUL] THEN
      ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; GSYM COMPLEX_MUL_ASSOC;
                   VSUM_COMPLEX_LMUL] THEN
      DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[COMPLEX_SUB_0];
      ALL_TAC] THEN
    X_GEN_TAC `z:num->complex` THEN
    ASM_SIMP_TAC[CPRODUCT_VSUM_NUMSEG_EXPAND; CPRODUCT_MUL] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `k:num->num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num->num`) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]) in
  let DS_POLYFUN_MUL = prove
   (`!n m (a:num->complex) (b:num->complex).
       ?c. !x. vsum(0..n) (\i. a i * x pow i) * vsum(0..m) (\j. b j * x pow j) =
               vsum(0..n+m) (\k. c k * x pow k)`,
    let cross_lemma = prove
     (`!s t (f:A->complex) (g:B->complex).
            FINITE s /\ FINITE t
            ==> vsum (s CROSS t) (\z. f(FST z) * g(SND z)) =
                vsum s f * vsum t g`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_VSUM_PRODUCT o rand o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CROSS] THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]) in
    REPEAT GEN_TAC THEN
    EXISTS_TAC
     `\k. vsum {z | z IN (0..n) CROSS (0..m) /\ FST z + SND z = k}
               (\z. (a:num->complex)(FST z) * (b:num->complex)(SND z))` THEN
    X_GEN_TAC `x:complex` THEN
    SIMP_TAC[GSYM cross_lemma; FINITE_NUMSEG] THEN REWRITE_TAC[] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_RESTRICT; FINITE_CROSS;
             FINITE_NUMSEG] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum(0..n+m)
        (\k. vsum {z | z IN (0..n) CROSS (0..m) /\ FST z + SND z = k}
                  (\z. ((a:num->complex)(FST z) * x pow FST z) *
                       ((b:num->complex)(SND z) * x pow SND z)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_GROUP THEN
      SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                  IN_NUMSEG] THEN
      ARITH_TAC;
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[COMPLEX_POW_ADD] THEN
      CONV_TAC COMPLEX_RING]) in
  let DS_POLYFUN_MONO = prove
   (`!n N (c:num->complex).
       n <= N
       ==> ?d. !x. vsum(0..n) (\i. c i * x pow i) =
                   vsum(0..N) (\i. d i * x pow i)`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `\i. if i <= n then (c:num->complex) i else Cx(&0)` THEN
    X_GEN_TAC `x:complex` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum(0..n) (\i. (if i <= n then (c:num->complex) i else Cx(&0)) *
                      x pow i)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0; COMPLEX_VEC_0] THEN
      CONJ_TAC THENL [GEN_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]]) in
  let DS_POLY_REFLECT_EVAL = prove
   (`!(P:(1->num)->complex) N (q:complex) (x:complex).
       P IN ring_carrier(poly_ring complex_ring (:1)) /\
       poly_deg complex_ring P <= N /\ ~(x = Cx(&0)) /\ ~(q = Cx(&0))
       ==> x pow N * poly_eval complex_ring P (inv(q * x)) =
           vsum(0..N) (\i. (coeff (N - i) P * inv q pow (N - i)) * x pow i)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. poly_eval complex_ring P z = vsum(0..N) (\i. coeff i P * z pow i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0; COMPLEX_VEC_0] THEN
      CONJ_TAC THENL [GEN_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `P:(1->num)->complex`; `i:num`]
        COEFF_ABOVE_DEG) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ASM_ARITH_TAC];
        SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO]];
      ALL_TAC] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    GEN_REWRITE_TAC LAND_CONV [VSUM_REFLECT] THEN
    REWRITE_TAC[LT; SUB_0] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ABBREV_TAC `(j:num) = N - i` THEN
    SUBGOAL_THEN `(N:num) = j + i` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
      THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_INV_MUL; COMPLEX_POW_MUL;
                COMPLEX_POW_INV] THEN
    SUBGOAL_THEN `~((x:complex) pow j = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD]) in
  let DS_CPOW_FE_TERMS = prove
   (`!p s (m:int) M.
       ~(p = 0) /\ abs m <= &M
       ==> Cx(&p) cpow (Cx s - Cx(&1)) = inv(Cx(&p) * Cx(&p) cpow --Cx s) /\
           Cx(&p) cpow (Cx(real_of_int m) * --Cx s) *
           (Cx(&p) cpow --Cx s) pow M =
           (Cx(&p) cpow --Cx s) pow (num_of_int(m + &M))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ] THEN
    ABBREV_TAC `L = clog(Cx(&p))` THEN
    SUBGOAL_THEN `Cx(&p) = cexp L` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CEXP_CLOG THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CEXP_ADD; GSYM CEXP_NEG; GSYM CEXP_N] THEN
    SUBGOAL_THEN `&(num_of_int(m + &M)):real = real_of_int m + &M`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `m + &M:int` INT_OF_NUM_OF_INT) THEN
      ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
      REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[CX_ADD] THEN
    CONV_TAC COMPLEX_RING) in
  let DS_POLYFUN_FACTOR3 = prove
   (`!k N (c:num->complex) (R:(1->num)->complex) E.
       R IN ring_carrier(poly_ring complex_ring (:1)) /\
       k + N + poly_deg complex_ring R <= E
       ==> ?a. !x. x pow k * vsum(0..N) (\i. c i * x pow i) *
                   poly_eval complex_ring R x =
                   vsum(0..E) (\i. a i * x pow i)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?c1:num->complex. !x. x pow k = vsum(0..k) (\i. c1 i * x pow
      i)`
    (X_CHOOSE_TAC `c1:num->complex`) THENL
     [EXISTS_TAC `\i:num. if i = (k:num) then Cx(&1) else Cx(&0)` THEN
      X_GEN_TAC `x:complex` THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum(0..k) (\i. if i = k then (x:complex) pow k else vec 0)`
        THEN
      CONJ_TAC THENL
       [REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0; LE_REFL];
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `N:num`; `c1:num->complex`; `c:num->complex`]
      DS_POLYFUN_MUL) THEN
    DISCH_THEN(X_CHOOSE_TAC `c2:num->complex`) THEN
    MP_TAC(ISPECL [`k + N:num`; `poly_deg complex_ring (R:(1->num)->complex)`;
                   `c2:num->complex`; `\i. coeff i (R:(1->num)->complex)`]
      DS_POLYFUN_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c3:num->complex`) THEN
    MP_TAC(ISPECL [`(k + N) + poly_deg complex_ring (R:(1->num)->complex)`;
                   `E:num`; `c3:num->complex`] DS_POLYFUN_MONO) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num->complex`) THEN
    EXISTS_TAC `d:num->complex` THEN X_GEN_TAC `x:complex` THEN
    ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]) in
  let DS_EULER_FUN_IDENTITY_EXTEND = prove
   (`!(S:num->bool) (ff:num->complex->complex) (gg:num->complex->complex)
      (w:complex) (E:num) (s0:real).
       FINITE S /\ (!p. p IN S ==> prime p) /\
       (!p. p IN S
            ==> (?a. !x. ff p x = vsum(0..E) (\i. a i * x pow i)) /\
                (?b. !x. gg p x = vsum(0..E) (\i. b i * x pow i))) /\
       (!s. s0 <= s
            ==> cproduct S (\p. ff p (Cx(&p) cpow --Cx s)) =
                w * cproduct S (\p. gg p (Cx(&p) cpow --Cx s)))
       ==> !z:num->complex.
             cproduct S (\p. ff p (z p)) = w * cproduct S (\p. gg p (z p))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
                FORALL_AND_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`S:num->bool`; `a:num->num->complex`;
                   `b:num->num->complex`; `w:complex`; `E:num`; `s0:real`]
      DS_EULER_POLY_IDENTITY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> X_GEN_TAC `z:num->complex` THEN
        MP_TAC(SPEC `z:num->complex` th)) THEN
      MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]]) in
  let DS_FE_FACTORS = prove
   (`!p s (m:int) M N (R1:(1->num)->complex) (R2:(1->num)->complex).
       ~(p = 0) /\ abs m <= &M /\
       R1 IN ring_carrier(poly_ring complex_ring (:1)) /\
       poly_deg complex_ring R1 <= N
       ==> (Cx(&p) cpow --Cx s) pow num_of_int(m + &M) *
           vsum(0..N) (\i. (coeff (N - i) R1 * inv(Cx(&p)) pow (N - i)) *
                           (Cx(&p) cpow --Cx s) pow i) *
           poly_eval complex_ring R2 (Cx(&p) cpow --Cx s) =
           ((Cx(&p) cpow --Cx s) pow M * (Cx(&p) cpow --Cx s) pow N) *
           (Cx(&p) cpow (Cx(real_of_int m) * --Cx s) *
            (poly_eval complex_ring R1 (Cx(&p) cpow (Cx s - Cx(&1))) *
             poly_eval complex_ring R2 (Cx(&p) cpow --Cx s))) /\
           (Cx(&p) cpow --Cx s) pow M *
           vsum(0..N) (\i. (coeff (N - i) R1 * inv(Cx(&p)) pow (N - i)) *
                           (Cx(&p) cpow --Cx s) pow i) *
           poly_eval complex_ring R2 (Cx(&p) cpow --Cx s) =
           ((Cx(&p) cpow --Cx s) pow M * (Cx(&p) cpow --Cx s) pow N) *
           (poly_eval complex_ring R2 (Cx(&p) cpow --Cx s) *
            poly_eval complex_ring R1 (Cx(&p) cpow (Cx s - Cx(&1))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&p) cpow --Cx s = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `s:real`; `m:int`; `M:num`] DS_CPOW_FE_TERMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`R1:(1->num)->complex`; `N:num`; `Cx(&p)`;
                   `Cx(&p) cpow --Cx s`] DS_POLY_REFLECT_EVAL) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING) in
  let DS_FE_POLY_IDENTITY = prove
   (`!(S:num->bool) (e:num->int) (w:complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex)
      (P':num->(1->num)->complex) (Q':num->(1->num)->complex) (sigma0:real).
        FINITE S /\ (!p. p IN S ==> prime p) /\
        (!p. p IN S
             ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 P' p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 Q' p IN ring_carrier(poly_ring complex_ring (:1))) /\
        (!s. sigma0 <= s
             ==> cproduct S
                   (\p. Cx(&p) cpow (Cx(real_of_int(e p)) * --Cx s)) *
                 cproduct S
                   (\p. poly_eval complex_ring (P' p)
                          (Cx(&p) cpow (Cx s - Cx(&1))) *
                        poly_eval complex_ring (Q p) (Cx(&p) cpow --Cx s)) =
                 w * cproduct S
                       (\p. poly_eval complex_ring (P p) (Cx(&p) cpow --Cx s) *
                            poly_eval complex_ring (Q' p)
                              (Cx(&p) cpow (Cx s - Cx(&1)))))
        ==> ?M N. (!p. p IN S
                       ==> abs(e p) <= &M /\
                           poly_deg complex_ring (P' p) <= N /\
                           poly_deg complex_ring (Q' p) <= N) /\
                  !z:num->complex.
                    cproduct S
                     (\p. z p pow num_of_int(e p + &M) *
                          vsum(0..N) (\i. (coeff (N - i) (P' p) *
                                           inv(Cx(&p)) pow (N - i)) *
                                          z p pow i) *
                          poly_eval complex_ring (Q p) (z p)) =
                    w * cproduct S
                     (\p. z p pow M *
                          vsum(0..N) (\i. (coeff (N - i) (Q' p) *
                                           inv(Cx(&p)) pow (N - i)) *
                                          z p pow i) *
                          poly_eval complex_ring (P p) (z p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\p. num_of_int(abs((e:num->int) p))`; `S:num->bool`]
      UPPER_BOUND_FINITE_SET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
    MP_TAC(ISPECL
     [`\p. poly_deg complex_ring ((P':num->(1->num)->complex) p) +
           poly_deg complex_ring ((Q':num->(1->num)->complex) p)`;
      `S:num->bool`] UPPER_BOUND_FINITE_SET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL
     [`\p. poly_deg complex_ring ((P:num->(1->num)->complex) p) +
           poly_deg complex_ring ((Q:num->(1->num)->complex) p)`;
      `S:num->bool`] UPPER_BOUND_FINITE_SET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:num`) THEN
    SUBGOAL_THEN `!p. p IN S ==> abs((e:num->int) p) <= &M` (LABEL_TAC "B1")
    THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `abs((e:num->int) p)` INT_OF_NUM_OF_INT) THEN
      REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[INT_OF_NUM_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN S
          ==> num_of_int((e:num->int) p + &M) <= 2 * M /\
              poly_deg complex_ring ((P':num->(1->num)->complex) p) <= N /\
              poly_deg complex_ring ((Q':num->(1->num)->complex) p) <= N /\
              poly_deg complex_ring ((P:num->(1->num)->complex) p) <= D /\
              poly_deg complex_ring ((Q:num->(1->num)->complex) p) <= D`
    (LABEL_TAC "B2") THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "B1" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `p:num` th)
        (ASSUME `(p:num) IN S`))) THEN
        MP_TAC(SPEC `(e:num->int) p + &M` INT_OF_NUM_OF_INT) THEN
        ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN ASM_INT_ARITH_TAC;
        SUBGOAL_THEN
         `poly_deg complex_ring ((P':num->(1->num)->complex) p) +
          poly_deg complex_ring ((Q':num->(1->num)->complex) p) <= N /\
          poly_deg complex_ring ((P:num->(1->num)->complex) p) +
          poly_deg complex_ring ((Q:num->(1->num)->complex) p) <= D`
        MP_TAC THENL [ASM_SIMP_TAC[]; ARITH_TAC]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `N:num`] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`S:num->bool`;
      `\p x. x pow num_of_int((e:num->int) p + &M) *
             vsum(0..N) (\i. (coeff (N - i) ((P':num->(1->num)->complex) p) *
                              inv(Cx(&p)) pow (N - i)) * x pow i) *
             poly_eval complex_ring ((Q:num->(1->num)->complex) p) x`;
      `\p x. x pow M *
             vsum(0..N) (\i. (coeff (N - i) ((Q':num->(1->num)->complex) p) *
                              inv(Cx(&p)) pow (N - i)) * x pow i) *
             poly_eval complex_ring ((P:num->(1->num)->complex) p) x`;
      `w:complex`; `2 * M + N + D`; `sigma0:real`]
     DS_EULER_FUN_IDENTITY_EXTEND) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      USE_THEN "B2" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `p:num` th)
        (ASSUME `(p:num) IN S`))) THEN
      CONJ_TAC THEN MATCH_MP_TAC DS_POLYFUN_FACTOR3 THEN
      ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (is_forall o concl) o
      check (fun th -> try fst(dest_var(fst(dest_forall(concl th)))) = "s"
                       with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (SPEC
     `cproduct S (\p. (Cx(&p) cpow --Cx s) pow M *
                      (Cx(&p) cpow --Cx s) pow N)`
     (COMPLEX_RING `!c t a w b:complex.
                      t * a = w * b ==> c * (t * a) = w * (c * b)`))) THEN
    ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    (SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
      [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    USE_THEN "B2" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `p:num` th)
        (ASSUME `(p:num) IN S`))) THEN
    USE_THEN "B1" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `p:num` th)
        (ASSUME `(p:num) IN S`))) THEN
    MP_TAC(ISPECL [`p:num`; `s:real`; `(e:num->int) p`; `M:num`; `N:num`;
                   `(P':num->(1->num)->complex) p`;
                   `(Q:num->(1->num)->complex) p`] DS_FE_FACTORS) THEN
    MP_TAC(ISPECL [`p:num`; `s:real`; `(e:num->int) p`; `M:num`; `N:num`;
                   `(Q':num->(1->num)->complex) p`;
                   `(P:num->(1->num)->complex) p`] DS_FE_FACTORS) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let DS_FACTOR3_NONZERO_COMMON = prove
   (`!k N (c:num->complex) (R:(1->num)->complex)
      k' (c':num->complex) (R':(1->num)->complex).
       R IN ring_carrier(poly_ring complex_ring (:1)) /\
       R' IN ring_carrier(poly_ring complex_ring (:1)) /\
       coeff 0 R = Cx(&1) /\ coeff 0 R' = Cx(&1) /\
       ~(c N = Cx(&0)) /\ ~(c' N = Cx(&0))
       ==> ?x. ~(x pow k * vsum(0..N) (\i. c i * x pow i) *
                 poly_eval complex_ring R x = Cx(&0)) /\
               ~(x pow k' * vsum(0..N) (\i. c' i * x pow i) *
                 poly_eval complex_ring R' x = Cx(&0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!s:complex->bool. FINITE s ==> ?x. ~(x IN s)` MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`(:complex)`; `s:complex->bool`] INFINITE_DIFF_FINITE) THEN
      ASM_REWRITE_TAC[EUCLIDEAN_SPACE_INFINITE] THEN
      DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{Cx(&0)} UNION
      {x | vsum(0..N) (\i. (c:num->complex) i * x pow i) = Cx(&0)} UNION
      {x | vsum(0..N) (\i. (c':num->complex) i * x pow i) = Cx(&0)} UNION
      {x | poly_eval complex_ring R x = Cx(&0)} UNION
      {x | poly_eval complex_ring R' x = Cx(&0)}`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_UNION; FINITE_SING] THEN
      ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; COMPLEX_POLYFUN_FINITE_ROOTS] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `N:num`; EXISTS_TAC `N:num`; EXISTS_TAC `0`;
        EXISTS_TAC `0`] THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL; CX_INJ; REAL_OF_NUM_EQ;
                      ARITH_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:complex` THEN
    REWRITE_TAC[IN_UNION; IN_SING; IN_ELIM_THM; DE_MORGAN_THM] THEN
    SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0]) in
  let DS_FE_SEPARATED = prove
   (`!(S:num->bool) (e:num->int) (w:complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex)
      (P':num->(1->num)->complex) (Q':num->(1->num)->complex) (sigma0:real).
        FINITE S /\ (!p. p IN S ==> prime p) /\ ~(w = Cx(&0)) /\
        (!p. p IN S
             ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 P' p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 Q' p IN ring_carrier(poly_ring complex_ring (:1))) /\
        (!p. p IN S
             ==> coeff 0 (P p) = Cx(&1) /\ coeff 0 (Q p) = Cx(&1) /\
                 coeff 0 (P' p) = Cx(&1) /\ coeff 0 (Q' p) = Cx(&1)) /\
        (!s. sigma0 <= s
             ==> cproduct S
                   (\p. Cx(&p) cpow (Cx(real_of_int(e p)) * --Cx s)) *
                 cproduct S
                   (\p. poly_eval complex_ring (P' p)
                          (Cx(&p) cpow (Cx s - Cx(&1))) *
                        poly_eval complex_ring (Q p) (Cx(&p) cpow --Cx s)) =
                 w * cproduct S
                       (\p. poly_eval complex_ring (P p) (Cx(&p) cpow --Cx s) *
                            poly_eval complex_ring (Q' p)
                              (Cx(&p) cpow (Cx s - Cx(&1)))))
        ==> ?M N. (!p. p IN S
                       ==> abs(e p) <= &M /\
                           poly_deg complex_ring (P' p) <= N /\
                           poly_deg complex_ring (Q' p) <= N) /\
                  !p. p IN S
                      ==> ?c. ~(c = Cx(&0)) /\
                              !x. x pow num_of_int(e p + &M) *
                                  vsum(0..N) (\i. (coeff (N - i) (P' p) *
                                                   inv(Cx(&p)) pow (N - i)) *
                                                  x pow i) *
                                  poly_eval complex_ring (Q p) x =
                                  c * (x pow M *
                                       vsum(0..N) (\i. (coeff (N - i) (Q' p) *
                                                   inv(Cx(&p)) pow (N - i)) *
                                                  x pow i) *
                                       poly_eval complex_ring (P p) x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`S:num->bool`; `e:num->int`; `w:complex`;
                  `P:num->(1->num)->complex`; `Q:num->(1->num)->complex`;
                  `P':num->(1->num)->complex`; `Q':num->(1->num)->complex`;
                  `sigma0:real`] DS_FE_POLY_IDENTITY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:num->bool`;
      `\q x. x pow num_of_int((e:num->int) q + &M) *
             vsum(0..N) (\i. (coeff (N - i) ((P':num->(1->num)->complex) q) *
                              inv(Cx(&q)) pow (N - i)) * x pow i) *
             poly_eval complex_ring ((Q:num->(1->num)->complex) q) x`;
      `\q x. x pow M *
             vsum(0..N) (\i. (coeff (N - i) ((Q':num->(1->num)->complex) q) *
                              inv(Cx(&q)) pow (N - i)) * x pow i) *
             poly_eval complex_ring ((P:num->(1->num)->complex) q) x`;
      `w:complex`; `p:num`] DS_CPRODUCT_SEPARATE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC DS_FACTOR3_NONZERO_COMMON THEN
      ASM_SIMP_TAC[SUB_REFL; complex_pow; COMPLEX_MUL_RID; CX_INJ;
                   REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]) in
  let DS_POLYFUN_EQ_COFINITE = prove
   (`!n (a:num->complex) m (b:num->complex) (s:complex->bool).
       FINITE s /\
       (!x. ~(x IN s)
            ==> vsum(0..n) (\i. a i * x pow i) = vsum(0..m) (\i. b i * x pow i))
       ==> !x. vsum(0..n) (\i. a i * x pow i) = vsum(0..m) (\i. b i * x pow i)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`n:num`; `n + m:num`; `a:num->complex`] DS_POLYFUN_MONO) THEN
    MP_TAC(ISPECL [`m:num`; `n + m:num`; `b:num->complex`] DS_POLYFUN_MONO) THEN
    REWRITE_TAC[LE_ADD; LE_ADDR] THEN
    DISCH_THEN(X_CHOOSE_THEN `b':num->complex` (fun th -> REWRITE_TAC[th])) THEN
    DISCH_THEN(X_CHOOSE_THEN `a':num->complex` (fun th -> REWRITE_TAC[th])) THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG; GSYM COMPLEX_SUB_RDISTRIB] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`n + m:num`; `\i. (a':num->complex) i - b' i`]
      COMPLEX_POLYFUN_EQ_0) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MESON[] `(!i:num. P i ==> Q i) <=> ~(?i. P i /\ ~Q i)`] THEN
    MP_TAC(ISPECL [`n + m:num`; `\i. (a':num->complex) i - b' i`]
      COMPLEX_POLYFUN_FINITE_ROOTS) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(:complex)`; `s:complex->bool`] INFINITE_DIFF_FINITE) THEN
    ASM_REWRITE_TAC[EUCLIDEAN_SPACE_INFINITE; INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x | vsum(0..n+m) (\i. ((a':num->complex) i - b' i) * x pow i) =
           Cx(&0)}` THEN
    ASM_SIMP_TAC[SUBSET; IN_DIFF; IN_UNIV; IN_ELIM_THM]) in
  let DS_POLYFUN_CANCEL_NOROOT = prove
   (`!n (u1:num->complex) m2 (u2:num->complex) m1 (v1:num->complex)
      m3 (v2:num->complex) (A:complex->bool).
       (!x. vsum(0..n) (\i. u1 i * x pow i) * vsum(0..m1) (\i. v1 i * x pow i) =
            vsum(0..m2) (\i. u2 i * x pow i) *
            vsum(0..m3) (\i. v2 i * x pow i)) /\
       (!x. vsum(0..n) (\i. u1 i * x pow i) = Cx(&0) ==> x IN A) /\
       (!x. vsum(0..m2) (\i. u2 i * x pow i) = Cx(&0) ==> x IN A) /\
       (!x. x IN A
            ==> ~(vsum(0..m1) (\i. v1 i * x pow i) = Cx(&0)) /\
                ~(vsum(0..m3) (\i. v2 i * x pow i) = Cx(&0))) /\
       ~(!x. vsum(0..m2) (\i. u2 i * x pow i) = Cx(&0)) /\
       (!x. ~(vsum(0..n) (\i. u1 i * x pow i) = Cx(&0)))
       ==> ?k. !x. vsum(0..n) (\i. u1 i * x pow i) =
                   k * vsum(0..m2) (\i. u2 i * x pow i)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "id") (CONJUNCTS_THEN2
      (LABEL_TAC "r1") (CONJUNCTS_THEN2 (LABEL_TAC "r2") (CONJUNCTS_THEN2
      (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "nz") (LABEL_TAC "n1"))))))
        THEN
    SUBGOAL_THEN
     `!x. ~(vsum(0..m2) (\i. (u2:num->complex) i * x pow i) = Cx(&0))`
    (LABEL_TAC "n2") THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "r2" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
      USE_THEN "v" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
      REMOVE_THEN "n1" (MP_TAC o SPEC `z:complex`) THEN
      REMOVE_THEN "id" (MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ENTIRE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:num->complex) d.
        (!x. ~(vsum(0..d) (\i. c i * x pow i) = Cx(&0)))
        ==> ~(c 0 = Cx(&0)) /\
            !x. vsum(0..d) (\i. c i * x pow i) = c 0`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:num->complex`; `d:num`] FTA) THEN
      ASM_REWRITE_TAC[COMPLEX_POLYFUN_EQ_CONST] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      USE_THEN "n1" (STRIP_ASSUME_TAC o MATCH_MP th) THEN
      USE_THEN "n2" (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    EXISTS_TAC `(u1:num->complex) 0 / u2 0` THEN
    ASM_SIMP_TAC[COMPLEX_DIV_RMUL]) in
  let DS_POLYFUN_CANCEL = prove
   (`!n (u1:num->complex) m2 (u2:num->complex) m1 (v1:num->complex)
      m3 (v2:num->complex) (A:complex->bool).
       (!x. vsum(0..n) (\i. u1 i * x pow i) * vsum(0..m1) (\i. v1 i * x pow i) =
            vsum(0..m2) (\i. u2 i * x pow i) *
            vsum(0..m3) (\i. v2 i * x pow i)) /\
       (!x. vsum(0..n) (\i. u1 i * x pow i) = Cx(&0) ==> x IN A) /\
       (!x. vsum(0..m2) (\i. u2 i * x pow i) = Cx(&0) ==> x IN A) /\
       (!x. x IN A
            ==> ~(vsum(0..m1) (\i. v1 i * x pow i) = Cx(&0)) /\
                ~(vsum(0..m3) (\i. v2 i * x pow i) = Cx(&0))) /\
       ~(!x. vsum(0..m2) (\i. u2 i * x pow i) = Cx(&0))
       ==> ?k. !x. vsum(0..n) (\i. u1 i * x pow i) =
                   k * vsum(0..m2) (\i. u2 i * x pow i)`,
    INDUCT_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "id") (CONJUNCTS_THEN2
      (LABEL_TAC "r1") (CONJUNCTS_THEN2 (LABEL_TAC "r2") (CONJUNCTS_THEN2
      (LABEL_TAC "v") (LABEL_TAC "nz"))))) THEN
    W(fun (_,w) -> ASM_CASES_TAC
      (mk_forall(`x:complex`, mk_neg(mk_eq(lhand(snd(dest_forall
        (snd(dest_exists w)))), `Cx(&0)`))))) THEN
    (MATCH_MP_TAC DS_POLYFUN_CANCEL_NOROOT THEN
     MAP_EVERY EXISTS_TAC [`m1:num`; `v1:num->complex`; `m3:num`;
                           `v2:num->complex`; `A:complex->bool`] THEN
     ASM_REWRITE_TAC[] THEN NO_TAC ORELSE ALL_TAC) THEN
    FIRST_ASSUM(X_CHOOSE_TAC `z:complex` o REWRITE_RULE[NOT_FORALL_THM] o
      check (is_neg o concl)) THENL
     [EXISTS_TAC `Cx(&0)` THEN
      POP_ASSUM MP_TAC THEN
      REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
      SIMP_TAC[COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:complex) IN A` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "v" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(ISPECL [`z:complex`; `u1:num->complex`; `SUC n`]
      COMPLEX_POLYFUN_LINEAR_FACTOR) THEN
    ASM_REWRITE_TAC[SUC_SUB1; COMPLEX_ADD_RID] THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:num->complex`) THEN
    SUBGOAL_THEN `vsum(0..m2) (\i. (u2:num->complex) i * z pow i) = Cx(&0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`vsum(0..SUC n) (\i. (u1:num->complex) i * z pow i)`;
        `vsum(0..m1) (\i. (v1:num->complex) i * z pow i)`;
        `vsum(0..m2) (\i. (u2:num->complex) i * z pow i)`;
        `vsum(0..m3) (\i. (v2:num->complex) i * z pow i)`]
       (COMPLEX_RING `!u1 v1 u2 v2:complex.
          u1 = Cx(&0) /\ ~(v2 = Cx(&0)) /\ u1 * v1 = u2 * v2
          ==> u2 = Cx(&0)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`z:complex`; `u2:num->complex`; `m2:num`]
      COMPLEX_POLYFUN_LINEAR_FACTOR) THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN
    DISCH_THEN(X_CHOOSE_TAC `b2:num->complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`b1:num->complex`; `m2 - 1`; `b2:num->complex`; `m1:num`;
      `v1:num->complex`; `m3:num`; `v2:num->complex`; `A:complex->bool`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`n:num`; `m1:num`; `b1:num->complex`; `v1:num->complex`]
          DS_POLYFUN_MUL) THEN
        DISCH_THEN(X_CHOOSE_TAC `c1:num->complex`) THEN
        MP_TAC(ISPECL [`m2 - 1`; `m3:num`; `b2:num->complex`;
                       `v2:num->complex`] DS_POLYFUN_MUL) THEN
        DISCH_THEN(X_CHOOSE_TAC `c2:num->complex`) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC DS_POLYFUN_EQ_COFINITE THEN EXISTS_TAC `{z:complex}` THEN
        REWRITE_TAC[FINITE_SING; IN_SING] THEN X_GEN_TAC `x:complex` THEN
        DISCH_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `x:complex`) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `x:complex`) THEN
        REMOVE_THEN "id" (MP_TAC o SPEC `x:complex`) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN MATCH_MP_TAC(COMPLEX_FIELD
         `!d a b c e:complex.
            ~(d = Cx(&0)) /\ (d * a) * b = (d * c) * e ==> a * b = c * e`) THEN
        EXISTS_TAC `x - z:complex` THEN ASM_REWRITE_TAC[COMPLEX_SUB_0];
        X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        USE_THEN "r1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
        X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        USE_THEN "r2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
        ASM_REWRITE_TAC[];
        REMOVE_THEN "nz" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:complex` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:complex` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]) in
  let DS_COMPLEX_POLY_EQ_EVAL = prove
   (`!p q. p IN ring_carrier(poly_ring complex_ring (:1)) /\
           q IN ring_carrier(poly_ring complex_ring (:1)) /\
           (!z. poly_eval complex_ring p z = poly_eval complex_ring q z)
           ==> p = q`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
      `ring_sub (poly_ring complex_ring (:1)) p (q:(1->num)->complex)`]
      INFINITE_INTEGRAL_DOMAIN_POLY_EVAL_ALL_ZERO) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; POLY_RING_CLAUSES] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_CLAUSES; EUCLIDEAN_SPACE_INFINITE];
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POLYNOMIAL]) THEN
      ASM_SIMP_TAC[POLY_EVAL_SUB; COMPLEX_RING_CLAUSES; COMPLEX_SUB_REFL;
                   IN_UNIV; RING_SUB_REFL]]) in
  let DS_POLYFUN_POW_MUL = prove
   (`!k N (c:num->complex).
       ?a. !x. x pow k * vsum(0..N) (\i. c i * x pow i) =
               vsum(0..k+N) (\i. a i * x pow i)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?c1:num->complex. !x. x pow k = vsum(0..k) (\i. c1 i * x pow
      i)`
    (X_CHOOSE_TAC `c1:num->complex`) THENL
     [EXISTS_TAC `\i:num. if i = (k:num) then Cx(&1) else Cx(&0)` THEN
      X_GEN_TAC `x:complex` THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum(0..k) (\i. if i = k then (x:complex) pow k else vec 0)`
        THEN
      CONJ_TAC THENL
       [REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0; LE_REFL];
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `N:num`; `c1:num->complex`; `c:num->complex`]
      DS_POLYFUN_MUL) THEN
    DISCH_THEN(X_CHOOSE_TAC `c2:num->complex`) THEN
    EXISTS_TAC `c2:num->complex` THEN ASM_REWRITE_TAC[]) in
  let DS_RF_NONZERO = prove
   (`!p (R:(1->num)->complex) N (x:complex).
       ~(p = 0) /\ R IN ring_carrier(poly_ring complex_ring (:1)) /\
       poly_deg complex_ring R <= N /\
       (!z. poly_eval complex_ring R z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       &1 < norm x pow 2 * &p
       ==> ~(vsum(0..N) (\i. (coeff (N - i) R * inv(Cx(&p)) pow (N - i)) *
                             x pow i) = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_0; REAL_POW_2; REAL_MUL_LZERO])
        THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:(1->num)->complex`; `N:num`; `Cx(&p)`; `x:complex`]
      DS_POLY_REFLECT_EVAL) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inv(Cx(&p) * x)`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                REAL_ABS_NUM] THEN
    SUBGOAL_THEN `~(norm(x:complex) = &0) /\ ~((&p:real) = &0)` STRIP_ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_ZERO; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD
     `~(n = &0) /\ ~(p = &0) ==> inv(p * n) pow 2 * p = inv(n pow 2 * p)`] THEN
    MP_TAC(SPEC `norm(x:complex) pow 2 * &p` REAL_INV_LT_1) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  let DS_POLY_EVAL_AT_ZERO = prove
   (`!R:(1->num)->complex.
       R IN ring_carrier(poly_ring complex_ring (:1))
       ==> poly_eval complex_ring R (Cx(&0)) = coeff 0 R`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING] THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; complex_pow; COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC(COMPLEX_RING `y = Cx(&0) ==> x + y = x`) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_POW_ZERO; COMPLEX_MUL_RZERO;
                 ARITH_RULE `0 + 1 <= i ==> ~(i = 0)`;
                 ARITH_RULE `1 <= i ==> ~(i = 0)`]) in
  let DS_FE_CANCEL_Q = prove
   (`!p k M N (P:(1->num)->complex) Q P' Q' c.
       ~(p = 0) /\ ~(c = Cx(&0)) /\
       P IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q IN ring_carrier(poly_ring complex_ring (:1)) /\
       P' IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q' IN ring_carrier(poly_ring complex_ring (:1)) /\
       coeff 0 P = Cx(&1) /\ coeff 0 Q = Cx(&1) /\
       poly_deg complex_ring P' <= N /\ poly_deg complex_ring Q' <= N /\
       (!z. poly_eval complex_ring P z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!z. poly_eval complex_ring Q z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!z. poly_eval complex_ring P' z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!z. poly_eval complex_ring Q' z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!x. x pow k *
            vsum(0..N) (\i. (coeff (N - i) P' * inv(Cx(&p)) pow (N - i)) *
                            x pow i) *
            poly_eval complex_ring Q x =
            c * (x pow M *
                 vsum(0..N) (\i. (coeff (N - i) Q' * inv(Cx(&p)) pow (N - i)) *
                                 x pow i) *
                 poly_eval complex_ring P x))
       ==> !x. poly_eval complex_ring Q x = poly_eval complex_ring P x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `N:num`;
      `\i. coeff (N - i) (P':(1->num)->complex) * inv(Cx(&p)) pow (N - i)`]
      DS_POLYFUN_POW_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v1:num->complex` (LABEL_TAC
      "v1")) THEN
    MP_TAC(ISPECL [`M:num`; `N:num`;
      `\i. coeff (N - i) (Q':(1->num)->complex) * inv(Cx(&p)) pow (N - i)`]
      DS_POLYFUN_POW_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v2:num->complex` (LABEL_TAC
      "v2")) THEN
    MP_TAC(ISPECL
     [`poly_deg complex_ring (Q:(1->num)->complex)`;
      `\i. coeff i (Q:(1->num)->complex)`;
      `poly_deg complex_ring (P:(1->num)->complex)`;
      `\i. coeff i (P:(1->num)->complex)`;
      `k + N:num`; `v1:num->complex`; `M + N:num`;
      `\i. (c:complex) * (v2:num->complex) i`;
      `{z:complex | &1 < norm z pow 2 * &p}`] DS_POLYFUN_CANCEL) THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    ASM_SIMP_TAC[GSYM POLY_EVAL_COMPLEX_RING; IN_ELIM_THM] THEN
    REMOVE_THEN "v1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "v2" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:complex` THEN
        FIRST_ASSUM(MP_TAC o SPEC `x:complex` o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `c:complex`)) (concl th)))
            THEN
        CONV_TAC COMPLEX_RING;
        X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `~(x = Cx(&0))` ASSUME_TAC THENL
         [DISCH_THEN SUBST_ALL_TAC THEN
          RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_0; REAL_POW_2;
                                      REAL_MUL_LZERO]) THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; DE_MORGAN_THM] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC DS_RF_NONZERO THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[NOT_FORALL_THM] THEN EXISTS_TAC `Cx(&0)` THEN
        ASM_SIMP_TAC[DS_POLY_EVAL_AT_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `kk:complex`) THEN
    SUBGOAL_THEN `kk = Cx(&1)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&0)`) THEN
      ASM_SIMP_TAC[DS_POLY_EVAL_AT_ZERO] THEN CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[COMPLEX_MUL_LID]]) in
  let DS_FE_CANCEL_P = prove
   (`!p k M N (P:(1->num)->complex) Q P' Q' c.
       P IN ring_carrier(poly_ring complex_ring (:1)) /\
       coeff 0 P = Cx(&1) /\
       (!x. poly_eval complex_ring Q x = poly_eval complex_ring P x) /\
       (!x. x pow k *
            vsum(0..N) (\i. (coeff (N - i) P' * inv(Cx(&p)) pow (N - i)) *
                            x pow i) *
            poly_eval complex_ring Q x =
            c * (x pow M *
                 vsum(0..N) (\i. (coeff (N - i) Q' * inv(Cx(&p)) pow (N - i)) *
                                 x pow i) *
                 poly_eval complex_ring P x))
       ==> !x. x pow k *
               vsum(0..N) (\i. (coeff (N - i) P' * inv(Cx(&p)) pow (N - i)) *
                               x pow i) =
               c * (x pow M *
                    vsum(0..N) (\i. (coeff (N - i) Q' * inv(Cx(&p)) pow (N - i))
                      *
                                    x pow i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `N:num`;
      `\i. coeff (N - i) (P':(1->num)->complex) * inv(Cx(&p)) pow (N - i)`]
      DS_POLYFUN_POW_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v1:num->complex` (LABEL_TAC
      "v1")) THEN
    MP_TAC(ISPECL [`M:num`; `N:num`;
      `\i. coeff (N - i) (Q':(1->num)->complex) * inv(Cx(&p)) pow (N - i)`]
      DS_POLYFUN_POW_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v2:num->complex` (LABEL_TAC
      "v2")) THEN
    MP_TAC(ISPECL
     [`k + N:num`; `v1:num->complex`; `M + N:num`;
      `\i. (c:complex) * (v2:num->complex) i`;
      `{x:complex | poly_eval complex_ring P x = Cx(&0)}`]
      DS_POLYFUN_EQ_COFINITE) THEN
    DISCH_THEN(MP_TAC o SIMP_RULE[GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
                                  FINITE_NUMSEG]) THEN
    REMOVE_THEN "v1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "v2" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; COMPLEX_POLYFUN_FINITE_ROOTS] THEN
      EXISTS_TAC `0` THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL; CX_INJ; REAL_OF_NUM_EQ;
                      ARITH_EQ];
      X_GEN_TAC `x:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `c:complex`)) (concl th)))
          THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(poly_eval complex_ring P x = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD]) in
  let DS_FE_REFLECT_SUBST = prove
   (`!p k M N (P':(1->num)->complex) Q' c.
       ~(p = 0) /\
       P' IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q' IN ring_carrier(poly_ring complex_ring (:1)) /\
       poly_deg complex_ring P' <= N /\ poly_deg complex_ring Q' <= N /\
       (!x. x pow k *
            vsum(0..N) (\i. (coeff (N - i) P' * inv(Cx(&p)) pow (N - i)) *
                            x pow i) =
            c * (x pow M *
                 vsum(0..N) (\i. (coeff (N - i) Q' * inv(Cx(&p)) pow (N - i)) *
                                 x pow i)))
       ==> !y. ~(y = Cx(&0))
               ==> (Cx(&p) * y) pow M * poly_eval complex_ring P' y =
                   c * ((Cx(&p) * y) pow k * poly_eval complex_ring Q' y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inv(Cx(&p) * y)` o check (is_forall o concl))
      THEN
    MP_TAC(ISPECL [`P':(1->num)->complex`; `N:num`; `Cx(&p)`;
                   `inv(Cx(&p) * y)`] DS_POLY_REFLECT_EVAL) THEN
    MP_TAC(ISPECL [`Q':(1->num)->complex`; `N:num`; `Cx(&p)`;
                   `inv(Cx(&p) * y)`] DS_POLY_REFLECT_EVAL) THEN
    ASM_REWRITE_TAC[COMPLEX_INV_EQ_0; COMPLEX_ENTIRE] THEN
    ASM_SIMP_TAC[COMPLEX_FIELD
     `~(q = Cx(&0)) /\ ~(y = Cx(&0)) ==> inv(q * inv(q * y)) = y`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_POW_INV] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(a = Cx(&0)) /\ ~(b = Cx(&0)) /\ ~(d = Cx(&0))
      ==> inv a * inv d * u = c * inv b * inv d * v ==> b * u = c * a * v`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE]) in
  let DS_POLYFUN_AT_ZERO = prove
   (`!n (u:num->complex). vsum(0..n) (\i. u i * Cx(&0) pow i) = u 0`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; complex_pow; COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC(COMPLEX_RING `y = Cx(&0) ==> x + y = x`) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_POW_ZERO; COMPLEX_MUL_RZERO;
                 ARITH_RULE `0 + 1 <= i ==> ~(i = 0)`;
                 ARITH_RULE `1 <= i ==> ~(i = 0)`]) in
  let DS_POLYFUN_ORDER_EQ = prove
   (`!m n a (u:num->complex) b (v:num->complex).
       ~(u 0 = Cx(&0)) /\ ~(v 0 = Cx(&0)) /\
       (!y. ~(y = Cx(&0))
            ==> y pow m * vsum(0..a) (\i. u i * y pow i) =
                y pow n * vsum(0..b) (\i. v i * y pow i))
       ==> m = n`,
    SUBGOAL_THEN
     `!m n a (u:num->complex) b (v:num->complex).
         m < n /\ ~(u 0 = Cx(&0)) /\
         (!y. ~(y = Cx(&0))
              ==> y pow m * vsum(0..a) (\i. u i * y pow i) =
                  y pow n * vsum(0..b) (\i. v i * y pow i))
         ==> F`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`n - m:num`; `b:num`; `v:num->complex`]
        DS_POLYFUN_POW_MUL) THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num->complex` (LABEL_TAC "w")) THEN
      MP_TAC(ISPECL [`a:num`; `u:num->complex`; `n - m + b:num`;
                     `w:num->complex`; `{Cx(&0)}`] DS_POLYFUN_EQ_COFINITE) THEN
      REWRITE_TAC[FINITE_SING; IN_SING; NOT_IMP] THEN
      REMOVE_THEN "w" (fun th -> REWRITE_TAC[GSYM th]) THEN
      CONJ_TAC THENL
       [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:complex`) THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(y:complex) pow n = y pow m * y pow (n - m)` SUBST1_TAC
        THENL
         [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC(COMPLEX_FIELD
         `~(t = Cx(&0)) ==> t * f = (t * s) * g ==> f = s * g`) THEN
        ASM_REWRITE_TAC[COMPLEX_POW_EQ_0];
        REWRITE_TAC[NOT_FORALL_THM] THEN EXISTS_TAC `Cx(&0)` THEN
        REWRITE_TAC[DS_POLYFUN_AT_ZERO; COMPLEX_POW_ZERO] THEN
        ASM_SIMP_TAC[ARITH_RULE `m < n ==> ~(n - m = 0)`; COMPLEX_MUL_LZERO]];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `m = (n:num) <=> ~(m < n) /\ ~(n < m)`] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `n:num`; `a:num`; `u:num->complex`;
                                    `b:num`; `v:num->complex`]);
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `m:num`; `b:num`; `v:num->complex`;
                                    `a:num`; `u:num->complex`])] THEN
    ASM_SMT_TAC[]) in
  let DS_FE_EXPONENT = prove
   (`!p k M (P':(1->num)->complex) Q' c.
       ~(p = 0) /\ ~(c = Cx(&0)) /\
       P' IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q' IN ring_carrier(poly_ring complex_ring (:1)) /\
       coeff 0 P' = Cx(&1) /\ coeff 0 Q' = Cx(&1) /\
       (!y. ~(y = Cx(&0))
            ==> (Cx(&p) * y) pow M * poly_eval complex_ring P' y =
                c * ((Cx(&p) * y) pow k * poly_eval complex_ring Q' y))
       ==> k = M /\ c = Cx(&1) /\
           !y. poly_eval complex_ring P' y = poly_eval complex_ring Q' y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `k:num = M` SUBST_ALL_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DS_POLYFUN_ORDER_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`poly_deg complex_ring (P':(1->num)->complex)`;
        `\i. Cx(&p) pow M * coeff i (P':(1->num)->complex)`;
        `poly_deg complex_ring (Q':(1->num)->complex)`;
        `\i. c * Cx(&p) pow k * coeff i (Q':(1->num)->complex)`] THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_MUL_RID] THEN
      X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:complex` o check (is_forall o concl)) THEN
      ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_POW_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`poly_deg complex_ring (P':(1->num)->complex)`;
      `\i. coeff i (P':(1->num)->complex)`;
      `poly_deg complex_ring (Q':(1->num)->complex)`;
      `\i. (c:complex) * coeff i (Q':(1->num)->complex)`; `{Cx(&0)}`]
      DS_POLYFUN_EQ_COFINITE) THEN
    REWRITE_TAC[FINITE_SING; IN_SING] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:complex` o check (is_forall o concl)) THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      ASM_SIMP_TAC[GSYM POLY_EVAL_COMPLEX_RING] THEN
      MATCH_MP_TAC(COMPLEX_FIELD
       `~(t = Cx(&0)) ==> t * u = c * (t * v) ==> u = c * v`) THEN
      ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> LABEL_TAC "cof" th THEN MP_TAC(SPEC `Cx(&0)` th)) THEN
    REWRITE_TAC[DS_POLYFUN_AT_ZERO] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST_ALL_TAC o MATCH_MP
     (COMPLEX_RING `Cx(&1) = c * Cx(&1) ==> c = Cx(&1)`)) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `y:complex` THEN
    REMOVE_THEN "cof" (MP_TAC o SPEC `y:complex`) THEN
    ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; COMPLEX_MUL_LID]) in
  let DS_FE_ONE_PRIME = prove
   (`!p (e:int) M N (P:(1->num)->complex) Q P' Q' c.
       prime p /\ abs(e) <= &M /\ ~(c = Cx(&0)) /\
       P IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q IN ring_carrier(poly_ring complex_ring (:1)) /\
       P' IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q' IN ring_carrier(poly_ring complex_ring (:1)) /\
       coeff 0 P = Cx(&1) /\ coeff 0 Q = Cx(&1) /\
       coeff 0 P' = Cx(&1) /\ coeff 0 Q' = Cx(&1) /\
       poly_deg complex_ring P' <= N /\ poly_deg complex_ring Q' <= N /\
       (!z. poly_eval complex_ring P z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!z. poly_eval complex_ring Q z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!z. poly_eval complex_ring P' z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!z. poly_eval complex_ring Q' z = Cx(&0) ==> &1 < norm z pow 2 * &p) /\
       (!x. x pow num_of_int(e + &M) *
            vsum(0..N) (\i. (coeff (N - i) P' * inv(Cx(&p)) pow (N - i)) *
                            x pow i) *
            poly_eval complex_ring Q x =
            c * (x pow M *
                 vsum(0..N) (\i. (coeff (N - i) Q' * inv(Cx(&p)) pow (N - i)) *
                                 x pow i) *
                 poly_eval complex_ring P x))
       ==> e = &0 /\ P = Q /\ P' = Q'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `num_of_int(e + &M)`; `M:num`; `N:num`;
      `P:(1->num)->complex`; `Q:(1->num)->complex`; `P':(1->num)->complex`;
      `Q':(1->num)->complex`; `c:complex`] DS_FE_CANCEL_Q) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `num_of_int(e + &M)`; `M:num`; `N:num`;
      `P:(1->num)->complex`; `Q:(1->num)->complex`; `P':(1->num)->complex`;
      `Q':(1->num)->complex`; `c:complex`] DS_FE_CANCEL_P) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `num_of_int(e + &M)`; `M:num`; `N:num`;
      `P':(1->num)->complex`; `Q':(1->num)->complex`; `c:complex`]
      DS_FE_REFLECT_SUBST) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `num_of_int(e + &M)`; `M:num`;
      `P':(1->num)->complex`; `Q':(1->num)->complex`; `c:complex`]
      DS_FE_EXPONENT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `e + &M:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
      ASM_INT_ARITH_TAC;
      MATCH_MP_TAC DS_COMPLEX_POLY_EQ_EVAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DS_COMPLEX_POLY_EQ_EVAL THEN ASM_REWRITE_TAC[]]) in
  let DS_QUAD_EVAL = prove
   (`!(Q:(1->num)->complex) x.
       Q IN ring_carrier(poly_ring complex_ring (:1)) /\
       poly_deg complex_ring Q <= 2
       ==> poly_eval complex_ring Q x =
           coeff 0 Q + coeff 1 Q * x + coeff 2 Q * x pow 2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `Q:(1->num)->complex`; `x:complex`; `2`]
      POLY_EVAL_COEFF) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG; COMPLEX_RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ARITH; VSUM_SING_NUMSEG;
             VSUM_TRIV_NUMSEG; COMPLEX_VEC_0] THEN
    CONV_TAC COMPLEX_RING) in
  let DS_QUAD_ROOTS = prove
   (`!(Q:(1->num)->complex) z.
       Q IN ring_carrier(poly_ring complex_ring (:1)) /\
       poly_deg complex_ring Q <= 2 /\ coeff 0 Q = Cx(&1) /\
       ~(coeff 2 Q = Cx(&0)) /\ poly_eval complex_ring Q z = Cx(&0)
       ==> !x. poly_eval complex_ring Q x = Cx(&0) <=>
               x = z \/ x = inv(coeff 2 Q * z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `poly_eval complex_ring Q z = Cx(&0)` THEN
    ASM_SIMP_TAC[DS_QUAD_EVAL] THEN
    UNDISCH_TAC `~(coeff 2 Q = Cx(&0))` THEN
    SPEC_TAC(`coeff 2 (Q:(1->num)->complex)`,`a:complex`) THEN
    SPEC_TAC(`coeff 1 (Q:(1->num)->complex)`,`b:complex`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. Cx(&1) + b * x + a * x pow 2 = a * (x - z) * (x - inv(a * z))`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `x:complex` THEN
      UNDISCH_TAC `Cx(&1) + b * z + a * z pow 2 = Cx(&0)` THEN
      UNDISCH_TAC `~(a = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0]]) in
  let DS_FE_ROOT_TRANSFER = prove
   (`!p k M N (P:(1->num)->complex) Q P' Q' c.
       ~(p = 0) /\ ~(c = Cx(&0)) /\
       Q IN ring_carrier(poly_ring complex_ring (:1)) /\
       P' IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q' IN ring_carrier(poly_ring complex_ring (:1)) /\
       coeff 0 Q = Cx(&1) /\ coeff 0 Q' = Cx(&1) /\
       poly_deg complex_ring P' <= N /\ poly_deg complex_ring Q' <= N /\
       (!x. x pow k *
            vsum(0..N) (\i. (coeff (N - i) P' * inv(Cx(&p)) pow (N - i)) *
                            x pow i) *
            poly_eval complex_ring Q x =
            c * (x pow M *
                 vsum(0..N) (\i. (coeff (N - i) Q' * inv(Cx(&p)) pow (N - i)) *
                                 x pow i) *
                 poly_eval complex_ring P x))
       ==> (!z. poly_eval complex_ring Q z = Cx(&0)
                ==> poly_eval complex_ring P z = Cx(&0) \/
                    poly_eval complex_ring Q' (inv(Cx(&p) * z)) = Cx(&0)) /\
           (!z. poly_eval complex_ring Q' z = Cx(&0)
                ==> poly_eval complex_ring P' z = Cx(&0) \/
                    poly_eval complex_ring Q (inv(Cx(&p) * z)) = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `poly_eval complex_ring Q (Cx(&0)) = Cx(&0)` THEN
        ASM_SIMP_TAC[DS_POLY_EVAL_AT_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SYM o SPEC `z:complex` o check (is_forall o concl))
        THEN
      MP_TAC(ISPECL [`Q':(1->num)->complex`; `N:num`; `Cx(&p)`; `z:complex`]
        DS_POLY_REFLECT_EVAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0] THEN
      MESON_TAC[];
      SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `poly_eval complex_ring Q' (Cx(&0)) = Cx(&0)` THEN
        ASM_SIMP_TAC[DS_POLY_EVAL_AT_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `inv(Cx(&p) * z)` o check (is_forall o concl))
        THEN
      MP_TAC(ISPECL [`Q':(1->num)->complex`; `N:num`; `Cx(&p)`;
                     `inv(Cx(&p) * z)`] DS_POLY_REFLECT_EVAL) THEN
      MP_TAC(ISPECL [`P':(1->num)->complex`; `N:num`; `Cx(&p)`;
                     `inv(Cx(&p) * z)`] DS_POLY_REFLECT_EVAL) THEN
      ASM_REWRITE_TAC[COMPLEX_INV_EQ_0; COMPLEX_ENTIRE] THEN
      ASM_SIMP_TAC[COMPLEX_FIELD
       `~(q = Cx(&0)) /\ ~(y = Cx(&0)) ==> inv(q * inv(q * y)) = y`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ENTIRE;
                      COMPLEX_POW_EQ_0; COMPLEX_INV_EQ_0] THEN
      MESON_TAC[]]) in
  let DS_REAL_RECIP_CASES = prove
   (`!q r. &2 <= q /\ &0 < r
           ==> (inv(q * inv r) = inv(q * r) ==> r = &1) /\
               ~(inv(q * inv r) = inv(inv(q * r)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((q:real) = &0) /\ ~((r:real) = &0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD
     `~(q = &0) /\ ~(r = &0)
      ==> (inv(q * inv r) = inv(q * r) <=> (r - &1) * (r + &1) = &0)`;
     REAL_FIELD
     `~(q = &0) /\ ~(r = &0)
      ==> (inv(q * inv r) = inv(inv(q * r)) <=> (q - &1) * (q + &1) = &0)`] THEN
    REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC) in
  let DS_QUAD_PAIR_NORMS = prove
   (`!p (P:(1->num)->complex) Q P' Q'.
       2 <= p /\
       Q IN ring_carrier(poly_ring complex_ring (:1)) /\
       Q' IN ring_carrier(poly_ring complex_ring (:1)) /\
       coeff 0 Q = Cx(&1) /\ coeff 0 Q' = Cx(&1) /\
       poly_deg complex_ring Q <= 2 /\ norm(coeff 2 Q) = &1 /\
       poly_deg complex_ring Q' <= 2 /\ norm(coeff 2 Q') = &1 /\
       (!z. poly_eval complex_ring P z = Cx(&0) ==> norm z = &1) /\
       (!z. poly_eval complex_ring P' z = Cx(&0) ==> norm z = &1) /\
       (!z. poly_eval complex_ring Q z = Cx(&0)
            ==> poly_eval complex_ring P z = Cx(&0) \/
                poly_eval complex_ring Q' (inv(Cx(&p) * z)) = Cx(&0)) /\
       (!z. poly_eval complex_ring Q' z = Cx(&0)
            ==> poly_eval complex_ring P' z = Cx(&0) \/
                poly_eval complex_ring Q (inv(Cx(&p) * z)) = Cx(&0))
       ==> (!z. poly_eval complex_ring Q z = Cx(&0) ==> norm z = &1) /\
           (!z. poly_eval complex_ring Q' z = Cx(&0) ==> norm z = &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&2:real) <= &p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `~(coeff 2 (Q:(1->num)->complex) = Cx(&0)) /\
                  ~(coeff 2 (Q':(1->num)->complex) = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      ASM_SMT_TAC[COMPLEX_NORM_0; REAL_ARITH `~((&0:real) = &1)`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!z. poly_eval complex_ring Q z = Cx(&0) ==> ~(z = Cx(&0))) /\
      (!z. poly_eval complex_ring Q' z = Cx(&0) ==> ~(z = Cx(&0)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN ASM_CASES_TAC `z = Cx(&0)` THEN
      ASM_SIMP_TAC[DS_POLY_EVAL_AT_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!z. norm(inv(Cx(&p) * z)) = inv(&p * norm z)) /\
      (!z. norm(inv(coeff 2 (Q:(1->num)->complex) * z)) = inv(norm z)) /\
      (!z. norm(inv(coeff 2 (Q':(1->num)->complex) * z)) = inv(norm z))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                      REAL_ABS_NUM; REAL_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. poly_eval complex_ring Q z = Cx(&0) ==> norm z = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Q:(1->num)->complex`; `z:complex`] DS_QUAD_ROOTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `poly_eval complex_ring Q (inv(coeff 2 Q * z)) = Cx(&0)` ASSUME_TAC
      THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(norm(inv(coeff 2 (Q:(1->num)->complex) * z)) = &1)`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_INV_EQ_1]; ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_eval complex_ring Q' (inv(Cx(&p) * z)) = Cx(&0) /\
        poly_eval complex_ring Q' (inv(Cx(&p) * inv(coeff 2 Q * z))) = Cx(&0)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Q':(1->num)->complex`; `inv(Cx(&p) * z)`]
        DS_QUAD_ROOTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `inv(Cx(&p) * inv(coeff 2 Q * z))`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN (MP_TAC o AP_TERM `norm:complex->real`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`&p:real`; `norm(z:complex)`] DS_REAL_RECIP_CASES) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!z. poly_eval complex_ring Q' z = Cx(&0) /\ ~(norm z = &1)
          ==> norm z = inv(&p)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `norm(inv(Cx(&p) * z)) = &1` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((&p:real) = &0) /\ ~(norm(z:complex) = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_NORM_ZERO] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]];
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(z:complex) = inv(&p)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Q':(1->num)->complex`; `z:complex`] DS_QUAD_ROOTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(coeff 2 (Q':(1->num)->real^2) * z)`) THEN
      REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inv(coeff 2 (Q':(1->num)->real^2) * z)` o check
      (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `inv(&p)`)) (concl th))) THEN
    ASM_REWRITE_TAC[REAL_INV_INV] THEN
    MP_TAC(SPEC `&p:real` REAL_INV_LT_1) THEN ASM_REAL_ARITH_TAC) in
  prove
   (`!(S:num->bool) (e:num->int) (w:complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex)
      (P':num->(1->num)->complex) (Q':num->(1->num)->complex) (sigma0:real).
        FINITE S /\ (!p. p IN S ==> prime p) /\ ~(w = Cx(&0)) /\
        (!p. p IN S
             ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 P' p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 Q' p IN ring_carrier(poly_ring complex_ring (:1))) /\
        (!p. p IN S
             ==> coeff 0 (P p) = Cx(&1) /\ coeff 0 (Q p) = Cx(&1) /\
                 coeff 0 (P' p) = Cx(&1) /\ coeff 0 (Q' p) = Cx(&1)) /\
        (!p z. p IN S /\ poly_eval complex_ring (P p) z = Cx(&0)
               ==> &1 < norm z pow 2 * &p) /\
        (!p z. p IN S /\ poly_eval complex_ring (P' p) z = Cx(&0)
               ==> &1 < norm z pow 2 * &p) /\
        (!p. p IN S
             ==> (!z. poly_eval complex_ring (Q p) z = Cx(&0)
                      ==> &1 < norm z pow 2 * &p) /\
                 (!z. poly_eval complex_ring (Q' p) z = Cx(&0)
                      ==> &1 < norm z pow 2 * &p) \/
                 (!z. poly_eval complex_ring (P p) z = Cx(&0)
                      ==> norm z = &1) /\
                 (!z. poly_eval complex_ring (P' p) z = Cx(&0)
                      ==> norm z = &1) /\
                 poly_deg complex_ring (Q p) <= 2 /\
                 norm(coeff 2 (Q p)) = &1 /\
                 poly_deg complex_ring (Q' p) <= 2 /\
                 norm(coeff 2 (Q' p)) = &1) /\
        (!s. sigma0 <= s
             ==> cproduct S
                   (\p. Cx(&p) cpow (Cx(real_of_int(e p)) * --Cx s)) *
                 cproduct S
                   (\p. poly_eval complex_ring (P' p)
                          (Cx(&p) cpow (Cx s - Cx(&1))) *
                        poly_eval complex_ring (Q p) (Cx(&p) cpow --Cx s)) =
                 w * cproduct S
                       (\p. poly_eval complex_ring (P p) (Cx(&p) cpow --Cx s) *
                            poly_eval complex_ring (Q' p)
                              (Cx(&p) cpow (Cx s - Cx(&1)))))
        ==> !p. p IN S ==> e p = &0 /\ P p = Q p /\ P' p = Q' p`,  REPEAT
          GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`S:num->bool`; `e:num->int`; `w:complex`;
      `P:num->(1->num)->complex`; `Q:num->(1->num)->complex`;
      `P':num->(1->num)->complex`; `Q':num->(1->num)->complex`;
      `sigma0:real`] DS_FE_SEPARATED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `N:num`
      (CONJUNCTS_THEN2 (LABEL_TAC "bd") (LABEL_TAC "sep")))) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REMOVE_THEN "sep" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "bd" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `prime p /\ 2 <= p` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:num->(1->num)->complex) p IN ring_carrier(poly_ring complex_ring (:1))
       /\
      (Q:num->(1->num)->complex) p IN ring_carrier(poly_ring complex_ring (:1))
        /\
      (P':num->(1->num)->complex) p IN ring_carrier(poly_ring complex_ring (:1))
        /\
      (Q':num->(1->num)->complex) p IN ring_carrier(poly_ring complex_ring
        (:1))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `coeff 0 ((P:num->(1->num)->complex) p) = Cx(&1) /\
      coeff 0 ((Q:num->(1->num)->complex) p) = Cx(&1) /\
      coeff 0 ((P':num->(1->num)->complex) p) = Cx(&1) /\
      coeff 0 ((Q':num->(1->num)->complex) p) = Cx(&1)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!z. poly_eval complex_ring ((Q:num->(1->num)->complex) p) z = Cx(&0)
           ==> &1 < norm z pow 2 * &p) /\
      (!z. poly_eval complex_ring ((Q':num->(1->num)->complex) p) z = Cx(&0)
           ==> &1 < norm z pow 2 * &p)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
        try is_disj(rand(snd(strip_forall(concl th)))) with Failure _ -> false))
          THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`p:num`; `num_of_int((e:num->int) p + &M)`; `M:num`;
        `N:num`; `(P:num->(1->num)->complex) p`; `(Q:num->(1->num)->complex) p`;
        `(P':num->(1->num)->complex) p`; `(Q':num->(1->num)->complex) p`;
        `c:complex`] DS_FE_ROOT_TRANSFER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_0]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`p:num`; `(P:num->(1->num)->complex) p`;
        `(Q:num->(1->num)->complex) p`; `(P':num->(1->num)->complex) p`;
        `(Q':num->(1->num)->complex) p`] DS_QUAD_PAIR_NORMS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&1 < &1 pow 2 * (&p:real)` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID; REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC;
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC DS_FE_ONE_PRIME THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `M:num`; `N:num`; `c:complex`] THEN
    ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Two Euler products with functional equations at levels Ma1/Ma2 and        *)
(* Mb: then Ma1 = Mb * Ma2 and the local factors agree on S.                 *)
(* ------------------------------------------------------------------------- *)

let DS_EQ_OF_EULER_PRODUCT_FE_RAT_LEVEL =
  let DS_ENTIRE_EQ_ON_REAL_RAY = prove
   (`!(f:complex->complex) g (r0:real).
       f holomorphic_on (:complex) /\ g holomorphic_on (:complex) /\
       (!s. r0 < s ==> f(Cx s) = g(Cx s))
       ==> !z. f z = g z`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\z:complex. (f:complex->complex) z - (g:complex->complex)
      z`; `(:complex)`;
                   `IMAGE Cx {s | (r0:real) < s}`; `Cx((r0:real) + &1)`]
      ANALYTIC_CONTINUATION) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV;
                 IN_UNIV; FORALL_IN_IMAGE; IN_ELIM_THM; COMPLEX_SUB_0] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LIMPT_APPROACHABLE; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      EXISTS_TAC `(r0:real) + &1 + (e:real) / &2` THEN
      REWRITE_TAC[dist; GSYM CX_SUB; COMPLEX_NORM_CX; CX_INJ] THEN
      ASM_REAL_ARITH_TAC;
      SIMP_TAC[]]) in
  let DS_NUM_EQ_OF_INDEX_ON = prove
   (`!(S:num->bool) m n.
       ~(m = 0) /\ ~(n = 0) /\
       (!p. prime p /\ p divides m * n ==> p IN S) /\
       (!p. p IN S ==> index p m = index p n)
       ==> m = n`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN
    REWRITE_TAC[DIVIDES_INDEX] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!p. prime p ==> index p m = index p n`
     (fun th -> SIMP_TAC[th; LE_REFL]) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:num) IN S` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(p divides (m:num)) /\ ~(p divides n)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `0` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    ASM_REWRITE_TAC[INDEX_EQ_0]) in
  let DS_POLY_SERIES_INV = prove
   (`!(P:(1->num)->complex) (c:num->complex) (x:complex).
       P IN ring_carrier(poly_ring complex_ring (:1)) /\
       ring_mul (powser_ring complex_ring (:1)) P (\m:1->num. c(m one)) =
       ring_1(powser_ring complex_ring (:1)) /\
       summable (from 0) (\r. c r * x pow r)
       ==> poly_eval complex_ring P x * infsum (from 0) (\r. c r * x pow r) =
           Cx(&1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!d. vsum(0..d) (\i. coeff i (P:(1->num)->complex) * c(d - i)) =
          if d = 0 then Cx(&1) else Cx(&0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      FIRST_ASSUM(MP_TAC o AP_TERM `coeff d:((1->num)->complex)->complex`) THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_MUL; COEFF_POLY_1;
                  COMPLEX_RING_CLAUSES] THEN
      SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[coeff];
      ALL_TAC] THEN
    ABBREV_TAC `S = infsum (from 0) (\r. (c:num->complex) r * x pow r)` THEN
    SUBGOAL_THEN `((\r. (c:num->complex) r * x pow r) sums S) (from 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[SUMS_INFSUM]; ALL_TAC] THEN
    ABBREV_TAC `N = poly_deg complex_ring (P:(1->num)->complex)` THEN
    SUBGOAL_THEN
     `!i. ((\n. if n IN from i
                then coeff i (P:(1->num)->complex) * c(n - i) * x pow n
                else vec 0) sums ((coeff i P * x pow i) * S)) (:num)`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[SERIES_RESTRICT] THEN
      MP_TAC(ISPECL [`i:num`;
         `\n. coeff i (P:(1->num)->complex) * c(n - i) * x pow n`;
         `(coeff i (P:(1->num)->complex) * x pow i) * S`; `0`]
         SUMS_REINDEX) THEN
      REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC
       `\r. (coeff i (P:(1->num)->complex) * x pow i) * (c r * x pow r)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_ADD] THEN REPEAT STRIP_TAC THEN
        CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\n. vsum (0..N) (\i. if n IN from i
           then coeff i (P:(1->num)->complex) * c(n - i) * x pow n
           else vec 0)) =
      (\n. if n = 0 then Cx(&1) else Cx(&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[IN_FROM; GSYM VSUM_RESTRICT_SET] THEN
      TRANS_TAC EQ_TRANS
       `vsum(0..n) (\i. coeff i (P:(1->num)->complex) * c(n - i) * x pow n)`
         THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
        CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `coeff i (P:(1->num)->complex) = Cx(&0)`
         (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
        MP_TAC(ISPECL [`complex_ring`; `P:(1->num)->complex`; `i:num`]
          COEFF_ABOVE_DEG) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `(P:(1->num)->complex) IN
                       ring_carrier(poly_ring complex_ring (:1))` THEN
          SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
          ASM_ARITH_TAC];
        REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
        SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i n. if n IN from i
             then coeff i (P:(1->num)->complex) * c(n - i) * x pow n
             else vec 0`;
      `\i. (coeff i (P:(1->num)->complex) * x pow i) * S`;
      `0..N`; `(:num)`] SUMS_VSUM_FAMILY) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    SUBGOAL_THEN
     `poly_eval complex_ring P x =
      vsum(0..N) (\i. coeff i (P:(1->num)->complex) * x pow i)`
    SUBST1_TAC THENL
     [EXPAND_TAC "N" THEN ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING]; ALL_TAC] THEN
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    EXISTS_TAC `\n:num. if n = 0 then Cx(&1) else Cx(&0)` THEN
    EXISTS_TAC `(:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{0}` THEN
    SIMP_TAC[FINITE_SING; SUBSET_UNIV; IN_SING; VSUM_SING; COMPLEX_VEC_0]) in
  let DS_LSERIES_EULER_LIMIT = prove
   (`!(u:num->complex) (s:real).
       (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\ u 1 = Cx(&1) /\
       real_summable (from 1) (\n. norm(u n / Cx(&n) cpow Cx s))
       ==> (!p. prime p
                ==> summable (from 0)
                      (\r. u(p EXP r) * (Cx(&p) cpow --Cx s) pow r)) /\
           ((\x. cproduct {p | prime p /\ p <= x}
                   (\p. infsum (from 0)
                          (\r. u(p EXP r) * (Cx(&p) cpow --Cx s) pow r)))
            --> infsum (from 1) (\n. u n / Cx(&n) cpow Cx s)) sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!p r. Cx(&(p EXP r)) cpow Cx s = (Cx(&p) cpow Cx s) pow r`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[EXP; complex_pow; CPOW_NUM_MUL] THEN
      SIMP_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; CLOG_1;
               COMPLEX_MUL_RZERO; CEXP_0];
      ALL_TAC] THEN
    ABBREV_TAC `v = \n. (u:num->complex) n / Cx(&n) cpow Cx s` THEN
    SUBGOAL_THEN
     `!p r. u(p EXP r) * (Cx(&p) cpow --Cx s) pow r =
            (v:num->complex)(p EXP r)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN EXPAND_TAC "v" THEN
      ASM_REWRITE_TAC[CPOW_NEG; COMPLEX_POW_INV; complex_div];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `real_summable (from 1) (\n. norm((v:num->complex) n))`
    ASSUME_TAC THENL [EXPAND_TAC "v" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `family_summable (from 1) (v:num->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
      EXISTS_TAC `\n. norm((v:num->complex) n)` THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[summable] THEN
      EXISTS_TAC `infsum (from 0) (\r. (v:num->complex)(p EXP r))` THEN
      MATCH_MP_TAC EULER_FACTOR_SUMS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `infsum (from 1) (v:num->complex) = family_sum (from 1) v`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC USUM_SERIES THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EULER_PRODUCT_GEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "v" THEN MATCH_MP_TAC LSERIES_TERM_MULTIPLICATIVE THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "v" THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; CLOG_1;
               COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_DIV_1]]) in
  let DS_LSERIES_RATIO = prove
   (`!(S:num->bool) (a:num->complex) (b:num->complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex) (s:real).
       FINITE S /\ (!p. p IN S ==> prime p) /\
       a 1 = Cx(&1) /\ b 1 = Cx(&1) /\
       (!m n. coprime(m,n) ==> a(m * n) = a m * a n) /\
       (!m n. coprime(m,n) ==> b(m * n) = b m * b n) /\
       (!p. prime p
            ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                ring_mul (powser_ring complex_ring (:1)) (P p)
                  (\m:1->num. a(p EXP m one)) =
                ring_1(powser_ring complex_ring (:1))) /\
       (!p. prime p
            ==> Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                ring_mul (powser_ring complex_ring (:1)) (Q p)
                  (\m:1->num. b(p EXP m one)) =
                ring_1(powser_ring complex_ring (:1))) /\
       (!p. prime p /\ ~(p IN S) ==> P p = Q p) /\
       real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx s)) /\
       real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx s))
       ==> infsum (from 1) (\n. a n / Cx(&n) cpow Cx s) *
           cproduct S
             (\p. poly_eval complex_ring (P p) (Cx(&p) cpow --Cx s)) =
           infsum (from 1) (\n. b n / Cx(&n) cpow Cx s) *
           cproduct S
             (\p. poly_eval complex_ring (Q p) (Cx(&p) cpow --Cx s))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:num->complex`; `s:real`] DS_LSERIES_EULER_LIMIT) THEN
    MP_TAC(ISPECL [`b:num->complex`; `s:real`] DS_LSERIES_EULER_LIMIT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `A = \p. infsum (from 0)
      (\r. (a:num->complex)(p EXP r) * (Cx(&p) cpow --Cx s) pow r)` THEN
    ABBREV_TAC `B = \p. infsum (from 0)
      (\r. (b:num->complex)(p EXP r) * (Cx(&p) cpow --Cx s) pow r)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LB")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LA")) THEN
    SUBGOAL_THEN
     `!p. prime p
          ==> poly_eval complex_ring (P p) (Cx(&p) cpow --Cx s) *
              (A:num->complex) p = Cx(&1) /\
              poly_eval complex_ring (Q p) (Cx(&p) cpow --Cx s) *
              (B:num->complex) p = Cx(&1)`
    (LABEL_TAC "INV") THENL
     [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
      MATCH_MP_TAC DS_POLY_SERIES_INV THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE] o
      check (fun th -> concl th = `FINITE (S:num->bool)`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `\x. cproduct {p | prime p /\ p <= x} (A:num->complex) *
      cproduct S (\p. poly_eval complex_ring (P p) (Cx(&p) cpow --Cx s))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LIM_CONST];
      ALL_TAC] THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\x. cproduct {p | prime p /\ p <= x} (B:num->complex) *
      cproduct S (\p. poly_eval complex_ring (Q p) (Cx(&p) cpow --Cx s))` THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LIM_CONST]]
       THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N0:num` THEN
    X_GEN_TAC `x:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `FINITE {p | prime p /\ p <= x}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= x}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LE] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{p | prime p /\ p <= x} = S UNION ({p | prime p /\ p <= x} DIFF S)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_DIFF; IN_ELIM_THM] THEN
      ASM_SMT_TAC[LE_TRANS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_UNION; FINITE_DIFF;
                 SET_RULE `DISJOINT (s:num->bool) (t DIFF s)`] THEN
    SUBGOAL_THEN
     `cproduct ({p | prime p /\ p <= x} DIFF S) (B:num->complex) =
      cproduct ({p | prime p /\ p <= x} DIFF S) A`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN
      REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(P:num->(1->num)->complex) q = Q q` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "INV" (MP_TAC o SPEC `q:num`) THEN
      REWRITE_TAC[ASSUME `prime q`;
                  ASSUME `(P:num->(1->num)->complex) q = Q q`] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `a * x = Cx(&1) /\ b * y = Cx(&1) ==> (b * d) * y = (a * d) * x:complex`)
       THEN
    CONJ_TAC THEN ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN ASM_SMT_TAC[COMPLEX_MUL_SYM]) in
  let DS_CPRODUCT_POLY_CPOW_HOLOMORPHIC = prove
   (`!(S:num->bool) (P:num->(1->num)->complex) (h:complex->complex).
       FINITE S /\
       (!p. p IN S ==> P p IN ring_carrier(poly_ring complex_ring (:1))) /\
       h holomorphic_on (:complex)
       ==> (\t. cproduct S
                  (\p. poly_eval complex_ring (P p) (Cx(&p) cpow h t)))
           holomorphic_on (:complex)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\p:num t:complex. poly_eval complex_ring (P p) (Cx(&p) cpow h t)`;
      `S:num->bool`; `(:complex)`] HOLOMORPHIC_ON_CPRODUCT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN ASM_REWRITE_TAC[]) in
  let DS_ENTIRE_MUL_EQ_0 = prove
   (`!(f:complex->complex) (g:complex->complex) (z1:complex).
       f holomorphic_on (:complex) /\ g holomorphic_on (:complex) /\
       (!z. f z * g z = Cx(&0)) /\ ~(f z1 = Cx(&0))
       ==> !z. g z = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `z1:complex`; `(:complex)`;
                   `Cx(&0)`] CONTINUOUS_ON_OPEN_AVOID) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; OPEN_UNIV; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`g:complex->complex`; `(:complex)`; `ball(z1:complex,e)`;
                   `z1:complex`] ANALYTIC_CONTINUATION) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV; IN_UNIV] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[LIMPT_BALL; CENTRE_IN_CBALL; REAL_LT_IMP_LE];
        REWRITE_TAC[IN_BALL] THEN ASM_MESON_TAC[COMPLEX_ENTIRE]];
      REWRITE_TAC[]]) in
  let DS_POLY_CNJ = prove
   (`!P:(1->num)->complex.
       P IN ring_carrier(poly_ring complex_ring (:1))
       ==> (cnj o P) IN ring_carrier(poly_ring complex_ring (:1)) /\
           poly_deg complex_ring (cnj o P) = poly_deg complex_ring P /\
           (!k. coeff k (cnj o P) = cnj(coeff k P)) /\
           (!z. poly_eval complex_ring (cnj o P) z =
                cnj(poly_eval complex_ring P (cnj z)))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_monomorphism(complex_ring,complex_ring) cnj`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_monomorphism; RING_HOMOMORPHISM_CNJ; CNJ_INJ] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_polynomial complex_ring (P:(1->num)->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(P:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))` THEN
      SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(cnj o (P:(1->num)->complex)) IN
      ring_carrier(poly_ring complex_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
      MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `complex_ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg complex_ring (cnj o P) =
      poly_deg complex_ring (P:(1->num)->complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_DEG_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. coeff k (cnj o P) = cnj(coeff k (P:(1->num)->complex))`
    ASSUME_TAC THENL [REWRITE_TAC[coeff; o_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; CNJ_VSUM; FINITE_NUMSEG; CNJ_MUL;
                 CNJ_POW; CNJ_CNJ]) in
  let DS_LSERIES_NONZERO_SOMEWHERE = prove
   (`!(u:num->complex) (sigma1:real).
       u 1 = Cx(&1) /\
       (!s. sigma1 < s
            ==> real_summable (from 1) (\n. norm(u n / Cx(&n) cpow Cx s)))
       ==> ?s. sigma1 < s /\
               ~(infsum (from 1) (\n. u n / Cx(&n) cpow Cx s) = Cx(&0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z. Cx(&1) cpow z = Cx(&1)` ASSUME_TAC THENL
     [SIMP_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; CLOG_1;
               COMPLEX_MUL_RZERO; CEXP_0];
      ALL_TAC] THEN
    ABBREV_TAC `(s0:real) = sigma1 + &1` THEN
    SUBGOAL_THEN
     `real_summable (from 1)
        (\n. norm((u:num->complex) n / Cx(&n) cpow Cx s0))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "s0" THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `K = real_infsum (from 1)
      (\n. norm((u:num->complex) n / Cx(&n) cpow Cx s0))` THEN
    X_CHOOSE_TAC `N:num` (SPEC `K:real` REAL_ARCH_POW2) THEN
    EXISTS_TAC `(s0:real) + &N` THEN CONJ_TAC THENL
     [EXPAND_TAC "s0" THEN MP_TAC(SPEC `N:num` REAL_POS) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. 1 <= n
          ==> (u:num->complex) n / Cx(&n) cpow Cx(s0 + &N) =
              (u n / Cx(&n) cpow Cx s0) / Cx(&n) pow N`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[CX_ADD; CPOW_ADD; CPOW_N; CX_INJ; REAL_OF_NUM_EQ] THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    ABBREV_TAC `L = infsum (from 1)
      (\n. (u:num->complex) n / Cx(&n) cpow Cx(s0 + &N))` THEN
    MP_TAC(ISPECL
     [`\n. (u:num->complex) n / Cx(&n) cpow Cx(s0 + &N) -
           (if n = 1 then Cx(&1) else Cx(&0))`;
      `lift o (\n. norm((u:num->complex) n / Cx(&n) cpow Cx s0) *
                   inv(&2 pow N))`;
      `from 1`; `lift(K * inv(&2 pow N))`] SERIES_COMPARISON_BOUND) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_SUMS] THEN MATCH_MP_TAC REAL_SERIES_RMUL THEN
        EXPAND_TAC "K" THEN ASM_REWRITE_TAC[REAL_SUMS_INFSUM];
        ALL_TAC] THEN
      REWRITE_TAC[IN_FROM; o_THM; LIFT_DROP] THEN X_GEN_TAC `n:num` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `n = 1` THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_DIV_1; COMPLEX_SUB_REFL;
                    COMPLEX_NORM_0] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ]
          THEN
        MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
        REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
        GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_DIV] THEN
        REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM;
                    real_div] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
          ASM_ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:complex` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
    REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `L = l + Cx(&1)` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC
       `\n. ((u:num->complex) n / Cx(&n) cpow Cx(s0 + &N) -
             (if n = 1 then Cx(&1) else Cx(&0))) +
            (if n = 1 then Cx(&1) else Cx(&0))` THEN
      CONJ_TAC THENL [REWRITE_TAC[COMPLEX_SUB_ADD]; ALL_TAC] THEN
      MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{1}` THEN
      SIMP_TAC[FINITE_SING; SING_SUBSET; IN_FROM; IN_SING; VSUM_SING;
               COMPLEX_VEC_0; LE_REFL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (COMPLEX_RING `l + Cx(&1) = Cx(&0) ==> l = --Cx(&1)`)) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM]) THEN
    SUBGOAL_THEN `K * inv(&2 pow N) < &1` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_POW_LT;
                   REAL_ARITH `(&0:real) < &2`; REAL_MUL_LID];
      ASM_REAL_ARITH_TAC]) in
  let DS_FE_RAY_TO_ENTIRE = prove
   (`!(F1:complex->complex) (F2:complex->complex) (H1:complex->complex)
      (H2:complex->complex) (RP:complex->complex) (RQ:complex->complex)
      (G:complex->complex) (A:real) (B:real)
      (La:real->complex) (Lb:real->complex) (r0:real).
       F1 holomorphic_on (:complex) /\ F2 holomorphic_on (:complex) /\
       H1 holomorphic_on (:complex) /\ H2 holomorphic_on (:complex) /\
       RP holomorphic_on (:complex) /\ RQ holomorphic_on (:complex) /\
       (!s. r0 < s
            ==> F1(Cx s) = F2(Cx s) * (Cx A cpow Cx s * G(Cx s) * La s) /\
                H1(Cx s) = H2(Cx s) * (Cx B cpow Cx s * G(Cx s) * Lb s) /\
                La s * RP(Cx s) = Lb s * RQ(Cx s))
       ==> !t. F1 t * H2 t * Cx B cpow t * RP t =
               H1 t * F2 t * Cx A cpow t * RQ t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t. (F1:complex->complex) t * (H2:complex->complex) t *
           Cx B cpow t * (RP:complex->complex) t`;
      `\t. (H1:complex->complex) t * (F2:complex->complex) t *
           Cx A cpow t * (RQ:complex->complex) t`; `r0:real`]
     DS_ENTIRE_EQ_ON_REAL_RAY) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
      TRY(MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
          REWRITE_TAC[HOLOMORPHIC_ON_ID] THEN NO_TAC) THEN
      ASM_REWRITE_TAC[ETA_AX];
      REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
      TRY(MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
          REWRITE_TAC[HOLOMORPHIC_ON_ID] THEN NO_TAC) THEN
      ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(La:real->complex) s * (RP:complex->complex)(Cx s) =
        (Lb:real->complex) s * (RQ:complex->complex)(Cx s)` THEN
      CONV_TAC COMPLEX_RING]) in
  let DS_CNJ_LSERIES_FACTOR = prove
   (`!(S:num->bool) (a:num->complex) (P:num->(1->num)->complex) (s:real).
       FINITE S /\
       (!p. p IN S ==> P p IN ring_carrier(poly_ring complex_ring (:1))) /\
       real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx s))
       ==> cnj(infsum (from 1) (\n. a n / Cx(&n) cpow Cx s) *
               cproduct S
                 (\p. poly_eval complex_ring (P p) (Cx(&p) cpow --Cx s))) =
           infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow Cx s) *
           cproduct S
             (\p. poly_eval complex_ring (cnj o P p) (Cx(&p) cpow --Cx s))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!n x. cnj(Cx(&n) cpow Cx x) = Cx(&n) cpow Cx x`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ] THEN
      COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
      ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LE_1; GSYM CX_MUL;
                   GSYM CX_EXP; CNJ_CX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CNJ_MUL; CNJ_CPRODUCT] THEN BINOP_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      MP_TAC(ISPECL [`from 1`; `\n. (a:num->complex) n / Cx(&n) cpow Cx s`;
        `infsum (from 1) (\n. (a:num->complex) n / Cx(&n) cpow Cx s)`]
        SUMS_CNJ) THEN
      ASM_REWRITE_TAC[CNJ_DIV] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUMS_INFSUM; summable] THEN
      EXISTS_TAC `family_sum (from 1)
          (\n. (a:num->complex) n / Cx(&n) cpow Cx s)`
        THEN
      MATCH_MP_TAC USUM_SERIES THEN MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
      EXISTS_TAC `\n. norm((a:num->complex) n / Cx(&n) cpow Cx s)` THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[DS_POLY_CNJ; GSYM CX_NEG]]) in
  let DS_NPRODUCT_INDEX_ON = prove
   (`!(S:num->bool) (n:num).
       ~(n = 0) /\ (!p. p IN S ==> prime p) /\
       (!p. prime p /\ p divides n ==> p IN S)
       ==> nproduct S (\p. p EXP index p n) = n`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP PRIME_FACTORIZATION th)]) THEN
    MATCH_MP_TAC NPRODUCT_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `index p n = 0` (fun th -> REWRITE_TAC[th; EXP]) THEN
    REWRITE_TAC[INDEX_EQ_0] THEN ASM_MESON_TAC[]) in
  let DS_CPRODUCT_CPOW_INDEX = prove
   (`!(S:num->bool) (n:num) (z:complex).
       FINITE S /\ ~(n = 0) /\ (!p. p IN S ==> prime p) /\
       (!p. prime p /\ p divides n ==> p IN S)
       ==> cproduct S (\p. Cx(&p) cpow (Cx(&(index p n)) * z)) =
           Cx(&n) cpow z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z. Cx(&1) cpow z = Cx(&1)` ASSUME_TAC THENL
     [SIMP_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; CLOG_1;
               COMPLEX_MUL_RZERO; CEXP_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:num->num T. FINITE T
        ==> cproduct T (\p. Cx(&(f p)) cpow z) = Cx(&(nproduct T f)) cpow z`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      ASM_SIMP_TAC[CPRODUCT_CLAUSES; NPRODUCT_CLAUSES; CPOW_NUM_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p k. Cx(&(p EXP k)) cpow z = (Cx(&p) cpow z) pow k`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[EXP; complex_pow; CPOW_NUM_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cproduct S (\p. Cx(&(p EXP index p n)) cpow z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
      ASM_REWRITE_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ] THEN
      REWRITE_TAC[GSYM CEXP_N; COMPLEX_MUL_ASSOC];
      ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN MATCH_MP_TAC DS_NPRODUCT_INDEX_ON THEN
      ASM_REWRITE_TAC[]]) in
  let DS_LEVEL_CPOW_FACTOR = prove
   (`!(S:num->bool) (Ma1:num) (Ma2:num) (Mb:num) (z:complex).
       FINITE S /\ (!p. p IN S ==> prime p) /\
       ~(Ma1 = 0) /\ ~(Ma2 = 0) /\ ~(Mb = 0) /\
       (!p. prime p /\ p divides Ma1 * Ma2 * Mb ==> p IN S)
       ==> cproduct S
             (\p. Cx(&p) cpow
                  (Cx(real_of_int(&(index p Mb) + &(index p Ma2) -
                                  &(index p Ma1))) * z)) *
           Cx(&Ma1) cpow z =
           Cx(&Mb) cpow z * Cx(&Ma2) cpow z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. n IN {Ma1,Ma2,Mb}
          ==> Cx(&n) cpow z =
              cproduct S (\p. Cx(&p) cpow (Cx(&(index p n)) * z))`
    MP_TAC THENL
     [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC DS_CPRODUCT_CPOW_INDEX THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL; MULT_ASSOC];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MESON[th]
     `Cx(&Ma1) cpow z = cproduct S (\p. Cx(&p) cpow (Cx(&(index p Ma1)) * z)) /\
      Cx(&Ma2) cpow z = cproduct S (\p. Cx(&p) cpow (Cx(&(index p Ma2)) * z)) /\
      Cx(&Mb) cpow z = cproduct S (\p. Cx(&p) cpow (Cx(&(index p Mb)) * z))`])
        THEN
    ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM CPOW_ADD] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[int_add_th; int_sub_th; int_of_num_th; CX_ADD; CX_SUB] THEN
    CONV_TAC COMPLEX_RING) in
  let DS_POWSER_INV_COEFF0 = prove
   (`!(P:(1->num)->complex) (c:num->complex).
       ring_mul (powser_ring complex_ring (:1)) P (\m:1->num. c(m one)) =
       ring_1(powser_ring complex_ring (:1)) /\ c 0 = Cx(&1)
       ==> coeff 0 P = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `coeff 0:((1->num)->complex)->complex` o
      check (fun th -> is_eq(concl th) &&
                       type_of(lhs(concl th)) <> `:complex`)) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_MUL; COEFF_POLY_1;
                COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
    REWRITE_TAC[NUMSEG_SING; VSUM_SING; coeff; SUB_REFL] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID]) in
  let DS_SQRT_CPOW_SQUARE = prove
   (`!(x:real) (z:complex).
       &0 <= x ==> (Cx(sqrt x) cpow z) pow 2 = Cx x cpow z`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `(x:real) = &0` THENL
     [ASM_REWRITE_TAC[cpow; SQRT_0] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (x:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
      THEN
    ASM_SIMP_TAC[cpow; CX_INJ; SQRT_EQ_0; GSYM CX_LOG; SQRT_POS_LT;
                 LOG_SQRT; GSYM CEXP_N] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD) in
  let DS_CARD2_ENTIRE_IDS = prove
   (`!(S:num->bool) (a:num->complex) (b:num->complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex)
      (Ma1:num) (Ma2:num) (Mb:num) (G:complex->complex) (sigma1:real)
      (wa:complex) (wb:complex)
      (La1:complex->complex) (La2:complex->complex)
      (La1':complex->complex) (La2':complex->complex)
      (Lb1:complex->complex) (Lb2:complex->complex)
      (Lb1':complex->complex) (Lb2':complex->complex).
        FINITE S /\ (!p. p IN S ==> prime p) /\
        a 1 = Cx(&1) /\ b 1 = Cx(&1) /\
        (!m n. coprime(m,n) ==> a(m * n) = a m * a n) /\
        (!m n. coprime(m,n) ==> b(m * n) = b m * b n) /\
        (!p. prime p
             ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (P p)
                   (\m:1->num. a(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p
             ==> Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (Q p)
                   (\m:1->num. b(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p /\ ~(p IN S) ==> P p = Q p) /\
        (!p z. p IN S /\ poly_eval complex_ring (P p) z = Cx(&0)
               ==> norm z = &1) /\
        (!p. p IN S
             ==> (!z. poly_eval complex_ring (Q p) z = Cx(&0)
                      ==> &1 < norm z pow 2 * &p) \/
                 poly_deg complex_ring (Q p) <= 2 /\
                 norm(coeff 2 (Q p)) = &1) /\
        ~(Ma1 = 0) /\ ~(Ma2 = 0) /\ ~(Mb = 0) /\
        (!p. prime p /\ p divides Ma1 * Ma2 * Mb ==> p IN S) /\
        (!s. sigma1 < s ==> ~(G(Cx s) = Cx(&0))) /\
        (!s. sigma1 < s
             ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx s)) /\
                 real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx s))) /\
        ~(wa = Cx(&0)) /\ ~(wb = Cx(&0)) /\
        La1 holomorphic_on (:complex) /\ La2 holomorphic_on (:complex) /\
        La1' holomorphic_on (:complex) /\ La2' holomorphic_on (:complex) /\
        Lb1 holomorphic_on (:complex) /\ Lb2 holomorphic_on (:complex) /\
        Lb1' holomorphic_on (:complex) /\ Lb2' holomorphic_on (:complex) /\
        (!s. sigma1 < s
             ==> ~(La2(Cx s) = Cx(&0)) /\ ~(La2'(Cx s) = Cx(&0)) /\
                 La1(Cx s) =
                 La2(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. a n / Cx(&n) cpow Cx s)) /\
                 La1'(Cx s) =
                 La2'(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow Cx s))) /\
        (!s. sigma1 < s
             ==> ~(Lb2(Cx s) = Cx(&0)) /\ ~(Lb2'(Cx s) = Cx(&0)) /\
                 Lb1(Cx s) =
                 Lb2(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. b n / Cx(&n) cpow Cx s)) /\
                 Lb1'(Cx s) =
                 Lb2'(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(b n) / Cx(&n) cpow Cx s))) /\
        (!s. La1(Cx(&1) - s) = wa * La1' s) /\
        (!s. La2(Cx(&1) - s) = La2' s) /\
        (!s. Lb1(Cx(&1) - s) = wb * Lb1' s) /\
        (!s. Lb2(Cx(&1) - s) = Lb2' s)
        ==> (!t. La1 t * Lb2 t * Cx(sqrt(&Mb)) cpow t *
                 cproduct S (\p. poly_eval complex_ring (P p) (Cx(&p) cpow --t))
                   =
                 Lb1 t * La2 t * Cx(sqrt(&Ma1 / &Ma2)) cpow t *
                 cproduct S (\p. poly_eval complex_ring (Q p) (Cx(&p) cpow
                   --t))) /\
            (!t. La1' t * Lb2' t * Cx(sqrt(&Mb)) cpow t *
                 cproduct S
                   (\p. poly_eval complex_ring (cnj o P p) (Cx(&p) cpow --t)) =
                 Lb1' t * La2' t * Cx(sqrt(&Ma1 / &Ma2)) cpow t *
                 cproduct S
                   (\p. poly_eval complex_ring (cnj o Q p) (Cx(&p) cpow --t)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!p. p IN S
          ==> (P:num->(1->num)->complex) p IN
              ring_carrier(poly_ring complex_ring (:1)) /\
              (Q:num->(1->num)->complex) p IN
              ring_carrier(poly_ring complex_ring (:1)) /\
              (cnj o P p) IN ring_carrier(poly_ring complex_ring (:1)) /\
              (cnj o Q p) IN ring_carrier(poly_ring complex_ring (:1))`
    (LABEL_TAC "car") THENL [ASM_SMT_TAC[DS_POLY_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `(\t:complex. --t) holomorphic_on (:complex)`
     (LABEL_TAC "hneg") THENL
     [SIMP_TAC[HOLOMORPHIC_ON_NEG; HOLOMORPHIC_ON_ID]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`La1:complex->complex`; `La2:complex->complex`;
        `Lb1:complex->complex`; `Lb2:complex->complex`;
        `\t:complex. cproduct S (\p. poly_eval complex_ring
           ((P:num->(1->num)->complex) p) (Cx(&p) cpow --t))`;
        `\t:complex. cproduct S (\p. poly_eval complex_ring
           ((Q:num->(1->num)->complex) p) (Cx(&p) cpow --t))`;
        `G:complex->complex`; `sqrt(&Ma1 / &Ma2)`; `sqrt(&Mb)`;
        `\s:real. infsum (from 1) (\n. (a:num->complex) n / Cx(&n) cpow Cx s)`;
        `\s:real. infsum (from 1) (\n. (b:num->complex) n / Cx(&n) cpow Cx s)`;
        `sigma1:real`] DS_FE_RAY_TO_ENTIRE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`S:num->bool`; `P:num->(1->num)->complex`;
          `\t:complex. --t`] DS_CPRODUCT_POLY_CPOW_HOLOMORPHIC) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`S:num->bool`; `Q:num->(1->num)->complex`;
          `\t:complex. --t`] DS_CPRODUCT_POLY_CPOW_HOLOMORPHIC) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        X_GEN_TAC `s:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC DS_LSERIES_RATIO THEN ASM_SIMP_TAC[]];
      MP_TAC(ISPECL
       [`La1':complex->complex`; `La2':complex->complex`;
        `Lb1':complex->complex`; `Lb2':complex->complex`;
        `\t:complex. cproduct S (\p. poly_eval complex_ring
           (cnj o (P:num->(1->num)->complex) p) (Cx(&p) cpow --t))`;
        `\t:complex. cproduct S (\p. poly_eval complex_ring
           (cnj o (Q:num->(1->num)->complex) p) (Cx(&p) cpow --t))`;
        `G:complex->complex`; `sqrt(&Ma1 / &Ma2)`; `sqrt(&Mb)`;
        `\s:real. infsum (from 1)
           (\n. cnj((a:num->complex) n) / Cx(&n) cpow Cx s)`;
        `\s:real. infsum (from 1)
           (\n. cnj((b:num->complex) n) / Cx(&n) cpow Cx s)`;
        `sigma1:real`] DS_FE_RAY_TO_ENTIRE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`S:num->bool`; `\p:num. cnj o (P:num->(1->num)->complex)
         p`;
          `\t:complex. --t`] DS_CPRODUCT_POLY_CPOW_HOLOMORPHIC) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`S:num->bool`; `\p:num. cnj o (Q:num->(1->num)->complex)
          p`;
          `\t:complex. --t`] DS_CPRODUCT_POLY_CPOW_HOLOMORPHIC) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        X_GEN_TAC `s:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`S:num->bool`; `a:num->complex`;
          `P:num->(1->num)->complex`; `s:real`] DS_CNJ_LSERIES_FACTOR) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`S:num->bool`; `b:num->complex`;
          `Q:num->(1->num)->complex`; `s:real`] DS_CNJ_LSERIES_FACTOR) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        AP_TERM_TAC THEN MATCH_MP_TAC DS_LSERIES_RATIO THEN ASM_SIMP_TAC[]]]) in
  let DS_CARD2_DIFF_ZERO = prove
   (`!(S:num->bool) (a:num->complex) (b:num->complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex)
      (Ma1:num) (Ma2:num) (Mb:num) (G:complex->complex) (sigma1:real)
      (wa:complex) (wb:complex)
      (La1:complex->complex) (La2:complex->complex)
      (La1':complex->complex) (La2':complex->complex)
      (Lb1:complex->complex) (Lb2:complex->complex)
      (Lb1':complex->complex) (Lb2':complex->complex).
        FINITE S /\ (!p. p IN S ==> prime p) /\
        a 1 = Cx(&1) /\ b 1 = Cx(&1) /\
        (!m n. coprime(m,n) ==> a(m * n) = a m * a n) /\
        (!m n. coprime(m,n) ==> b(m * n) = b m * b n) /\
        (!p. prime p
             ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (P p)
                   (\m:1->num. a(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p
             ==> Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (Q p)
                   (\m:1->num. b(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p /\ ~(p IN S) ==> P p = Q p) /\
        (!p z. p IN S /\ poly_eval complex_ring (P p) z = Cx(&0)
               ==> norm z = &1) /\
        (!p. p IN S
             ==> (!z. poly_eval complex_ring (Q p) z = Cx(&0)
                      ==> &1 < norm z pow 2 * &p) \/
                 poly_deg complex_ring (Q p) <= 2 /\
                 norm(coeff 2 (Q p)) = &1) /\
        ~(Ma1 = 0) /\ ~(Ma2 = 0) /\ ~(Mb = 0) /\
        (!p. prime p /\ p divides Ma1 * Ma2 * Mb ==> p IN S) /\
        (!s. sigma1 < s ==> ~(G(Cx s) = Cx(&0))) /\
        (!s. sigma1 < s
             ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx s)) /\
                 real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx s))) /\
        ~(wa = Cx(&0)) /\ ~(wb = Cx(&0)) /\
        La1 holomorphic_on (:complex) /\ La2 holomorphic_on (:complex) /\
        La1' holomorphic_on (:complex) /\ La2' holomorphic_on (:complex) /\
        Lb1 holomorphic_on (:complex) /\ Lb2 holomorphic_on (:complex) /\
        Lb1' holomorphic_on (:complex) /\ Lb2' holomorphic_on (:complex) /\
        (!s. sigma1 < s
             ==> ~(La2(Cx s) = Cx(&0)) /\ ~(La2'(Cx s) = Cx(&0)) /\
                 La1(Cx s) =
                 La2(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. a n / Cx(&n) cpow Cx s)) /\
                 La1'(Cx s) =
                 La2'(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow Cx s))) /\
        (!s. sigma1 < s
             ==> ~(Lb2(Cx s) = Cx(&0)) /\ ~(Lb2'(Cx s) = Cx(&0)) /\
                 Lb1(Cx s) =
                 Lb2(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. b n / Cx(&n) cpow Cx s)) /\
                 Lb1'(Cx s) =
                 Lb2'(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(b n) / Cx(&n) cpow Cx s))) /\
        (!s. La1(Cx(&1) - s) = wa * La1' s) /\
        (!s. La2(Cx(&1) - s) = La2' s) /\
        (!s. Lb1(Cx(&1) - s) = wb * Lb1' s) /\
        (!s. Lb2(Cx(&1) - s) = Lb2' s)
        ==> !t. wa * Cx(sqrt(&Mb)) cpow (Cx(&1) - t) * Cx(sqrt(&Ma1 / &Ma2))
          cpow t *
                 cproduct S
                   (\p. poly_eval complex_ring (P p) (Cx(&p) cpow (t - Cx(&1))))
                     *
                 cproduct S
                   (\p. poly_eval complex_ring (cnj o Q p) (Cx(&p) cpow --t)) =
                wb * Cx(sqrt(&Ma1 / &Ma2)) cpow (Cx(&1) - t) * Cx(sqrt(&Mb))
                  cpow t *
                 cproduct S
                   (\p. poly_eval complex_ring (cnj o P p) (Cx(&p) cpow --t)) *
                 cproduct S
                   (\p. poly_eval complex_ring (Q p) (Cx(&p) cpow (t -
                     Cx(&1))))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP DS_CARD2_ENTIRE_IDS th) THEN
      STRIP_ASSUME_TAC th) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
    SUBGOAL_THEN
     `!p. p IN S
          ==> (P:num->(1->num)->complex) p IN
              ring_carrier(poly_ring complex_ring (:1)) /\
              (Q:num->(1->num)->complex) p IN
              ring_carrier(poly_ring complex_ring (:1)) /\
              (cnj o P p) IN ring_carrier(poly_ring complex_ring (:1)) /\
              (cnj o Q p) IN ring_carrier(poly_ring complex_ring (:1))`
    (LABEL_TAC "car") THENL [ASM_SMT_TAC[DS_POLY_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `(\t:complex. --t) holomorphic_on (:complex) /\
                  (\t:complex. t - Cx(&1)) holomorphic_on (:complex) /\
                  (\t:complex. Cx(&1) - t) holomorphic_on (:complex)`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC HOLOMORPHIC_ON_NEG) THEN
      TRY(MATCH_MP_TAC HOLOMORPHIC_ON_SUB) THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST]; ALL_TAC] THEN
    MAP_EVERY (fun (pp,hh) ->
      MP_TAC(ISPECL [`S:num->bool`; pp; hh]
        DS_CPRODUCT_POLY_CPOW_HOLOMORPHIC) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC])
     [`P:num->(1->num)->complex`,`\t:complex. t - Cx(&1)`;
      `Q:num->(1->num)->complex`,`\t:complex. t - Cx(&1)`;
      `\p:num. cnj o (P:num->(1->num)->complex) p`,`\t:complex. --t`;
      `\p:num. cnj o (Q:num->(1->num)->complex) p`,`\t:complex. --t`] THEN
    SUBGOAL_THEN
     `!t. (La1' t * Lb2' t) *
          ((wa * Cx(sqrt(&Mb)) cpow (Cx(&1) - t) *
            Cx(sqrt(&Ma1 / &Ma2)) cpow t *
            cproduct S (\p. poly_eval complex_ring ((P:num->(1->num)->complex)
              p)
              (Cx(&p) cpow (t - Cx(&1)))) *
            cproduct S (\p. poly_eval complex_ring
              (cnj o (Q:num->(1->num)->complex) p) (Cx(&p) cpow --t))) -
           (wb * Cx(sqrt(&Ma1 / &Ma2)) cpow (Cx(&1) - t) *
            Cx(sqrt(&Mb)) cpow t *
            cproduct S (\p. poly_eval complex_ring (cnj o P p)
              (Cx(&p) cpow --t)) *
            cproduct S (\p. poly_eval complex_ring (Q p)
              (Cx(&p) cpow (t - Cx(&1)))))) = Cx(&0)`
     (LABEL_TAC "xd") THENL
     [X_GEN_TAC `t:complex` THEN
      REMOVE_THEN "e1" (MP_TAC o SPEC `Cx(&1) - t`) THEN
      REMOVE_THEN "e2" (MP_TAC o SPEC `t:complex`) THEN
      ASM_REWRITE_TAC[COMPLEX_NEG_SUB] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `?s1. sigma1 < s1 /\ ~(La1'(Cx s1) * Lb2'(Cx s1) = Cx(&0))`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\n:num. cnj((a:num->complex) n)`; `sigma1:real`]
        DS_LSERIES_NONZERO_SOMEWHERE) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[CNJ_CX; COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ] THEN
        REWRITE_TAC[GSYM COMPLEX_NORM_DIV] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s1:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `s1:real` THEN
      ASM_SIMP_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM; CPOW_EQ_0; CX_INJ;
                   SQRT_EQ_0; REAL_DIV_EQ_0; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    MATCH_MP_TAC DS_ENTIRE_MUL_EQ_0 THEN
    EXISTS_TAC
     `\t:complex. (La1':complex->complex) t * (Lb2':complex->complex) t` THEN
    EXISTS_TAC `Cx s1` THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
      FIRST [ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN NO_TAC;
             MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
             ASM_REWRITE_TAC[HOLOMORPHIC_ON_ID] THEN NO_TAC]]) in
  let DS_CARD2_ALGEBRA = prove
   (`!(wa:complex) (wb:complex) (A:complex) (B:complex) (E:complex)
      (X:complex) (Y:complex) (a0:complex) (b0:complex) (a1:complex)
      (b1:complex) (m1:complex) (m2:complex) (mb:complex).
       ~(wa = Cx(&0)) /\ ~(B = Cx(&0)) /\ ~(a0 = Cx(&0)) /\
       ~(b0 = Cx(&0)) /\ ~(m1 = Cx(&0)) /\ ~(m2 = Cx(&0)) /\
       ~(mb = Cx(&0)) /\
       a1 = A / a0 /\ b1 = B / b0 /\ a0 pow 2 * m2 = m1 /\ b0 pow 2 = mb /\
       E * inv m1 = inv mb * inv m2 /\
       wa * b1 * a0 * X = wb * a1 * b0 * Y
       ==> E * X = (wb * A / (wa * B)) * Y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(E:complex) = a0 pow 2 / b0 pow 2` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(E:complex) * inv(m1:complex) = inv(mb:complex) * inv(m2:complex)`;
        `(a0:complex) pow 2 * (m2:complex) = m1`;
        `(b0:complex) pow 2 = mb`; `~((a0:complex) = Cx(&0))`;
        `~((b0:complex) = Cx(&0))`; `~((m2:complex) = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(wa:complex) * (b1:complex) * (a0:complex) * (X:complex) =
       (wb:complex) * (a1:complex) * (b0:complex) * (Y:complex)`;
      `(a1:complex) = A / a0`; `(b1:complex) = B / b0`;
      `~((wa:complex) = Cx(&0))`; `~((B:complex) = Cx(&0))`;
      `~((a0:complex) = Cx(&0))`; `~((b0:complex) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD) in
  let DS_CARD2_LEVEL_EULER_EQ = prove
   (`!(S:num->bool) (a:num->complex) (b:num->complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex)
      (Ma1:num) (Ma2:num) (Mb:num) (G:complex->complex) (sigma1:real)
      (wa:complex) (wb:complex)
      (La1:complex->complex) (La2:complex->complex)
      (La1':complex->complex) (La2':complex->complex)
      (Lb1:complex->complex) (Lb2:complex->complex)
      (Lb1':complex->complex) (Lb2':complex->complex).
        FINITE S /\ (!p. p IN S ==> prime p) /\
        a 1 = Cx(&1) /\ b 1 = Cx(&1) /\
        (!m n. coprime(m,n) ==> a(m * n) = a m * a n) /\
        (!m n. coprime(m,n) ==> b(m * n) = b m * b n) /\
        (!p. prime p
             ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (P p)
                   (\m:1->num. a(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p
             ==> Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (Q p)
                   (\m:1->num. b(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p /\ ~(p IN S) ==> P p = Q p) /\
        (!p z. p IN S /\ poly_eval complex_ring (P p) z = Cx(&0)
               ==> norm z = &1) /\
        (!p. p IN S
             ==> (!z. poly_eval complex_ring (Q p) z = Cx(&0)
                      ==> &1 < norm z pow 2 * &p) \/
                 poly_deg complex_ring (Q p) <= 2 /\
                 norm(coeff 2 (Q p)) = &1) /\
        ~(Ma1 = 0) /\ ~(Ma2 = 0) /\ ~(Mb = 0) /\
        (!p. prime p /\ p divides Ma1 * Ma2 * Mb ==> p IN S) /\
        (!s. sigma1 < s ==> ~(G(Cx s) = Cx(&0))) /\
        (!s. sigma1 < s
             ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx s)) /\
                 real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx s))) /\
        ~(wa = Cx(&0)) /\ ~(wb = Cx(&0)) /\
        La1 holomorphic_on (:complex) /\ La2 holomorphic_on (:complex) /\
        La1' holomorphic_on (:complex) /\ La2' holomorphic_on (:complex) /\
        Lb1 holomorphic_on (:complex) /\ Lb2 holomorphic_on (:complex) /\
        Lb1' holomorphic_on (:complex) /\ Lb2' holomorphic_on (:complex) /\
        (!s. sigma1 < s
             ==> ~(La2(Cx s) = Cx(&0)) /\ ~(La2'(Cx s) = Cx(&0)) /\
                 La1(Cx s) =
                 La2(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. a n / Cx(&n) cpow Cx s)) /\
                 La1'(Cx s) =
                 La2'(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow Cx s))) /\
        (!s. sigma1 < s
             ==> ~(Lb2(Cx s) = Cx(&0)) /\ ~(Lb2'(Cx s) = Cx(&0)) /\
                 Lb1(Cx s) =
                 Lb2(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. b n / Cx(&n) cpow Cx s)) /\
                 Lb1'(Cx s) =
                 Lb2'(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(b n) / Cx(&n) cpow Cx s))) /\
        (!s. La1(Cx(&1) - s) = wa * La1' s) /\
        (!s. La2(Cx(&1) - s) = La2' s) /\
        (!s. Lb1(Cx(&1) - s) = wb * Lb1' s) /\
        (!s. Lb2(Cx(&1) - s) = Lb2' s)
        ==> !p. p IN S
                ==> &(index p Mb) + &(index p Ma2) - &(index p Ma1) = (&0:int)
                  /\
                    P p = Q p`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "dz" (MATCH_MP DS_CARD2_DIFF_ZERO th) THEN
      STRIP_ASSUME_TAC th) THEN
    SUBGOAL_THEN
     `!p. p IN S
          ==> (P:num->(1->num)->complex) p IN
              ring_carrier(poly_ring complex_ring (:1)) /\
              (Q:num->(1->num)->complex) p IN
              ring_carrier(poly_ring complex_ring (:1)) /\
              (cnj o P p) IN ring_carrier(poly_ring complex_ring (:1)) /\
              (cnj o Q p) IN ring_carrier(poly_ring complex_ring (:1))`
    (LABEL_TAC "car") THENL [ASM_SMT_TAC[DS_POLY_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime p
          ==> coeff 0 ((P:num->(1->num)->complex) p) = Cx(&1) /\
              coeff 0 ((Q:num->(1->num)->complex) p) = Cx(&1)`
    (LABEL_TAC "c0") THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC DS_POWSER_INV_COEFF0 THENL
       [EXISTS_TAC `\k. (a:num->complex)(p EXP k)`;
        EXISTS_TAC `\k. (b:num->complex)(p EXP k)`] THEN
      ASM_SIMP_TAC[EXP];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`S:num->bool`;
      `\p:num. &(index p Mb) + &(index p Ma2) - &(index p Ma1):int`;
      `wb * Cx(sqrt(&Ma1 / &Ma2)) / (wa * Cx(sqrt(&Mb)))`;
      `\p:num. cnj o (P:num->(1->num)->complex) p`;
      `\p:num. cnj o (Q:num->(1->num)->complex) p`;
      `P:num->(1->num)->complex`; `Q:num->(1->num)->complex`; `&0:real`]
     DS_EQ_OF_FINITE_EULER_PRODUCT_FE_NORM_COEFF_TWO) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[COMPLEX_DIV_EQ_0; COMPLEX_ENTIRE; CX_INJ; SQRT_EQ_0;
                        REAL_DIV_EQ_0; REAL_OF_NUM_EQ; DE_MORGAN_THM];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[DS_POLY_CNJ; CNJ_CX];
        MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
         [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
        SUBGOAL_THEN
         `poly_eval complex_ring ((P:num->(1->num)->complex) p) (cnj z) =
          Cx(&0)` ASSUME_TAC THENL
         [UNDISCH_TAC
           `poly_eval complex_ring (cnj o (P:num->(1->num)->complex) p) z =
            Cx(&0)` THEN
          ASM_SIMP_TAC[DS_POLY_CNJ; CNJ_EQ_0];
          ALL_TAC] THEN
        SUBGOAL_THEN `norm(cnj(z:complex)) = &1` MP_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[COMPLEX_NORM_CNJ] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID; REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC;
        MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
         [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
        SUBGOAL_THEN `norm(z:complex) = &1` SUBST1_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID; REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC;
        X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `!z. poly_eval complex_ring ((P:num->(1->num)->complex) p) z =
              Cx(&0) ==> norm z = &1`
        (LABEL_TAC "pr") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(!z. poly_eval complex_ring ((Q:num->(1->num)->complex) p) z =
               Cx(&0) ==> &1 < norm z pow 2 * &p) \/
          poly_deg complex_ring (Q p) <= 2 /\ norm(coeff 2 (Q p)) = &1`
        (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
         [ASM_SMT_TAC[]; DISJ1_TAC; DISJ2_TAC] THEN
        ASM_SIMP_TAC[DS_POLY_CNJ; CNJ_EQ_0; COMPLEX_NORM_CNJ] THEN
        REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_NORM_CNJ] THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `s:real` THEN DISCH_TAC THEN
        USE_THEN "dz" (MP_TAC o SPEC `Cx s`) THEN
        MP_TAC(REWRITE_RULE[CPOW_NEG] (ISPECL
         [`S:num->bool`; `Ma1:num`; `Ma2:num`; `Mb:num`; `--Cx s`]
         DS_LEVEL_CPOW_FACTOR)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC THEN DISCH_TAC] THEN
        SUBGOAL_THEN
         `~(Cx(sqrt(&Mb)) = Cx(&0)) /\ ~(Cx(sqrt(&Ma1 / &Ma2)) = Cx(&0)) /\
          ~(Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s = Cx(&0)) /\
          ~(Cx(sqrt(&Mb)) cpow Cx s = Cx(&0)) /\
          ~(Cx(&Ma1) cpow Cx s = Cx(&0)) /\ ~(Cx(&Ma2) cpow Cx s = Cx(&0)) /\
          ~(Cx(&Mb) cpow Cx s = Cx(&0))`
        STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; SQRT_EQ_0; REAL_DIV_EQ_0;
                          REAL_OF_NUM_EQ];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `Cx(sqrt(&Mb)) cpow (Cx(&1) - Cx s) =
          Cx(sqrt(&Mb)) / Cx(sqrt(&Mb)) cpow Cx s /\
          Cx(sqrt(&Ma1 / &Ma2)) cpow (Cx(&1) - Cx s) =
          Cx(sqrt(&Ma1 / &Ma2)) / Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s`
        STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC[CPOW_SUB; CPOW_N; COMPLEX_POW_1]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s) pow 2 * Cx(&Ma2) cpow Cx s =
          Cx(&Ma1) cpow Cx s`
        ASSUME_TAC THENL
         [SIMP_TAC[DS_SQRT_CPOW_SQUARE; REAL_LE_DIV; REAL_POS] THEN
          SIMP_TAC[GSYM CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_LE_DIV; REAL_POS;
                   GSYM CX_MUL] THEN
          ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_OF_NUM_EQ];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(Cx(sqrt(&Mb)) cpow Cx s) pow 2 = Cx(&Mb) cpow Cx s` ASSUME_TAC THENL
         [SIMP_TAC[DS_SQRT_CPOW_SQUARE; REAL_POS]; ALL_TAC] THEN
        SIMP_TAC[CPRODUCT_MUL; ASSUME `FINITE(S:num->bool)`] THEN
        MATCH_MP_TAC DS_CARD2_ALGEBRA THEN
        MAP_EVERY EXISTS_TAC
         [`Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s`; `Cx(sqrt(&Mb)) cpow Cx s`;
          `Cx(sqrt(&Ma1 / &Ma2)) cpow (Cx(&1) - Cx s)`;
          `Cx(sqrt(&Mb)) cpow (Cx(&1) - Cx s)`;
          `Cx(&Ma1) cpow Cx s`; `Cx(&Ma2) cpow Cx s`; `Cx(&Mb) cpow Cx s`] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th -> X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        MP_TAC(SPEC `p:num` th)) THEN
      ASM_SIMP_TAC[]]) in
  prove
   (`!(S:num->bool) (a:num->complex) (b:num->complex)
      (P:num->(1->num)->complex) (Q:num->(1->num)->complex)
      (Ma1:num) (Ma2:num) (Mb:num) (G:complex->complex) (sigma1:real)
      (wa:complex) (wb:complex)
      (La1:complex->complex) (La2:complex->complex)
      (La1':complex->complex) (La2':complex->complex)
      (Lb1:complex->complex) (Lb2:complex->complex)
      (Lb1':complex->complex) (Lb2':complex->complex).
        FINITE S /\ (!p. p IN S ==> prime p) /\
        a 1 = Cx(&1) /\ b 1 = Cx(&1) /\
        (!m n. coprime(m,n) ==> a(m * n) = a m * a n) /\
        (!m n. coprime(m,n) ==> b(m * n) = b m * b n) /\
        (!p. prime p
             ==> P p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (P p)
                   (\m:1->num. a(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p
             ==> Q p IN ring_carrier(poly_ring complex_ring (:1)) /\
                 ring_mul (powser_ring complex_ring (:1)) (Q p)
                   (\m:1->num. b(p EXP m one)) =
                 ring_1(powser_ring complex_ring (:1))) /\
        (!p. prime p /\ ~(p IN S) ==> P p = Q p) /\
        (!p z. p IN S /\ poly_eval complex_ring (P p) z = Cx(&0)
               ==> norm z = &1) /\
        (!p. p IN S
             ==> (!z. poly_eval complex_ring (Q p) z = Cx(&0)
                      ==> &1 < norm z pow 2 * &p) \/
                 poly_deg complex_ring (Q p) <= 2 /\
                 norm(coeff 2 (Q p)) = &1) /\
        ~(Ma1 = 0) /\ ~(Ma2 = 0) /\ ~(Mb = 0) /\
        (!p. prime p /\ p divides Ma1 * Ma2 * Mb ==> p IN S) /\
        (!s. sigma1 < s ==> ~(G(Cx s) = Cx(&0))) /\
        (!s. sigma1 < s
             ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx s)) /\
                 real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx s))) /\
        ~(wa = Cx(&0)) /\ ~(wb = Cx(&0)) /\
        La1 holomorphic_on (:complex) /\ La2 holomorphic_on (:complex) /\
        La1' holomorphic_on (:complex) /\ La2' holomorphic_on (:complex) /\
        Lb1 holomorphic_on (:complex) /\ Lb2 holomorphic_on (:complex) /\
        Lb1' holomorphic_on (:complex) /\ Lb2' holomorphic_on (:complex) /\
        (!s. sigma1 < s
             ==> ~(La2(Cx s) = Cx(&0)) /\ ~(La2'(Cx s) = Cx(&0)) /\
                 La1(Cx s) =
                 La2(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. a n / Cx(&n) cpow Cx s)) /\
                 La1'(Cx s) =
                 La2'(Cx s) *
                 (Cx(sqrt(&Ma1 / &Ma2)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow Cx s))) /\
        (!s. sigma1 < s
             ==> ~(Lb2(Cx s) = Cx(&0)) /\ ~(Lb2'(Cx s) = Cx(&0)) /\
                 Lb1(Cx s) =
                 Lb2(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. b n / Cx(&n) cpow Cx s)) /\
                 Lb1'(Cx s) =
                 Lb2'(Cx s) *
                 (Cx(sqrt(&Mb)) cpow Cx s * G(Cx s) *
                  infsum (from 1) (\n. cnj(b n) / Cx(&n) cpow Cx s))) /\
        (!s. La1(Cx(&1) - s) = wa * La1' s) /\
        (!s. La2(Cx(&1) - s) = La2' s) /\
        (!s. Lb1(Cx(&1) - s) = wb * Lb1' s) /\
        (!s. Lb2(Cx(&1) - s) = Lb2' s)
        ==> Ma1 = Mb * Ma2 /\ !p. p IN S ==> P p = Q p`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "le" (MATCH_MP DS_CARD2_LEVEL_EULER_EQ th)
      THEN
      STRIP_ASSUME_TAC th) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DS_NUM_EQ_OF_INDEX_ON THEN EXISTS_TAC `S:num->bool` THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
       [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `(divides):num->num->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `Ma1 * Ma2 * Mb = Ma1 * Mb * (Ma2:num)` SUBST1_TAC THENL
         [REWRITE_TAC[MULT_AC]; ASM_REWRITE_TAC[]];
        X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `prime p` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[INDEX_MUL] THEN
        REMOVE_THEN "le" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
        INT_ARITH_TAC];
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      REMOVE_THEN "le" (MP_TAC o SPEC `p:num`) THEN ASM_SIMP_TAC[]]);;
