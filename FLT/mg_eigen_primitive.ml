(* ========================================================================= *)
(* The primitive form under an eigenform on Gamma_1(N): newforms are         *)
(* primitive forms, and every normalized eigenform with character has the    *)
(* eigenvalues of a primitive form of a level dividing N.                    *)
(*                                                                           *)
(* Two developments of classical modular forms meet here, as in FLT/         *)
(* mg_tie_newform.ml: the primitive forms gamma1_primitive_form M k chi g of *)
(* FLT/mf_primitiveform.ml (a normalized eigenform with character chi        *)
(* whose system of eigenvalues occurs at no proper divisor of the level) and *)
(* the newforms hecke_newforms k M of Modular/newforms.ml. That file proves  *)
(* "primitive implies newform"; this one proves the converse, the resulting  *)
(* equivalence and the existence. Below, T_m is hecke_operator_level n m k,  *)
(* a_m(f) is qcoefficient (&1) f m, and equations between functions hold on  *)
(* the upper half-plane.                                                     *)
(*                                                                           *)
(*   HECKE_OPERATOR_LEVEL_PRIME_EIGENFUNCTION_QCOEFFICIENT: a form f with    *)
(*     character c whose coefficients satisfy a_(p l) + c(p) p^(k-1)         *)
(*     a_(l/p) = lam a_l for all l (the middle term only when p divides l)   *)
(*     has T_p f = lam f (the two sides have the same q-coefficients).       *)
(*   HECKE_NEWFORMS_GAMMA1_PRIMITIVE_FORM: a newform g of level M, weight    *)
(*     k >= 1 and character chi is a primitive form. (It is a normalized     *)
(*     eigenform by definition. If a form h of a level L dividing M had its  *)
(*     eigenvalues at almost all primes, h would have them at all indices    *)
(*     prime to some d, so would a newform of a level dividing L, and by     *)
(*     strong multiplicity one that level would be M: L = M.)                *)
(*   GAMMA1_PRIMITIVE_FORM_EQ_HECKE_NEWFORMS: for M > 0, k >= 1 and a        *)
(*     character chi mod M, the primitive forms of level M, weight k and     *)
(*     character chi are exactly the newforms of level M and weight k that   *)
(*     have the character chi.                                               *)
(*   GAMMA1_EIGENFORM_WITH_PRIMITIVE_FORM: a normalized eigenform f of level *)
(*     N, weight k >= 1 and character chi has a primitive form g of a level  *)
(*     M dividing N with a character that agrees with chi prime to N, with   *)
(*     a_m(g) = a_m(f) for m prime to N, and with a_q(g) = a_q(f) at every   *)
(*     prime q that divides M and whose square does not divide N. (g is the  *)
(*     newform under f; the last clause is the eigenvalue of U_q on a common *)
(*     eigenvector of a higher level.)                                       *)
(*                                                                           *)
(* The first theorem is stated in the notions of Modular/ alone. No new      *)
(* definitions. The text is read under prioritize_num, prioritize_real,      *)
(* prioritize_complex with type_invention_error on; the interface and the    *)
(* flag are restored at the end.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

let mg_eigen_primitive_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_newform.ml";;

let mg_eigen_primitive_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An eigenfunction of T_p from the relation between the q-coefficients.     *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_PRIME_EIGENFUNCTION_QCOEFFICIENT = prove
 (`!n p k c f lam.
        ~(n = 0) /\ dirichlet_character n c /\ prime p /\
        f IN modular_forms_character k n c /\
        (!l. qcoefficient (&1) f (p * l) +
             (if p divides l
              then c p * complex_zpow (Cx(&p)) (k - &1) *
                   qcoefficient (&1) f (l DIV p)
              else Cx(&0)) =
             lam * qcoefficient (&1) f l)
        ==> !z. z IN upper_halfplane
                ==> hecke_operator_level n p k f z = lam * f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_operator_level n p k f IN
    modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `lam:complex`; `f:complex->complex`]
   MODULAR_FORMS_CMUL) THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `lam:complex`; `f:complex->complex`]
   QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  ABBREV_TAC `f2 = \z. lam * (f:complex->complex) z` THEN
  DISCH_THEN(LABEL_TAC "q2") THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `hecke_operator_level n p k f`;
    `f2:complex->complex`] MODULAR_FORMS_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`;
    `\z. hecke_operator_level n p k f z - (f2:complex->complex) z`]
   MODULAR_FORMS_EQ_0) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  SUBGOAL_THEN
   `!l. qcoefficient (&1)
          (\z. hecke_operator_level n p k f z - (f2:complex->complex) z) l =
        Cx(&0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `l:num` THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `hecke_operator_level n p k f`;
      `f2:complex->complex`; `l:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `p:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
      `l:num`] QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "f2" THEN REWRITE_TAC[COMPLEX_SUB_0]);;

(* ========================================================================= *)
(* Newforms are primitive forms.                                             *)
(* ========================================================================= *)

let HECKE_NEWFORMS_GAMMA1_PRIMITIVE_FORM = prove
 (`!M k (chi:num->complex) (g:complex->complex).
        ~(M = 0) /\ 1 <= k /\ dirichlet_character M chi /\
        g IN hecke_newforms (&k) M /\ g IN cusp_forms_character (&k) M chi
        ==> gamma1_primitive_form M k chi g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma1_primitive_form] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MF_BRIDGE_GAMMA1_EIGENFORM_WITH] THEN
    UNDISCH_TAC `g IN hecke_newforms (&k) M` THEN
    REWRITE_TAC[IN_HECKE_NEWFORMS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXISTS_TAC `qcoefficient (&1) g n` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `L:num` THEN STRIP_TAC THEN
  REWRITE_TAC[gamma1_eigenpacket_occurs_at] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi2:num->complex`
   (X_CHOOSE_THEN `h:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `sp:num->bool`
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")))))))) THEN
  SUBGOAL_THEN `~(L = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `h IN cusp_forms_character (&k) L chi2` ASSUME_TAC THENL
   [UNDISCH_TAC `gamma1_has_nebentypus L k chi2 h` THEN
    ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR; cusp_form_char];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!z. z IN upper_halfplane ==> (h:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
    `~(!z. z IN upper_halfplane ==> (h:complex->complex) z = Cx(&0))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. n`; `sp:num->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bd:num`) THEN
  SUBGOAL_THEN `!p. prime p /\ ~(p divides FACT bd) ==> ~(p IN sp)`
  (LABEL_TAC "out") THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(p divides FACT bd)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_FACT THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `h IN modular_forms_character (&k) L chi2 /\
                h IN cusp_forms (&k) (congruence_subgroup_1 L) /\
                h IN modular_forms (&k) (congruence_subgroup_1 L)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    REWRITE_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `chi2:num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p z. prime p /\ ~(p divides FACT bd) /\ z IN upper_halfplane
          ==> hecke_operator_level L p (&k) h z =
              qcoefficient (&1) g p * h z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL
     [`L:num`; `p:num`; `&k:int`; `chi2:num->complex`; `h:complex->complex`;
      `qcoefficient (&1) g p`]
     HECKE_OPERATOR_LEVEL_PRIME_EIGENFUNCTION_QCOEFFICIENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN
      USE_THEN "rel" (MP_TAC o SPEC `p:num`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "out" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT2) THEN
      SUBGOAL_THEN
       `complex_zpow (Cx(&p)) (&k - &1) = Cx(&p) pow (k - 1)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[INT_OF_NUM_SUB; COMPLEX_ZPOW_NUM]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p z. prime p /\ ~(p divides FACT bd) /\ z IN upper_halfplane
          ==> diamond_operator L (&k) p h z = chi p * h z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "out" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    MP_TAC(SPECL [`&k:int`; `L:num`; `chi2:num->complex`; `h:complex->complex`]
      CUSP_FORMS_CHARACTER_DIAMOND_OPERATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(last(CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `M:num`; `&k:int`; `FACT bd`; `g:complex->complex`;
    `chi:num->complex`; `h:complex->complex`]
   HECKE_OPERATOR_LEVEL_EIGENFUNCTION_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`L:num`; `&k:int`; `FACT bd`; `chi2:num->complex`; `h:complex->complex`;
    `qcoefficient (&1) (g:complex->complex)`]
   CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[FACT_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `c':num->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
           (LABEL_TAC "cf") (K ALL_TAC)))))))))) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`&k:int`; `M:num`; `l:num`; `FACT bd * L`; `g:complex->complex`;
    `f:complex->complex`] HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; FACT_NZ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM o CONJUNCT1) THEN
  UNDISCH_TAC `~(L:num = M)` THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[GSYM DIVIDES_ANTISYM]);;

(* ========================================================================= *)
(* The primitive form under an eigenform.                                    *)
(* ========================================================================= *)

let GAMMA1_EIGENFORM_WITH_PRIMITIVE_FORM = prove
 (`!N k (chi:num->complex) (f:complex->complex).
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        gamma1_eigenform_with N k chi f
        ==> ?M chi' g.
              M divides N /\ dirichlet_character M chi' /\
              gamma1_primitive_form M k chi' g /\
              (!j. coprime(j,N) ==> chi' j = chi j) /\
              (!m. ~(m = 0) /\ coprime(m,N)
                   ==> qcoefficient (&1) g m = qcoefficient (&1) f m) /\
              (!q. prime q /\ q divides M /\ ~(q EXP 2 divides N)
                   ==> qcoefficient (&1) g q = qcoefficient (&1) f q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[MF_BRIDGE_GAMMA1_EIGENFORM_WITH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "eig"))) THEN
  SUBGOAL_THEN `f IN cusp_forms (&k) (congruence_subgroup_1 N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `chi:num->complex` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms (&k) (congruence_subgroup_1 N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `qcoefficient (&1) f 1 = Cx(&1)` THEN
    SUBGOAL_THEN
     `qcoefficient (&1) f = qcoefficient (&1) (\z:complex. Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; ARITH_EQ; CX_INJ] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m z. ~(m = 0) /\ coprime(m,1) /\ z IN upper_halfplane
          ==> hecke_operator_level N m (&k) f z =
              qcoefficient (&1) f m * f z`
  (LABEL_TAC "all") THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    REMOVE_THEN "eig" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    MP_TAC(SPECL
     [`N:num`; `m:num`; `&k:int`; `f:complex->complex`; `a:complex`]
     HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:num`; `&k:int`; `1`; `chi:num->complex`; `f:complex->complex`;
    `qcoefficient (&1) (f:complex->complex)`]
   CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `c':num->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "chr") (CONJUNCTS_THEN2
           (LABEL_TAC "cf") (K ALL_TAC)))))))))) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`l:num`; `c':num->complex`; `g:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_NEWFORMS_GAMMA1_PRIMITIVE_FORM THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "chr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HECKE_NEWFORMS_PRIME_DIVIDES_EIGENVALUE THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `l:num`; `&k:int`; `N:num`; `c':num->complex`;
    `f:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ coprime(p:num,N)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    USE_THEN "cf" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "all" MATCH_MP_TAC THEN ASM_REWRITE_TAC[COPRIME_1];
    MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(p:num,N)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    USE_THEN "chr" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(SPECL
     [`&k:int`; `N:num`; `chi:num->complex`; `f:complex->complex`]
     CUSP_FORMS_CHARACTER_DIAMOND_OPERATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(last(CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "all" MATCH_MP_TAC THEN ASM_REWRITE_TAC[COPRIME_1] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_eigen_primitive_saved_interface;;
type_invention_error := mg_eigen_primitive_saved_tie;;
