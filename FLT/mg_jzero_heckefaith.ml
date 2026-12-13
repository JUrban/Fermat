(* ========================================================================= *)
(* The Hecke algebra of the cusp forms of weight 2 on Gamma_0(N) acts        *)
(* faithfully on J_0(N): an element of hecke_alg that kills J_0(N) is 0 in   *)
(* the Hecke algebra of the cusp forms.                                      *)
(*                                                                           *)
(* hecke_alg is the polynomial ring over the integers in the variables X_l,  *)
(* l prime; it acts on J_0(N) = jzero k h N by hecke_module_bar (k an        *)
(* algebraically closed field that is algebraic over the rationals);         *)
(* gamma0_hecke_proj N sends X_l to the operator T_l (l not dividing N) or   *)
(* U_l (l dividing N) on the cusp forms of weight 2 of Gamma_0(N).           *)
(*                                                                           *)
(*   GAMMA0_HECKE_PROJ_EQ_ZERO_OF_KILLS_JZERO: if t in hecke_alg acts as     *)
(*     the identity map on every class of J_0(N), then gamma0_hecke_proj N t *)
(*     is the zero of gamma0_hecke_algebra N {}.                             *)
(*                                                                           *)
(* It is the converse of the theorem that the relations of the cusp forms    *)
(* hold on J_0(N) (FLT/mg_jzero_heckehom.ml). The proof goes through         *)
(* J_1(N). Let ds be the residues d < N prime to N with 2 d <= N, T1 the     *)
(* image of t in hecke_alg_one (the variable of l to the Hecke generator at  *)
(* l) and u = T1 * (the sum of the diamond generators of ds).                *)
(* 1. u kills J_1(N) (JZERO_KILLER_KILLS_JONE_HALF_DIAMOND_SUM): the conorm  *)
(*    c and the norm n of the classes along X_1(N) -> X_0(N) satisfy         *)
(*    c o n = the sum of the diamond operators of ds, and c carries the      *)
(*    action of t to that of T1 (FLT/mg_jzero_descent_geo.ml,                *)
(*    FLT/mg_jzero_descent.ml): u y = T1 (c (n y)) = c (t (n y)) = 1.        *)
(* 2. An element of hecke_alg_one that kills J_1(N) has the integer matrix   *)
(*    N = 0 on the period lattice of the complex curve and the matrix        *)
(*    Sm = 0 on a basis of the cusp forms of Gamma_1(N): the last clause of  *)
(*    X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE_FAITHFUL, which is the theorem *)
(*    X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE of FLT/mg_tie_matrices.ml      *)
(*    with that clause more (the witnesses are bound by one existential      *)
(*    quantifier, so the proof is repeated). The points (1/m) e_x of the     *)
(*    torus have finite order, so they are classes over k; the element acts  *)
(*    on them by its integer matrix, so every entry of the matrix divided by *)
(*    m is an integer, for every m; the rows of the lattice span.            *)
(* 3. A cusp form g of Gamma_0(N) is fixed by the diamond operators, so on   *)
(*    its coordinates v the matrix of u is CARD ds times that of T1, which   *)
(*    is the matrix of gamma0_hecke_proj N t g                               *)
(*    (GAMMA0_HECKE_PROJ_MATRICES of FLT/mg_jzero_heckerel.ml).              *)
(*                                                                           *)
(* General lemmas: INTEGER_ALL_FRACTIONS_EQ_0.                               *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_jzero_heckefaith_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_descent.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_heckerel.ml";;

let mg_jzero_heckefaith_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

new_type_abbrev("mghf_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mghf_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mghf_om",`:(mghf_lc->mghf_lc)->bool`);;

(* ========================================================================= *)
(* A real number all of whose fractions a / m, m a natural number other      *)
(* than 0, are integers is 0.                                                *)
(* ========================================================================= *)

let INTEGER_ALL_FRACTIONS_EQ_0 = prove
 (`!a:real. (!m:num. ~(m = 0) ==> integer(inv(&m) * a)) ==> a = &0`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `a:real = &0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `abs(a:real)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC q`) THEN REWRITE_TAC[NOT_SUC] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `inv(&(SUC q)) * a:real` REAL_ABS_INTEGER_LEMMA) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; REAL_INV_EQ_0; REAL_OF_NUM_EQ; NOT_SUC;
                  REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_NOT_LE] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  SIMP_TAC[REAL_LT_LDIV_EQ; REAL_OF_NUM_LT; LT_0] THEN
  REWRITE_TAC[REAL_MUL_LID; GSYM REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The matrices of the Hecke algebra of X_1(M) on the cusp forms and the     *)
(* lattice behind them (X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE of           *)
(* FLT/mg_tie_matrices.ml, its proof repeated), with one clause more:        *)
(* an element that kills J_1(M) over k has the integer matrix N = 0 and the  *)
(* matrix Sm = 0.                                                            *)
(* ========================================================================= *)

let X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE_FAITHFUL = prove
 (`!(k:B ring) (h:real->B) M.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
        hecke_diamond_inputs_all k h M
        ==> ?n (fj:num->complex->complex)
              (Sm:(((num+num)->num)->int)->num->num->complex)
              (lb:num->num->complex)
              (N:(((num+num)->num)->int)->num->num->int).
             (!j. j < n
                  ==> fj j IN cusp_forms (&2) (congruence_subgroup_1 M)) /\
             (!v. (!z. z IN upper_halfplane
                       ==> vsum {j | j < n} (\j. v j * fj j z) = Cx(&0))
                  ==> !j. j < n ==> v j = Cx(&0)) /\
             (!f. f IN cusp_forms (&2) (congruence_subgroup_1 M)
                  ==> ?v. !z. z IN upper_halfplane
                              ==> f z = vsum {j | j < n} (\j. v j * fj j z)) /\
             (!a i j. i < n /\ j < n
                      ==> Sm (poly_const integer_ring a) i j =
                          if i = j then Cx(real_of_int a) else Cx(&0)) /\
             (!t t' i j.
                 t IN ring_carrier hecke_alg_one /\
                 t' IN ring_carrier hecke_alg_one /\ i < n /\ j < n
                 ==> Sm (ring_add hecke_alg_one t t') i j =
                     Sm t i j + Sm t' i j) /\
             (!t t' i j.
                 t IN ring_carrier hecke_alg_one /\
                 t' IN ring_carrier hecke_alg_one /\ i < n /\ j < n
                 ==> Sm (ring_mul hecke_alg_one t t') i j =
                     vsum {a | a < n} (\a. Sm t i a * Sm t' a j)) /\
             (!l j z. prime l /\ j < n /\ z IN upper_halfplane
                      ==> hecke_operator_level M l (&2) (fj j) z =
                          vsum {i | i < n}
                               (\i. Sm (hecke_gen_one l) i j * fj i z)) /\
             (!d j z. coprime(d,M) /\ j < n /\ z IN upper_halfplane
                      ==> diamond_operator M (&2) d (fj j) z =
                          vsum {i | i < n}
                               (\i. Sm (diamond_gen d) i j * fj i z)) /\
             (!t. t IN ring_carrier hecke_alg_one /\
                  (!i j. i < n /\ j < n ==> Sm t i j = Cx(&0))
                  ==> !x. x IN group_carrier (jone k h M)
                          ==> hecke_module_one_bar k h M t x =
                              group_id (jone k h M)) /\
             (!t. t IN ring_carrier hecke_alg_one /\
                  (!x y. x < 2 * n /\ y < 2 * n ==> N t x y = &0)
                  ==> !x. x IN group_carrier (jone k h M)
                          ==> hecke_module_one_bar k h M t x =
                              group_id (jone k h M)) /\
             (!r:num->real.
                 (!i. i < n
                      ==> vsum {x | x < 2 * n} (\x. Cx(r x) * lb x i) =
                          Cx(&0))
                 ==> !x. x < 2 * n ==> r x = &0) /\
             (!t x j. t IN ring_carrier hecke_alg_one /\ x < 2 * n /\ j < n
                      ==> vsum {a | a < n} (\a. lb x a * Sm t a j) =
                          vsum {y | y < 2 * n}
                               (\y. Cx(real_of_int(N t x y)) * lb y j)) /\
             (!u:num->complex.
                 ?r:num->real.
                     !i. i < n
                         ==> u i = vsum {x | x < 2 * n}
                                        (\x. Cx(r x) * lb x i)) /\
             (!t. t IN ring_carrier hecke_alg_one /\
                  (!x. x IN group_carrier (jone k h M)
                       ==> hecke_module_one_bar k h M t x =
                           group_id (jone k h M))
                  ==> (!x y. x < 2 * n /\ y < 2 * n ==> N t x y = &0) /\
                      (!i j. i < n /\ j < n ==> Sm t i j = Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dinp" o CONJUNCT2 o
      GEN_REWRITE_RULE I [hecke_diamond_inputs_all])))) THEN
  MP_TAC(ISPECL
   [`rational_field`; `k:B ring`; `complex_ring`; `h:real->B`; `Cx`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->complex` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_REAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->mghf_om`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))) THEN
  MP_TAC(ISPECL [`M:num`; `n:num`; `b:num->mghf_om`]
    JONE_COMPLEX_HECKE_REAL_TORUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lb:num->num->complex`
   (X_CHOOSE_THEN `ee:(num->real)->(mghf_lc->bool)frag->bool`
   (X_CHOOSE_THEN `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `N:(((num+num)->num)->int)->num->num->int`
   (CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2 (LABEL_TAC "t2")
   (CONJUNCTS_THEN2 (LABEL_TAC "t3") (CONJUNCTS_THEN2 (LABEL_TAC "t4")
   (CONJUNCTS_THEN2 (LABEL_TAC "t5") (CONJUNCTS_THEN2 (LABEL_TAC "t6")
   (CONJUNCTS_THEN2 (LABEL_TAC "t7") (CONJUNCTS_THEN2 (LABEL_TAC "t8")
   (CONJUNCTS_THEN2 (LABEL_TAC "t9") (CONJUNCTS_THEN2 (LABEL_TAC "t10")
   (CONJUNCTS_THEN2 (LABEL_TAC "t11") (CONJUNCTS_THEN2 (LABEL_TAC "t12")
   (LABEL_TAC "t13"))))))))))))))))) THEN
  MP_TAC(SPECL [`M:num`; `n:num`; `b:num->mghf_om`]
    REGULAR_DIFFERENTIALS_X1_COMPLEX_BASIS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "breg" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?fj. !j. j < n
             ==> cusp_form 2 (congruence_subgroup_1 M) (fj j) /\
                 modular_diff_qexp complex_ring
                   (x1_function_field_bar complex_ring Cx M)
                   ((b:num->mghf_om) j) =
                 laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) ((fj:num->complex->complex) j)
                                      (m one))`
  (X_CHOOSE_THEN `fj:num->complex->complex` (LABEL_TAC "fj")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_CUSP_FORMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    USE_THEN "breg" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (b:num->mghf_om) i IN
            curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring) /\
            cusp_form 2 (congruence_subgroup_1 M)
                ((fj:num->complex->complex) i) /\
            modular_diff_qexp complex_ring
              (x1_function_field_bar complex_ring Cx M) (b i) =
            laurent_embed complex_ring
              (\m:1->num. qcoefficient (&1) (fj i) (m one))`
  (LABEL_TAC "fam") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "breg" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "fj" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `io:((mghf_lb->bool)frag->bool)->(mghf_lc->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "iohom") (CONJUNCTS_THEN2 (LABEL_TAC "ioinj")
     (CONJUNCTS_THEN2 (LABEL_TAC "iotor") (LABEL_TAC "ioeq"))))) THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    JONE_HECKE_MODULE_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hmhom" o last o CONJUNCTS) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `fj:num->complex->complex`;
    `Sm:(((num+num)->num)->int)->num->num->complex`;
    `lb:num->num->complex`;
    `N:(((num+num)->num)->int)->num->num->int`] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg_one /\
        (!x y. x < 2 * n /\ y < 2 * n
               ==> (N:(((num+num)->num)->int)->num->num->int) t x y = &0)
        ==> !x. x IN group_carrier (jone (k:B ring) h M)
                ==> hecke_module_one_bar k h M t x = group_id (jone k h M)`
  (LABEL_TAC "f5p") THENL
   [X_GEN_TAC `t:((num+num)->num)->int` THEN STRIP_TAC THEN
    X_GEN_TAC `x:(mghf_lb->bool)frag->bool` THEN DISCH_TAC THEN
    USE_THEN "iohom"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    USE_THEN "hmhom" (MP_TAC o SPEC `t:((num+num)->num)->int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(mghf_lb->bool)frag->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "ioinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "ioeq" (MP_TAC o SPECL
     [`t:((num+num)->num)->int`; `x:(mghf_lb->bool)frag->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(io:((mghf_lb->bool)frag->bool)->(mghf_lc->bool)frag->bool) x IN
      group_carrier (jone complex_ring Cx M)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "IMAGE")) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "t6" (MP_TAC o SPEC
     `(io:((mghf_lb->bool)frag->bool)->(mghf_lc->bool)frag->bool) x`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `r:num->real` SUBST1_TAC)] THEN
    USE_THEN "t7" (MP_TAC o SPECL
     [`t:((num+num)->num)->int`; `r:num->real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "t5" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[INTEGER_CLOSED] `x = &0 ==> integer x`) THEN
    MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x':num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[int_of_num_th; REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg_one /\
        (!x. x IN group_carrier (jone (k:B ring) h M)
             ==> hecke_module_one_bar k h M t x = group_id (jone k h M))
        ==> (!x y. x < 2 * n /\ y < 2 * n
                   ==> (N:(((num+num)->num)->int)->num->num->int) t x y =
                       &0) /\
            (!i j. i < n /\ j < n
                   ==> (Sm:(((num+num)->num)->int)->num->num->complex)
                         t i j = Cx(&0))`
  (LABEL_TAC "f6p") THENL
   [X_GEN_TAC `t:((num+num)->num)->int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kil")) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x0:num`; `y0:num`] THEN STRIP_TAC THEN
      REWRITE_TAC[int_eq; int_of_num_th] THEN
      MATCH_MP_TAC INTEGER_ALL_FRACTIONS_EQ_0 THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      ABBREV_TAC `r = \j:num. if x0 = j then inv(&m:real) else &0` THEN
      SUBGOAL_THEN
       `!q. (ee:(num->real)->(mghf_lc->bool)frag->bool)
              (\j. &q * (r:num->real) j) =
            group_pow (jone complex_ring Cx M) (ee r) q`
      (LABEL_TAC "pw") THENL
       [INDUCT_TAC THENL
         [REWRITE_TAC[group_pow; REAL_MUL_LZERO] THEN
          USE_THEN "t5" (fun th -> REWRITE_TAC[th]) THEN
          REWRITE_TAC[INTEGER_CLOSED];
          REWRITE_TAC[group_pow] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
          USE_THEN "t4" (fun th -> REWRITE_TAC[GSYM th]) THEN
          AP_TERM_TAC THEN
          REWRITE_TAC[FUN_EQ_THM; GSYM REAL_OF_NUM_SUC] THEN
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_pow (jone complex_ring Cx M)
          ((ee:(num->real)->(mghf_lc->bool)frag->bool) r) m =
        group_id (jone complex_ring Cx M)`
      ASSUME_TAC THENL
       [USE_THEN "pw" (fun th -> REWRITE_TAC[GSYM th]) THEN
        USE_THEN "t5" (fun th -> REWRITE_TAC[th]) THEN
        EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_MUL_RINV; REAL_OF_NUM_EQ; REAL_MUL_RZERO;
                     INTEGER_CLOSED];
        ALL_TAC] THEN
      REMOVE_THEN "iotor" (MP_TAC o SPECL
       [`(ee:(num->real)->(mghf_lc->bool)frag->bool) r`; `m:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(mghf_lb->bool)frag->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iox"))) THEN
      REMOVE_THEN "ioeq" (MP_TAC o SPECL
       [`t:((num+num)->num)->int`; `x:(mghf_lb->bool)frag->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "kil" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "iox" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "t7" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "iohom" (fun th -> REWRITE_TAC
       [CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [group_homomorphism] th))])
      THEN DISCH_THEN(MP_TAC o SYM) THEN
      USE_THEN "t5" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPEC `y0:num`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "r" THEN
      REWRITE_TAC[prove
       (`!c (a:real) z. (if c then a else &0) * z =
                        if c then a * z else &0`,
        REPEAT GEN_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[REAL_MUL_LZERO])] THEN
      REWRITE_TAC[SUM_DELTA_INDEX; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "nz") THEN
      MAP_EVERY X_GEN_TAC [`i0:num`; `j0:num`] THEN STRIP_TAC THEN
      USE_THEN "t1" (MP_TAC o SPEC
       `\a:num. if a = i0 then Cx(&1) else Cx(&0)`) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num->real` (LABEL_TAC "ur")) THEN
      TRANS_TAC EQ_TRANS
       `vsum {a | a < n}
          (\a. (if a = i0 then Cx(&1) else Cx(&0)) *
               (Sm:(((num+num)->num)->int)->num->num->complex) t a j0)` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`{a:num | a < n}`;
          `\a:num. (Sm:(((num+num)->num)->int)->num->num->complex) t a j0`;
          `i0:num`] VSUM_DELTA_COMPLEX_MUL) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `vsum {a | a < n}
          (\a. vsum {x | x < 2 * n}
                 (\x. Cx((r:num->real) x) * (lb:num->num->complex) x a) *
               (Sm:(((num+num)->num)->int)->num->num->complex) t a j0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        REMOVE_THEN "ur" (MP_TAC o SPEC `a:num`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`{x:num | x < 2 * n}`; `{a:num | a < n}`;
        `\x:num. Cx((r:num->real) x)`; `lb:num->num->complex`;
        `\a:num. (Sm:(((num+num)->num)->int)->num->num->complex) t a j0`]
       VSUM_ROW_MATRIX_ASSOC) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `x:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REMOVE_THEN "t8" (MP_TAC o SPECL
       [`t:((num+num)->num)->int`; `x:num`; `j0:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `vsum {y | y < 2 * n}
          (\y. Cx(real_of_int
                ((N:(((num+num)->num)->int)->num->num->int) t x y)) *
               (lb:num->num->complex) y j0) = Cx(&0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        X_GEN_TAC `y:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        REMOVE_THEN "nz" (MP_TAC o SPECL [`x:num`; `y:num`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
        REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1] THEN
  USE_THEN "fj" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    X_GEN_TAC `v:num->complex` THEN DISCH_THEN(LABEL_TAC "van") THEN
  MP_TAC(ISPECL
   [`M:num`; `n:num`; `b:num->mghf_om`; `v:num->complex`]
   REGULAR_DIFFERENTIALS_X1_COMPLEX_COEFF_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {a | a < n}
         (\a. (v:num->complex) a *
              qcoefficient (&1) ((fj:num->complex->complex) a) m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "fj" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[LAURENT_COEFF_EMBED_QCOEFF; INT_POS; NUM_OF_INT_OF_NUM] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `M:num`; `fj:num->complex->complex`; `v:num->complex`;
    `{a:num | a < n}`; `m:num`] QCOEFF_VSUM_CUSP_FORM_GAMMA1) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    USE_THEN "fj" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z:complex. Cx(&0)) m` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REWRITE_TAC[] THEN USE_THEN "van" ACCEPT_TAC;
    MP_TAC(ISPECL
     [`2`; `M:num`; `fj:num->complex->complex`; `v:num->complex`;
      `{}:num->bool`; `m:num`] QCOEFF_VSUM_CUSP_FORM_GAMMA1) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]];
    X_GEN_TAC `f:complex->complex` THEN
  REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1] THEN DISCH_TAC THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:complex->complex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `et:mghf_om` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(kahler_module
          (complex_ring,x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring))`;
    `\c y. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
              (laurent_const complex_ring c) y`;
    `curve_regular_differentials
      (complex_ring,x1_function_field_bar complex_ring Cx M)
      (laurent_const complex_ring)`;
    `b:num->mghf_om`; `{i:num | i < n}`; `et:mghf_om`]
   MODULE_BASIS_SUBMODULE_COORDINATES) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex` SUBST_ALL_TAC) THEN
  EXISTS_TAC `v:num->complex` THEN
  MP_TAC(ISPECL
   [`M:num`; `n:num`; `v:num->complex`; `b:num->mghf_om`;
    `fj:num->complex->complex`]
   X1_DIFF_QEXP_COMPLEX_GROUP_SUM_CUSP_FORMS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "fam" ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:complex->complex`;
    `\z. vsum {i | i < n}
          (\i. (v:num->complex) i * (fj:num->complex->complex) i z)`]
   LAURENT_EMBED_QCOEFF_EQ_IMP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`2`; `M:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORM_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fj" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    REWRITE_TAC[]];
    USE_THEN "t9" ACCEPT_TAC;
    USE_THEN "t10" ACCEPT_TAC;
    USE_THEN "t11" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`l:num`; `j:num`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `l:num`;
    `(b:num->mghf_om) j`; `(fj:num->complex->complex) j`; `n:num`;
    `\i:num. (Sm:(((num+num)->num)->int)->num->num->complex)
             (hecke_gen_one l) i j`;
    `b:num->mghf_om`; `fj:num->complex->complex`]
   X1_HECKE_CORRESPONDENCE_COMPLEX_CUSP_FORMS_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN USE_THEN "dinp" MATCH_MP_TAC THEN
      MP_TAC(SPECL [`l:num`; `M:num`] PRIME_COPRIME_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "t12" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`d:num`; `j:num`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `d:num`;
    `(b:num->mghf_om) j`; `(fj:num->complex->complex) j`; `n:num`;
    `\i:num. (Sm:(((num+num)->num)->int)->num->num->complex)
             (diamond_gen d) i j`;
    `b:num->mghf_om`; `fj:num->complex->complex`]
   X1_DIAMOND_CORRESPONDENCE_COMPLEX_CUSP_FORMS_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "dinp" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "t13" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `t:((num+num)->num)->int` THEN STRIP_TAC THEN
  USE_THEN "f5p" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
  USE_THEN "t2" (MP_TAC o SPEC
   `\y:num. real_of_int
             ((N:(((num+num)->num)->int)->num->num->int) t x y)`) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "t8" (MP_TAC o SPECL
     [`t:((num+num)->num)->int`; `x:num`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    DISCH_THEN(MP_TAC o SPEC `y:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_eq; int_of_num_th]];
    USE_THEN "f5p" ACCEPT_TAC;
    USE_THEN "t2" ACCEPT_TAC;
    USE_THEN "t8" ACCEPT_TAC;
    USE_THEN "t1" ACCEPT_TAC;
    USE_THEN "f6p" ACCEPT_TAC]);;

(* ========================================================================= *)
(* From J_0(N) up to J_1(N): if t in hecke_alg kills J_0(N), then the image  *)
(* of t in hecke_alg_one times the sum of the diamond generators of the      *)
(* residues d < N prime to N with 2 d <= N kills J_1(N). With the conorm c   *)
(* and the norm n of the classes: c o n is the sum of these diamond          *)
(* operators and c carries the action of t to that of its image.             *)
(* ========================================================================= *)

let JZERO_KILLER_KILLS_JONE_HALF_DIAMOND_SUM = prove
 (`!(k:B ring) (h:real->B) (N:num) (t:(num->num)->int).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
    t IN ring_carrier hecke_alg /\
    (!x. x IN group_carrier(jzero k h N)
         ==> hecke_module_bar k h N t x = group_id(jzero k h N))
    ==> !y. y IN group_carrier(jone k h N)
            ==> hecke_module_one_bar k h N
                  (ring_mul hecke_alg_one
                     (poly_extend (integer_ring,hecke_alg_one)
                        (ring_of_int hecke_alg_one) hecke_gen_one t)
                     (ring_sum hecke_alg_one
                        {d | d < N /\ coprime(d,N) /\ 2 * d <= N}
                        diamond_gen)) y =
                group_id(jone k h N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "kil"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:B ring) h N` ASSUME_TAC THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  MP_TAC POLY_EXTEND_HECKE_GEN_ONE THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lh") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JZERO_JONE_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`c = curve_pic0_conorm
          (k:B ring,modular_function_field_bar k h N,
           x1_function_field_bar k h N) (laurent_const k) I`;
    `nm = curve_pic0_norm
           (k:B ring,modular_function_field_bar k h N,
            x1_function_field_bar k h N) (laurent_const k) I`;
    `ds = {d | d < N /\ coprime(d,N) /\ 2 * d <= N}`;
    `P = poly_extend (integer_ring,hecke_alg_one)
          (ring_of_int hecke_alg_one) hecke_gen_one
          (t:(num->num)->int)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch") (CONJUNCTS_THEN2
   (LABEL_TAC "nh") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cn") (CONJUNCTS_THEN2
     (K ALL_TAC) (LABEL_TAC "ct"))))))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`;
    `c:((mghf_lb->bool)frag->bool)->(mghf_lb->bool)frag->bool`]
   JZERO_JONE_INTERTWINE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  SUBGOAL_THEN
   `(P:((num+num)->num)->int) IN ring_carrier hecke_alg_one /\
    FINITE(ds:num->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "P" THEN
      USE_THEN "lh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      EXPAND_TAC "ds" THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{d:num | d < N}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `y:(mghf_lb->bool)frag->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(nm:((mghf_lb->bool)frag->bool)->(mghf_lb->bool)frag->bool) y IN
    group_carrier (jzero (k:B ring) h N)`
  ASSUME_TAC THENL
   [USE_THEN "nh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_module_one_bar (k:B ring) h N
      (ring_sum hecke_alg_one ds diamond_gen) y =
    (c:((mghf_lb->bool)frag->bool)->(mghf_lb->bool)frag->bool)
      ((nm:((mghf_lb->bool)frag->bool)->(mghf_lb->bool)frag->bool) y)`
  ASSUME_TAC THENL
   [USE_THEN "cn" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`hecke_alg_one`; `jone (k:B ring) h N`;
      `hecke_module_one_bar (k:B ring) h N`; `ds:num->bool`; `diamond_gen`;
      `y:(mghf_lb->bool)frag->bool`] MODULE_RING_SUM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
      JONE_HECKE_MODULE_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(el 4 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "m1" (fun th -> MP_TAC(ISPECL
   [`P:((num+num)->num)->int`; `ring_sum hecke_alg_one ds diamond_gen`;
    `y:(mghf_lb->bool)frag->bool`] (MATCH_MP MODULE_MUL_SMUL th))) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ev" (MP_TAC o SPECL
   [`t:(num->num)->int`;
    `(nm:((mghf_lb->bool)frag->bool)->(mghf_lb->bool)frag->bool) y`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "kil" (MP_TAC o SPEC
   `(nm:((mghf_lb->bool)frag->bool)->(mghf_lb->bool)frag->bool) y`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ch" (fun th -> REWRITE_TAC
   [CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [group_homomorphism] th))]));;

(* ========================================================================= *)
(* The matrix of a diamond operator fixes the coordinates of a cusp form of  *)
(* Gamma_0(N): for functions fj that are independent on the upper            *)
(* half-plane and on which the diamond operators of level N act by the       *)
(* matrices Sm (diamond_gen d), a cusp form g of Gamma_0(N) with the         *)
(* coordinates v has v as a fixed vector of these matrices (g is invariant   *)
(* under Gamma_0(N), so the diamond operators fix it).                       *)
(* ========================================================================= *)

let DIAMOND_MATRIX_FIXES_GAMMA0_COORDINATES = prove
 (`!(N:num) (n:num) (fj:num->complex->complex)
    (Sm:(((num+num)->num)->int)->num->num->complex) (d:num)
    (g:complex->complex) (v:num->complex).
        (!v. (!z. z IN upper_halfplane
                  ==> vsum {j | j < n} (\j. v j * fj j z) = Cx(&0))
             ==> !j. j < n ==> v j = Cx(&0)) /\
        (!d j z. coprime(d,N) /\ j < n /\ z IN upper_halfplane
                 ==> diamond_operator N (&2) d (fj j) z =
                     vsum {i | i < n}
                          (\i. Sm (diamond_gen d) i j * fj i z)) /\
        coprime(d,N) /\
        g IN cusp_forms (&2) (congruence_subgroup_0 N) /\
        (!w. w IN upper_halfplane
             ==> g w = vsum {j | j < n} (\j. v j * fj j w))
        ==> !a. a < n
                ==> vsum {j | j < n} (\j. v j * Sm (diamond_gen d) a j) =
                    v a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c2") (CONJUNCTS_THEN2
   (LABEL_TAC "sd") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "g0") (LABEL_TAC "gv"))))) THEN
  REMOVE_THEN "c2" (MP_TAC o SPEC
   `\a:num. vsum {j | j < n}
              (\j. (v:num->complex) j *
                   (Sm:(((num+num)->num)->int)->num->num->complex)
                     (diamond_gen d) a j) - v a`) THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN REWRITE_TAC[COMPLEX_SUB_0] THEN
  TRANS_TAC EQ_TRANS `(g:complex->complex) z` THEN CONJ_TAC THENL
   [ALL_TAC; USE_THEN "gv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS `diamond_operator N (&2) d (g:complex->complex) z` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`N:num`; `&2:int`; `d:num`; `{j:num | j < n}`; `v:num->complex`;
      `fj:num->complex->complex`; `g:complex->complex`; `z:complex`]
     DIAMOND_OPERATOR_LINEAR_COMBINATION) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < n}
        (\j. (v:num->complex) j *
             vsum {a | a < n}
               (\a. (Sm:(((num+num)->num)->int)->num->num->complex)
                      (diamond_gen d) a j *
                    (fj:num->complex->complex) a z))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`{j:num | j < n}`; `{a:num | a < n}`; `v:num->complex`;
        `\(j:num) (a:num).
           (Sm:(((num+num)->num)->int)->num->num->complex)
             (diamond_gen d) a j`;
        `\a:num. (fj:num->complex->complex) a z`]
       VSUM_ROW_MATRIX_ASSOC) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "sd" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0 THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "g0" (MP_TAC o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* FAITHFULNESS: an element of hecke_alg that kills J_0(N) is 0 in the Hecke *)
(* algebra of the cusp forms of weight 2 on Gamma_0(N).                      *)
(* ========================================================================= *)

let GAMMA0_HECKE_PROJ_EQ_ZERO_OF_KILLS_JZERO = prove
 (`!(k:B ring) (h:real->B) (N:num) (t:(num->num)->int).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
    t IN ring_carrier hecke_alg /\
    (!x. x IN group_carrier(jzero k h N)
         ==> hecke_module_bar k h N t x = group_id(jzero k h N))
    ==> gamma0_hecke_proj N t = ring_0(gamma0_hecke_algebra N {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `{}:num->bool`; `gamma0_hecke_proj N t`]
    GAMMA0_HECKE_ALGEBRA_EQ_0) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM GAMMA0_HECKE_PROJ_IMAGE] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `t:(num->num)->int`]
    JZERO_KILLER_KILLS_JONE_HALF_DIAMOND_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ku") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JZERO_JONE_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE_FAITHFUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_DIAMOND_INPUTS_ALL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `fj:num->complex->complex`
   (X_CHOOSE_THEN `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `lb:num->num->complex`
   (X_CHOOSE_THEN `Nm:(((num+num)->num)->int)->num->num->int`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "c2")
   (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2 (LABEL_TAC "sc")
   (CONJUNCTS_THEN2 (LABEL_TAC "sa") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
   (CONJUNCTS_THEN2 (LABEL_TAC "sh") (CONJUNCTS_THEN2 (LABEL_TAC "sd")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "fa"))))))))))))))))))) THEN
  MAP_EVERY ABBREV_TAC
   [`P = poly_extend (integer_ring,hecke_alg_one)
          (ring_of_int hecke_alg_one) hecke_gen_one
          (t:(num->num)->int)`;
    `ds = {d | d < N /\ coprime(d,N) /\ 2 * d <= N}`;
    `dd = ring_sum hecke_alg_one ds diamond_gen`] THEN
  SUBGOAL_THEN
   `(P:((num+num)->num)->int) IN ring_carrier hecke_alg_one /\
    (dd:((num+num)->num)->int) IN ring_carrier hecke_alg_one /\
    FINITE(ds:num->bool) /\ (!d. d IN ds ==> coprime(d,N))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "dd"; "ds"] THEN
    REWRITE_TAC[POLY_EXTEND; RING_SUM; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d < N}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fa" (MP_TAC o SPEC `ring_mul hecke_alg_one P dd`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      USE_THEN "ku" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "su" o CONJUNCT2)] THEN
  MAP_EVERY X_GEN_TAC [`g:complex->complex`; `z:complex`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:complex->complex) IN cusp_forms (&2) (congruence_subgroup_0 N)`
  (LABEL_TAC "g0") THENL
   [ASM_REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA0]; ALL_TAC] THEN
  USE_THEN "c3" (MP_TAC o SPEC `g:complex->complex`) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`&2:int`; `N:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    USE_THEN "g0" ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `v:num->complex` (LABEL_TAC "gv"))] THEN
  MP_TAC(ISPECL
   [`N:num`; `n:num`; `fj:num->complex->complex`;
    `Sm:(((num+num)->num)->int)->num->num->complex`]
   GAMMA0_HECKE_PROJ_MATRICES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:(num->num)->int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`g:complex->complex`; `v:num->complex`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
  SUBGOAL_THEN
   `!a. a < n
        ==> vsum {j | j < n}
              (\j. (Sm:(((num+num)->num)->int)->num->num->complex) dd a j *
                   (v:num->complex) j) =
            Cx(&(CARD(ds:num->bool))) * v a`
  (LABEL_TAC "k1") THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (ds:num->bool)
        (\d. vsum {j | j < n}
               (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
                      (diamond_gen d) a j * (v:num->complex) j))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o rhs o snd) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`n:num`; `Sm:(((num+num)->num)->int)->num->num->complex`;
        `diamond_gen`; `a:num`; `j:num`] HECKE_MATRICES_RING_SUM) THEN
      ASM_REWRITE_TAC[HECKE_ALG_ONE_GENERATORS] THEN
      DISCH_THEN(MP_TAC o SPEC `ds:num->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum (ds:num->bool) (\d:num. (v:num->complex) a)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `vsum {j | j < n}
          (\j. (v:num->complex) j *
               (Sm:(((num+num)->num)->int)->num->num->complex)
                 (diamond_gen d) a j)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
        MP_TAC(ISPECL
         [`N:num`; `n:num`; `fj:num->complex->complex`;
          `Sm:(((num+num)->num)->int)->num->num->complex`; `d:num`;
          `g:complex->complex`; `v:num->complex`]
         DIAMOND_MATRIX_FIXES_GAMMA0_COORDINATES) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[];
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&(CARD(ds:num->bool))) *
    vsum {j | j < n}
      (\j. (Sm:(((num+num)->num)->int)->num->num->complex) P i j *
           (v:num->complex) j) = Cx(&0)`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `vsum {j | j < n}
      (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
             (ring_mul hecke_alg_one P dd) i j * (v:num->complex) j)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "su" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `vsum {j | j < n}
      (\j. vsum {a | a < n}
             (\a. (Sm:(((num+num)->num)->int)->num->num->complex) P i a *
                  Sm dd a j) * (v:num->complex) j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{a:num | a < n}`; `{j:num | j < n}`;
    `\a:num. (Sm:(((num+num)->num)->int)->num->num->complex) P i a`;
    `\(a:num) (j:num).
       (Sm:(((num+num)->num)->int)->num->num->complex) dd a j`;
    `v:num->complex`] VSUM_ROW_MATRIX_ASSOC) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `vsum {a | a < n}
      (\a. Cx(&(CARD(ds:num->bool))) *
           ((Sm:(((num+num)->num)->int)->num->num->complex) P i a *
            (v:num->complex) a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "k1" (fun th -> ASM_SIMP_TAC[th]) THEN
    CONV_TAC COMPLEX_RING;
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations are removed and the interface is restored.         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mghf_lb";;
remove_type_abbrev "mghf_lc";;
remove_type_abbrev "mghf_om";;
the_interface := mg_jzero_heckefaith_saved_interface;;
type_invention_error := mg_jzero_heckefaith_saved_tie;;
