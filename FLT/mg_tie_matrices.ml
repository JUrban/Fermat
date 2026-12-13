(* ========================================================================= *)
(* The matrices of the Hecke algebra of X_1(M) on the cusp forms of          *)
(* weight 2, and the lattice behind them.                                    *)
(*                                                                           *)
(*   X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE: for an algebraically closed    *)
(*     field k algebraic over Q and M <> 0 (with the facts on the Hecke      *)
(*     and diamond correspondences over k) there are n, cusp forms fj j      *)
(*     (j < n) of weight 2 on Gamma_1(M), complex matrices Sm t and          *)
(*     integer matrices N t for t in the Hecke algebra, and 2 n rows lb x    *)
(*     in C^n with:                                                          *)
(*     - the fj j are independent and span the cusp forms;                   *)
(*     - Sm is a representation: constants, sums, products;                  *)
(*     - T_l (fj j) = sum_i Sm (T_l) i j * fj i for every prime l, and       *)
(*       <d> (fj j) = sum_i Sm (<d>) i j * fj i for d coprime to M, with     *)
(*       the Hecke and diamond operators of Modular/;                        *)
(*     - an element t with Sm t = 0, or with N t = 0, is 0 on J_1(M) over    *)
(*       k;                                                                  *)
(*     - the rows lb x are independent over the reals and span C^n over      *)
(*       the reals, and lb x * Sm t = sum_y N t x y * lb y.                  *)
(*                                                                           *)
(* The fj j are the cusp forms with the q-expansions of a basis of the       *)
(* regular differentials over C; Sm, N and lb are those of the complex       *)
(* torus of J_1(M) (FLT/mg_lat_module.ml); the passage to k is the           *)
(* comparison of FLT/mg_lat_compare.ml. No new definitions.                  *)
(* ========================================================================= *)
let mg_tie_matrices_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_heckecusp.ml";;

let mg_tie_matrices_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

new_type_abbrev("mgth_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgth_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgth_om",`:(mgth_lc->mgth_lc)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The matrices and the lattice.                                             *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE = prove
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
                                        (\x. Cx(r x) * lb x i))`,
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
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->mgth_om`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))) THEN
  MP_TAC(ISPECL [`M:num`; `n:num`; `b:num->mgth_om`]
    JONE_COMPLEX_HECKE_REAL_TORUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lb:num->num->complex`
   (X_CHOOSE_THEN `ee:(num->real)->(mgth_lc->bool)frag->bool`
   (X_CHOOSE_THEN `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `N:(((num+num)->num)->int)->num->num->int`
   (CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2 (LABEL_TAC "t2")
   (CONJUNCTS_THEN2 (LABEL_TAC "t3") (CONJUNCTS_THEN2 (LABEL_TAC "t4")
   (CONJUNCTS_THEN2 (LABEL_TAC "t5") (CONJUNCTS_THEN2 (LABEL_TAC "t6")
   (CONJUNCTS_THEN2 (LABEL_TAC "t7") (CONJUNCTS_THEN2 (LABEL_TAC "t8")
   (CONJUNCTS_THEN2 (LABEL_TAC "t9") (CONJUNCTS_THEN2 (LABEL_TAC "t10")
   (CONJUNCTS_THEN2 (LABEL_TAC "t11") (CONJUNCTS_THEN2 (LABEL_TAC "t12")
   (LABEL_TAC "t13"))))))))))))))))) THEN
  MP_TAC(SPECL [`M:num`; `n:num`; `b:num->mgth_om`]
    REGULAR_DIFFERENTIALS_X1_COMPLEX_BASIS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "breg" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?fj. !j. j < n
             ==> cusp_form 2 (congruence_subgroup_1 M) (fj j) /\
                 modular_diff_qexp complex_ring
                   (x1_function_field_bar complex_ring Cx M)
                   ((b:num->mgth_om) j) =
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
        ==> (b:num->mgth_om) i IN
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
   `io:((mgth_lb->bool)frag->bool)->(mgth_lc->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "iohom") (CONJUNCTS_THEN2 (LABEL_TAC "ioinj")
     (LABEL_TAC "ioeq" o CONJUNCT2)))) THEN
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
    X_GEN_TAC `x:(mgth_lb->bool)frag->bool` THEN DISCH_TAC THEN
    USE_THEN "iohom"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    USE_THEN "hmhom" (MP_TAC o SPEC `t:((num+num)->num)->int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(mgth_lb->bool)frag->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "ioinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "ioeq" (MP_TAC o SPECL
     [`t:((num+num)->num)->int`; `x:(mgth_lb->bool)frag->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(io:((mgth_lb->bool)frag->bool)->(mgth_lc->bool)frag->bool) x IN
      group_carrier (jone complex_ring Cx M)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "IMAGE")) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "t6" (MP_TAC o SPEC
     `(io:((mgth_lb->bool)frag->bool)->(mgth_lc->bool)frag->bool) x`) THEN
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
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1] THEN
  USE_THEN "fj" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    X_GEN_TAC `v:num->complex` THEN DISCH_THEN(LABEL_TAC "van") THEN
  MP_TAC(ISPECL
   [`M:num`; `n:num`; `b:num->mgth_om`; `v:num->complex`]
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
  DISCH_THEN(X_CHOOSE_THEN `et:mgth_om` STRIP_ASSUME_TAC) THEN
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
    `b:num->mgth_om`; `{i:num | i < n}`; `et:mgth_om`]
   MODULE_BASIS_SUBMODULE_COORDINATES) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex` SUBST_ALL_TAC) THEN
  EXISTS_TAC `v:num->complex` THEN
  MP_TAC(ISPECL
   [`M:num`; `n:num`; `v:num->complex`; `b:num->mgth_om`;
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
    `(b:num->mgth_om) j`; `(fj:num->complex->complex) j`; `n:num`;
    `\i:num. (Sm:(((num+num)->num)->int)->num->num->complex)
             (hecke_gen_one l) i j`;
    `b:num->mgth_om`; `fj:num->complex->complex`]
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
    `(b:num->mgth_om) j`; `(fj:num->complex->complex) j`; `n:num`;
    `\i:num. (Sm:(((num+num)->num)->int)->num->num->complex)
             (diamond_gen d) i j`;
    `b:num->mgth_om`; `fj:num->complex->complex`]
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
    USE_THEN "t1" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations are removed and the interface is restored.         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgth_lb";;
remove_type_abbrev "mgth_lc";;
remove_type_abbrev "mgth_om";;
the_interface := mg_tie_matrices_saved_interface;;
type_invention_error := mg_tie_matrices_saved_tie;;
