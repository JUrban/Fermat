(* ========================================================================= *)
(* The relations of the Hecke operators on the cusp forms of weight 2 of     *)
(* Gamma_0(N) hold on J_1(N) after the sum of the diamond operators.         *)
(*                                                                           *)
(* hecke_alg is the polynomial ring over the integers in the variables X_l,  *)
(* l prime; gamma0_hecke_proj N sends X_l to the operator T_l (l not         *)
(* dividing N) or U_l (l dividing N) on the cusp forms of weight 2 of        *)
(* Gamma_0(N) (FLT/mf_heckeproj.ml). hecke_alg_one has in addition the       *)
(* variables of the diamond operators and acts on J_1(N)                     *)
(* (FLT/jonetatecomm.ml).                                                    *)
(*                                                                           *)
(*   GAMMA0_HECKE_RELATION_KILLS_JONE: for k algebraically closed and        *)
(*     algebraic over Q, N <> 0 and t in hecke_alg with                      *)
(*     gamma0_hecke_proj N t = 0, the element                                *)
(*       (the image of t in hecke_alg_one) *                                 *)
(*       (the sum of the diamond generators of the d < N prime to N)         *)
(*     of hecke_alg_one is 0 on J_1(N) over k.                               *)
(*                                                                           *)
(* Proof. The Hecke algebra of J_1(N) acts on a basis fj of the cusp forms   *)
(* of weight 2 of Gamma_1(N) by complex matrices Sm, and an element whose    *)
(* matrix is 0 kills J_1(N) (X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE of      *)
(* FLT/mg_tie_matrices.ml). The sum of the diamond operators maps a          *)
(* cusp form of Gamma_1(N) to one of Gamma_0(N)                              *)
(* (CUSP_FORMS_CONGRUENCE_SUBGROUP_0_DIAMOND_SUM, from the projection to     *)
(* the principal character), and on a form g of Gamma_0(N) with the          *)
(* coordinates v in the basis fj the form gamma0_hecke_proj N t g has the    *)
(* coordinates Sm (image of t) v (GAMMA0_HECKE_PROJ_MATRICES, an induction   *)
(* over the polynomial t; the two libraries of modular forms meet at the     *)
(* variable X_l: FLT/mf_modular_bridge.ml). So the matrix of the             *)
(* product is 0 when gamma0_hecke_proj N t is.                               *)
(*                                                                           *)
(* The first section holds general lemmas. No new definitions.               *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

let mg_jzero_heckerel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_matrices.ml";;
type_invention_error := false;;
needs "FLT/mg_hecke_tsq_regular.ml";;

let mg_jzero_heckerel_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The sum of the diamond operators of a modular form or a cusp form of      *)
(* Gamma_1(n) is a form of Gamma_0(n): it is phi(n) times the projection to  *)
(* the principal character.                                                  *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_DIAMOND_SUM = prove
 (`!(k:int) (n:num) (f:complex->complex).
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> (\z. vsum {d | d < n /\ coprime(d,n)}
                      (\d. diamond_operator n k d f z)) IN
            cusp_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `chi_0 n`; `f:complex->complex`]
    CUSP_FORMS_CHARACTER_PROJECTION) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&(phi n))` o MATCH_MP
   (MESON[CUSP_FORMS_CMUL]
     `!k G (f:complex->complex).
        f IN cusp_forms k G ==> !c. (\z. c * f z) IN cusp_forms k G`)) THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex->complex) = b ==> a IN s ==> b IN s`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  SUBGOAL_THEN `~(Cx(&(phi n)) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_RINV; COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[chi_0; CNJ_CX; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operator and the Hecke operator of level n of a finite        *)
(* linear combination (the functions need only agree on the upper            *)
(* half-plane).                                                              *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_LINEAR_COMBINATION = prove
 (`!(n:num) (k:int) (d:num) (s:A->bool) (c:A->complex)
    (f:A->complex->complex) (g:complex->complex) (z:complex).
        FINITE s /\
        (!w. w IN upper_halfplane ==> g w = vsum s (\i. c i * f i w)) /\
        z IN upper_halfplane
        ==> diamond_operator n k d g z =
            vsum s (\i. c i * diamond_operator n k d (f i) z)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `diamond_operator n k d
      (\w. vsum (s:A->bool) (\i. (c:A->complex) i * f i w)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `k:int`; `d:num`;
    `\(i:A) (w:complex). (c:A->complex) i * (f:A->complex->complex) i w`;
    `s:A->bool`] DIAMOND_OPERATOR_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_CMUL; ETA_AX]);;

let HECKE_OPERATOR_LEVEL_LINEAR_COMBINATION = prove
 (`!(n:num) (m:num) (k:int) (s:A->bool) (c:A->complex)
    (f:A->complex->complex) (g:complex->complex) (z:complex).
        ~(m = 0) /\ FINITE s /\
        (!w. w IN upper_halfplane ==> g w = vsum s (\i. c i * f i w)) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k g z =
            vsum s (\i. c i * hecke_operator_level n m k (f i) z)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `hecke_operator_level n m k
      (\w. vsum (s:A->bool) (\i. (c:A->complex) i * f i w)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `m:num`; `k:int`;
    `\(i:A) (w:complex). (c:A->complex) i * (f:A->complex->complex) i w`;
    `s:A->bool`] HECKE_OPERATOR_LEVEL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL; ETA_AX]);;

(* ========================================================================= *)
(* The polynomial ring of the Hecke operators of Gamma_0(N) in that of       *)
(* J_1(N), and the operators of gamma0_hecke_proj N.                         *)
(* ========================================================================= *)

(* The variable of l goes to the Hecke generator at l.                       *)

let HECKE_ALG_ONE_EMBED_HOMOMORPHISM = prove
 (`ring_homomorphism (hecke_alg,hecke_alg_one)
     (poly_extend (integer_ring,hecke_alg_one)
        (ring_of_int hecke_alg_one) hecke_gen_one)`,
  REWRITE_TAC[hecke_alg] THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; IN_ELIM_THM;
           HECKE_ALG_ONE_GENERATORS]);;

(* The operators of the Hecke algebra map into the cusp forms.               *)

let GAMMA0_HECKE_PROJ_CUSP_FORM = prove
 (`!N t (f:complex->complex).
        cusp_form 2 (congruence_subgroup_0 N) (gamma0_hecke_proj N t f)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CUSP THEN
  EXISTS_TAC `gamma0_hecke_algebra_ops N {}` THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_FAMILY; GSYM gamma0_hecke_algebra] THEN
  REWRITE_TAC[gamma0_hecke_proj; POLY_EXTEND]);;

(* On the cusp forms of Gamma_0(N) the image of the variable of l (T_l for   *)
(* l not dividing N, U_l for l dividing N) is the Hecke operator of level N  *)
(* of Modular/hecke_level.ml.                                                *)

let GAMMA0_HECKE_PROJ_GEN_LEVEL = prove
 (`!N l (g:complex->complex) z.
        ~(N = 0) /\ prime l /\ cusp_form 2 (congruence_subgroup_0 N) g /\
        z IN upper_halfplane
        ==> gamma0_hecke_proj_gen N l g z =
            hecke_operator_level N l (&2) g z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:complex->complex) IN modular_forms (&2) (congruence_subgroup_0 N) /\
    z IN upper_halfplane /\ ~(l = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      ASM_REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA0];
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  REWRITE_TAC[gamma0_hecke_proj_gen] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[HECKEREST_UHP] THENL
   [MATCH_MP_TAC MF_BRIDGE_UOP; MATCH_MP_TAC MF_BRIDGE_HECKE_GAMMA0] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; ARITH_RULE `1 <= 2`]);;

(* ========================================================================= *)
(* Matrices of the Hecke algebra of J_1(N): Sm is a map from hecke_alg_one   *)
(* to the n by n complex matrices with the rules of                          *)
(* X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE for constants, sums and products. *)
(* ========================================================================= *)

(* The matrix of a finite sum.                                               *)

let HECKE_MATRICES_RING_SUM = prove
 (`!(n:num) (Sm:(((num+num)->num)->int)->num->num->complex)
    (f:A->((num+num)->num)->int) (i:num) (j:num).
        (!a i j. i < n /\ j < n
                 ==> Sm (poly_const integer_ring a) i j =
                     if i = j then Cx(real_of_int a) else Cx(&0)) /\
        (!t t' i j.
            t IN ring_carrier hecke_alg_one /\
            t' IN ring_carrier hecke_alg_one /\ i < n /\ j < n
            ==> Sm (ring_add hecke_alg_one t t') i j =
                Sm t i j + Sm t' i j) /\
        (!x. f x IN ring_carrier hecke_alg_one) /\ i < n /\ j < n
        ==> !s. FINITE s
                ==> Sm (ring_sum hecke_alg_one s f) i j =
                    vsum s (\x. Sm (f x) i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES] THEN CONJ_TAC THENL
   [REWRITE_TAC[hecke_alg_one; POLY_RING; poly_0; INTEGER_RING] THEN
    ASM_SIMP_TAC[int_of_num_th; COND_ID; COMPLEX_VEC_0];
    MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* The matrix of gamma0_hecke_proj N t on the cusp forms of Gamma_0(N): if   *)
(* the Hecke operators of level N act on the functions fj by the matrices    *)
(* of the Hecke generators, and g is a cusp form of Gamma_0(N) with the      *)
(* coordinates v on the upper half-plane, then gamma0_hecke_proj N t g has   *)
(* the coordinates Sm (image of t) v there. Induction over the polynomial t. *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_PROJ_MATRICES = prove
 (`!(N:num) (n:num) (fj:num->complex->complex)
    (Sm:(((num+num)->num)->int)->num->num->complex).
        ~(N = 0) /\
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
                 ==> hecke_operator_level N l (&2) (fj j) z =
                     vsum {i | i < n}
                          (\i. Sm (hecke_gen_one l) i j * fj i z))
        ==> !t. t IN ring_carrier hecke_alg
                ==> !(g:complex->complex) (v:num->complex) (z:complex).
                        cusp_form 2 (congruence_subgroup_0 N) g /\
                        (!w. w IN upper_halfplane
                             ==> g w =
                                 vsum {j | j < n} (\j. v j * fj j w)) /\
                        z IN upper_halfplane
                        ==> gamma0_hecke_proj N t g z =
                            vsum {i | i < n}
                             (\i. vsum {j | j < n}
                                   (\j. Sm (poly_extend
                                             (integer_ring,hecke_alg_one)
                                             (ring_of_int hecke_alg_one)
                                             hecke_gen_one t) i j * v j) *
                                  fj i z)`,
  let pc = GSYM(REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg_one]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{INL l | prime l} UNION IMAGE INR (:num)`]
             RING_HOMOMORPHISM_POLY_CONST))) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sc")
   (CONJUNCTS_THEN2 (LABEL_TAC "sa") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
     (LABEL_TAC "sh"))))) THEN
  LABEL_TAC "ph" (SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
  LABEL_TAC "eh" HECKE_ALG_ONE_EMBED_HOMOMORPHISM THEN
  REWRITE_TAC[hecke_alg] THEN MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[GSYM hecke_alg; INTEGER_RING; IN_UNIV; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN
    MAP_EVERY X_GEN_TAC
     [`g:complex->complex`; `v:num->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    SIMP_TAC[gamma0_hecke_proj; POLY_EXTEND_CONST; INTEGER_RING; IN_UNIV;
             RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    REWRITE_TAC[gamma0_hecke_algebra; pc] THEN
    SIMP_TAC[GAMMA0_HECKE_SUBRING_OF_INT;
             GAMMA0_HECKE_ALGEBRA_OPS_FAMILY] THEN
    ASM_SIMP_TAC[REWRITE_RULE[] HECKEREST_UHP] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `vsum {j | j < n}
           (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
                  (poly_const integer_ring c) i j * (v:num->complex) j) =
      Cx(real_of_int c) * v i`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[COMPLEX_MUL_ASSOC]] THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < n}
           (\j. (if j = i then Cx(real_of_int c) else Cx(&0)) *
                (v:num->complex) j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC VSUM_DELTA_COMPLEX_LMUL THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`g:complex->complex`; `v:num->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `gamma0_hecke_proj N (poly_var integer_ring l) =
      gamma0_hecke_proj_gen N l /\
      poly_extend (integer_ring,hecke_alg_one) (ring_of_int hecke_alg_one)
        hecke_gen_one (poly_var integer_ring l) = hecke_gen_one l`
     (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[REWRITE_RULE[hecke_gen] GAMMA0_HECKE_PROJ_HECKE_GEN];
        MATCH_MP_TAC POLY_EXTEND_VAR THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                     HECKE_ALG_ONE_GENERATORS]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_PROJ_GEN_LEVEL] THEN
    MP_TAC(ISPECL
     [`N:num`; `l:num`; `&2:int`; `{j:num | j < n}`; `v:num->complex`;
      `fj:num->complex->complex`; `g:complex->complex`; `z:complex`]
     HECKE_OPERATOR_LEVEL_LINEAR_COMBINATION) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[PRIME_0]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < n}
           (\j. (v:num->complex) j *
                vsum {i | i < n}
                     (\i. (Sm:(((num+num)->num)->int)->num->num->complex)
                            (hecke_gen_one l) i j *
                          (fj:num->complex->complex) i z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
             FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`x:(num->num)->int`; `y:(num->num)->int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "px") (LABEL_TAC "py")))) THEN
    MAP_EVERY X_GEN_TAC
     [`g:complex->complex`; `v:num->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "ph" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    USE_THEN "eh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
    REMOVE_THEN "px" (MP_TAC o SPECL
     [`g:complex->complex`; `v:num->complex`; `z:complex`]) THEN
    REMOVE_THEN "py" (MP_TAC o SPECL
     [`g:complex->complex`; `v:num->complex`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_ADD_RDISTRIB] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND] THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`x:(num->num)->int`; `y:(num->num)->int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "px") (LABEL_TAC "py")))) THEN
    MAP_EVERY X_GEN_TAC
     [`g:complex->complex`; `v:num->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "ph" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "eh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
    REMOVE_THEN "px" (MP_TAC o SPECL
     [`gamma0_hecke_proj N y (g:complex->complex)`;
      `\i:num. vsum {j | j < n}
         (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
                (poly_extend (integer_ring,hecke_alg_one)
                   (ring_of_int hecke_alg_one) hecke_gen_one y) i j *
              (v:num->complex) j)`;
      `z:complex`]) THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_PROJ_CUSP_FORM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "py" (MP_TAC o SPECL
       [`g:complex->complex`; `v:num->complex`; `w:complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`{j:num | j < n}`; `{j:num | j < n}`;
      `(Sm:(((num+num)->num)->int)->num->num->complex)
         (poly_extend (integer_ring,hecke_alg_one)
            (ring_of_int hecke_alg_one) hecke_gen_one x) i`;
      `(Sm:(((num+num)->num)->int)->num->num->complex)
         (poly_extend (integer_ring,hecke_alg_one)
            (ring_of_int hecke_alg_one) hecke_gen_one y)`;
      `v:num->complex`] VSUM_WEIGHTED_SWAP) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[POLY_EXTEND]]);;

(* ========================================================================= *)
(* A relation of the Hecke operators on the cusp forms of Gamma_0(N), times  *)
(* the sum of the diamond generators, is 0 on J_1(N).                        *)
(* ========================================================================= *)

let GAMMA0_HECKE_RELATION_KILLS_JONE = prove
 (`!(k:B ring) (h:real->B) (N:num) (t:(num->num)->int).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
    t IN ring_carrier hecke_alg /\
    gamma0_hecke_proj N t = ring_0(gamma0_hecke_algebra N {})
    ==> !y. y IN group_carrier(jone k h N)
            ==> hecke_module_one_bar k h N
                  (ring_mul hecke_alg_one
                     (poly_extend (integer_ring,hecke_alg_one)
                        (ring_of_int hecke_alg_one) hecke_gen_one t)
                     (ring_sum hecke_alg_one {d | d < N /\ coprime(d,N)}
                        diamond_gen)) y =
                group_id(jone k h N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_DIAMOND_INPUTS_ALL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `fj:num->complex->complex`
   (X_CHOOSE_THEN `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `lb:num->num->complex`
   (X_CHOOSE_THEN `Nm:(((num+num)->num)->int)->num->num->int`
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "sc")
   (CONJUNCTS_THEN2 (LABEL_TAC "sa") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
   (CONJUNCTS_THEN2 (LABEL_TAC "sh") (CONJUNCTS_THEN2 (LABEL_TAC "sd")
   (CONJUNCTS_THEN2 (LABEL_TAC "kill") (K ALL_TAC))))))))))))))) THEN
  USE_THEN "kill" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[POLY_EXTEND; RING_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  USE_THEN "sm" (fun th -> ASM_SIMP_TAC[th; POLY_EXTEND; RING_SUM]) THEN
  USE_THEN "c2" (MP_TAC o SPEC
   `\i:num. vsum {a | a < n}
      (\a. (Sm:(((num+num)->num)->int)->num->num->complex)
             (poly_extend (integer_ring,hecke_alg_one)
                (ring_of_int hecke_alg_one) hecke_gen_one t) i a *
           Sm (ring_sum hecke_alg_one {d | d < N /\ coprime(d,N)}
                 diamond_gen) a j)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN ACCEPT_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `n:num`; `fj:num->complex->complex`;
    `Sm:(((num+num)->num)->int)->num->num->complex`]
   GAMMA0_HECKE_PROJ_MATRICES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:(num->num)->int`) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\z:complex. vsum {d | d < N /\ coprime(d,N)}
                      (\d. diamond_operator N (&2) d
                             ((fj:num->complex->complex) j) z)`;
    `\a:num. (Sm:(((num+num)->num)->int)->num->num->complex)
               (ring_sum hecke_alg_one {d | d < N /\ coprime(d,N)}
                  diamond_gen) a j`;
    `z:complex`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o SYM)] THEN
  ASM_REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_0_DIAMOND_SUM THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {d | d < N /\ coprime(d,N)}
         (\d. vsum {a | a < n}
                (\a. (Sm:(((num+num)->num)->int)->num->num->complex)
                       (diamond_gen d) a j *
                     (fj:num->complex->complex) a w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  REWRITE_TAC[FINITE_REDUCED_RESIDUES; FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_REDUCED_RESIDUES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`n:num`; `Sm:(((num+num)->num)->int)->num->num->complex`;
    `diamond_gen`; `a:num`; `j:num`] HECKE_MATRICES_RING_SUM) THEN
  ASM_REWRITE_TAC[HECKE_ALG_ONE_GENERATORS] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[FINITE_REDUCED_RESIDUES]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag are restored.                                  *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_jzero_heckerel_saved_interface;;
type_invention_error := mg_jzero_heckerel_saved_tie;;
