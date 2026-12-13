(* ========================================================================= *)
(* The vocabulary of the newform theory of FLT, continued: the lemmas        *)
(* on the conjugate form and on twists that speak of the completed           *)
(* L-function and of the Fricke involution of FLT/mf_lfunchar.ml.            *)
(*                                                                           *)
(* The numeral priorities num, real, complex are pinned after the needs      *)
(* lines and the interface is restored at the end of the file.               *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

needs "FLT/mf_lfunchar.ml";;
needs "FLT/mf_newform_transport.ml";;

let mf_newform_late_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* f^rho of a form with character chi has character cnj chi.                 *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_CHAR_CONJFORM = prove
 (`!k N chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> cusp_form_char k N (\n. cnj(chi n)) (conjform f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORM_CHAR_INVARIANT) THEN
  UNDISCH_TAC `cusp_form_char k N chi f` THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CONJFORM_HOLOMORPHIC];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[SLASH_CONJFORM] THEN
    REWRITE_TAC[conjform] THEN
    SUBGOAL_THEN `mat2_refl A IN congruence_subgroup_0 N /\
        --cnj z IN upper_halfplane`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MAT2_REFL_IN_GAMMA0; UHP_NEG_CNJ]; ALL_TAC] THEN
    ASM_SIMP_TAC[MAT2_REFL_ENTRIES; CNJ_MUL];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[SLASH_CONJFORM] THEN MATCH_MP_TAC VANISHING_CONJFORM THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MAT2_REFL_IN_SL2Z]]);;

(* ------------------------------------------------------------------------- *)
(* W_N and the T_n with character.                                           *)
(* ------------------------------------------------------------------------- *)

let FRICKE_HNF_CONJ = prove
 (`!N n R.
        ~(N = 0) /\ ~(n = 0) /\ coprime(n,N) /\ R IN hecke_matrices n
        ==> ?h R'. h IN congruence_subgroup_0 N /\ R' IN hecke_matrices n /\
                   ring_matrix_mul integer_ring
                       (ring_mat2 (&0) (-- &1) (&N) (&0)) R =
                   ring_matrix_mul integer_ring h
                       (ring_matrix_mul integer_ring R'
                        (ring_mat2 (&0) (-- &1) (&N) (&0))) /\
                   (R$1$1 == h$2$2 * R'$2$2) (mod &N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
         [`1`; `N:num`; `(ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`; `n:num`;
          `R:mat2`]
    ALMAT_HNF_CONJ) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ALMAT_FRICKE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:mat2` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R':mat2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&N) (&0):mat2) R =
       ring_matrix_mul integer_ring h
           (ring_matrix_mul integer_ring (R':mat2)
            (ring_mat2 (&0) (-- &1) (&N) (&0):mat2))` THEN
  UNDISCH_TAC `(h:mat2) IN congruence_subgroup_0 N` THEN
  UNDISCH_TAC `(R:mat2) IN hecke_matrices n` THEN
  UNDISCH_TAC `(R':mat2) IN hecke_matrices n` THEN
  REWRITE_TAC[IN_HECKE_MATRICES; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':num`; `b':num`; `d':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST1_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST1_TAC)) THEN
  SPEC_TAC(`h:mat2`,`h:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`h1:int`; `h2:int`; `h3:int`; `h4:int`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&N * &a = &N * (h3 * &b' + h4 * &d'):int` MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `(&N:int) divides h3` THEN
    CONV_TAC INTEGER_RULE]);;

let HECKEW_WFRICKE_CHAR = prove
 (`!N chi n k f z.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ coprime(n,N) /\
        cusp_form_char k N chi f /\ z IN upper_halfplane
        ==> heckew (\m. cnj(chi m)) n k (fricke_involution N (&k) f) z =
            cnj(chi n) * fricke_involution N (&k) (heckew chi n k f) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORM_CHAR_INVARIANT) THEN
  SUBGOAL_THEN
   `!R. R IN hecke_matrices n
        ==> ?h R'. h IN congruence_subgroup_0 N /\ R' IN hecke_matrices n /\
                   ring_matrix_mul integer_ring
                       (ring_mat2 (&0) (-- &1) (&N) (&0):mat2) R =
                   ring_matrix_mul integer_ring h
                       (ring_matrix_mul integer_ring R'
                        (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)) /\
                   (R$1$1 == h$2$2 * R'$2$2) (mod &N)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_HNF_CONJ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:mat2->mat2`
   (X_CHOOSE_TAC `sg:mat2->mat2`)) THEN
  SUBGOAL_THEN `&0 <
      ring_matrix_det integer_ring (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRICKE_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R1 R2. R1 IN hecke_matrices n /\ R2 IN hecke_matrices n /\
       (sg:mat2->mat2) R1 = sg R2
            ==> R1 = R2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(R2:mat2) IN hecke_matrices n`) o
      check (fun th -> can (find_term ((=) `hh:mat2->mat2`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(R1:mat2) IN hecke_matrices n`) o
      check (fun th -> can (find_term ((=) `hh:mat2->mat2`)) (concl th))) THEN
    STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`1`; `N:num`; `(ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`;
                  `ring_matrix_mul integer_ring ((hh:mat2->mat2) R1)
                      (mat2_adj(hh R2))`]
      ALMAT_NORMALIZES_INV) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; ALMAT_FRICKE; GAMMA0_MUL; GAMMA0_ADJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring ((hh:mat2->mat2) R2) =
        &1` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SL2Z_DET THEN MATCH_MP_TAC GAMMA0_IN_SL2Z THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC HNF_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `B:mat2`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_IN_SL2Z THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MAT2_MUL_LCANCEL THEN
    EXISTS_TAC `(ring_mat2 (&0) (-- &1) (&N) (&0):mat2)` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&0 <
      ring_matrix_det integer_ring (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`
      THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
         (ring_matrix_mul integer_ring B R2) =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring ((hh:mat2->mat2) R1) (mat2_adj(hh R2)))
               (ring_matrix_mul integer_ring
                (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                R2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[]; ALL_TAC]
     THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (sg:mat2->mat2) (hecke_matrices n) =
      hecke_matrices n` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `R:mat2` THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(R:mat2) IN hecke_matrices n`) o
        check (fun th ->
          can (find_term ((=) `hh:mat2->mat2`)) (concl th))) THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FRICKE_INVOLUTION_NUM] THEN ASM_SIMP_TAC[SLASH_HECKEW] THEN
  REWRITE_TAC[heckew; SLASH_CMUL] THEN REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `vsum (hecke_matrices n)
      (\M. cnj(chi(num_of_int(M$1$1))) *
           Cx(sqrt(&N)) pow k *
               modular_slash (&k) M
                   (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                    f) z)
                       =
    Cx(sqrt(&N)) pow k * cnj(chi n) *
    vsum (hecke_matrices n)
      (\M. chi(num_of_int(M$1$1)) *
       modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
           (modular_slash (&k) M f) z)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (hecke_matrices n)
        (\R. Cx(sqrt(&N)) pow k *
             cnj((chi:num->complex) n) *
             chi(num_of_int(((sg:mat2->mat2) R)$1$1)) *
             modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                 (modular_slash (&k) (sg R) f) z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `R:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(R:mat2) IN hecke_matrices n`) o
        check (fun th ->
          can (find_term ((=) `hh:mat2->mat2`)) (concl th))) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `&0 < ring_matrix_det integer_ring R /\
           &0 < ring_matrix_det integer_ring ((hh:mat2->mat2) R) /\
        &0 < ring_matrix_det integer_ring ((sg:mat2->mat2) R) /\
        &0 <
            ring_matrix_det integer_ring
                (ring_matrix_mul integer_ring ((sg:mat2->mat2) R)
                 (ring_mat2 (&0) (-- &1) (&N) (&0):mat2))`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC GAMMA0_DET_POS THEN EXISTS_TAC `N:num` THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN MATCH_MP_TAC INT_LT_MUL THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HNF_DET_POS THEN
          EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:num`; `(hh:mat2->mat2) R`;
                     `ring_matrix_mul integer_ring ((sg:mat2->mat2) R)
                         (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`;
                     `f:complex->complex`; `z:complex`] SLASH_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `modular_slash (&k)
           (ring_matrix_mul integer_ring ((sg:mat2->mat2) R)
            (ring_mat2 (&0) (-- &1) (&N) (&0):mat2))
                (modular_slash (&k) ((hh:mat2->mat2) R) f) z =
        chi (num_of_int (((hh R)$2$2) rem &N)) *
        modular_slash (&k)
            (ring_matrix_mul integer_ring (sg R)
             (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)) f z`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `modular_slash (&k)
             (ring_matrix_mul integer_ring ((sg:mat2->mat2) R)
              (ring_mat2 (&0) (-- &1) (&N) (&0):mat2))
                  (\w. chi (num_of_int ((((hh:mat2->mat2) R)$2$2) rem &N)) *
                                                        (f:complex->complex) w)
                                                            z` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[];
          REWRITE_TAC[SLASH_CMUL]];
        ALL_TAC] THEN
      MP_TAC(SPECL [`N:num`; `chi:num->complex`; `n:num`; `R:mat2`;
                    `(hh:mat2->mat2) R`; `(sg:mat2->mat2) R`]
        WEIGHT_FRICKE) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`modular_slash (&k)
               (ring_matrix_mul integer_ring ((sg:mat2->mat2) R)
                (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)) f z`,
               `t:complex`) THEN
      SPEC_TAC(`Cx(sqrt(&N)) pow k`,`s:complex`) THEN
      SPEC_TAC(`(chi:num->complex)
               (num_of_int ((((hh:mat2->mat2) R)$2$2) rem &N))`,`x:complex`)
               THEN
      SPEC_TAC(`cnj((chi:num->complex)(num_of_int((R:mat2)$1$1)))`,
               `y:complex`) THEN
      SPEC_TAC(`cnj((chi:num->complex) n)`,`u:complex`) THEN
      SPEC_TAC(`(chi:num->complex)(num_of_int(((sg:mat2->mat2) R)$1$1))`,
               `v:complex`) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`sg:mat2->mat2`;
      `\R. Cx(sqrt(&N)) pow k * cnj((chi:num->complex) n) *
           chi(num_of_int(R$1$1)) *
               modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                   (modular_slash (&k) R f) z`;
      `hecke_matrices n`] VSUM_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[o_DEF];
    ALL_TAC] THEN
  SPEC_TAC(`vsum (hecke_matrices n)
              (\M. chi(num_of_int(M$1$1)) *
                   modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                       (modular_slash (&k) M f) z)`,`v:complex`) THEN
  SPEC_TAC(`Cx(sqrt(&N)) pow k`,`s:complex`) THEN
  SPEC_TAC(`Cx(&n) pow (k - 1)`,`c:complex`) THEN
  SPEC_TAC(`cnj((chi:num->complex) n)`,`u:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* W_N f = eta f^rho with |eta| = 1, and the functional equation.           *)
(* ------------------------------------------------------------------------- *)

let WFRICKE_CONJFORM = prove
 (`!N k f z. fricke_involution N (&k) (conjform f) z =
             --Cx(&1) pow k * conjform (fricke_involution N (&k) f) z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FRICKE_INVOLUTION_NUM; conjform; SLASH_FRICKE] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_POW; CNJ_CX; CNJ_INV; CNJ_NEG; CNJ_CNJ] THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_INV_NEG; COMPLEX_NEG_NEG] THEN
  REWRITE_TAC[COMPLEX_POW_NEG; COMPLEX_POW_ONE] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_INV_NEG; COMPLEX_MUL_LID] THEN CONV_TAC COMPLEX_RING);;

let NEWFORM_WFRICKE_CHAR = prove
 (`!N k chi f.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\
        normnew_char N k chi f
        ==> ?eta. norm eta = &1 /\
                  !z. z IN upper_halfplane
                      ==> fricke_involution N (&k) f z = eta * conjform f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char k N chi f` ASSUME_TAC THENL
   [UNDISCH_TAC `normnew_char N k chi f` THEN
    SIMP_TAC[normnew_char; newform_char; IN_NEWSPACE_CHAR];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    NEWFORM_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> fricke_involution N (&k) f z =
            qcoefficient (&1) (fricke_involution N (&k) f) 1 * conjform f z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STRONG_MULTIPLICITY_ONE_CHAR THEN
    MAP_EVERY EXISTS_TAC
     [`N:num`; `k:num`; `\n. cnj((chi:num->complex) n)`] THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; WFRICKE_CUSP_FORM_CHAR] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HECKEW_WFRICKE_CHAR] THEN
    SUBGOAL_THEN
     `fricke_involution N (&k) (heckew chi n k f) z =
      fricke_involution N (&k) (\w. qcoefficient (&1) f n * f w) z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC WFRICKE_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`;
                    `f:complex->complex`] NORMNEW_CHAR_HECKE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[WFRICKE_CMUL] THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`;
                  `f:complex->complex`; `n:num`] NORMNEW_CHAR_CONJ) THEN
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `n:num`]
      DIRICHLET_CHARACTER_MUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_SYM]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SPEC_TAC(`fricke_involution N (&k) f z`,`v:complex`) THEN
    SPEC_TAC(`qcoefficient (&1) f n`,`a:complex`) THEN
    SPEC_TAC(`(chi:num->complex) n`,`c:complex`) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC `eta = qcoefficient (&1) (fricke_involution N (&k) f) 1` THEN
  EXISTS_TAC `eta:complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?w. w IN upper_halfplane /\ ~((f:complex->complex) w = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `normnew_char N k chi f` THEN
    REWRITE_TAC[normnew_char; newform_char] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `conjform (fricke_involution N (&k) f) w =
      cnj eta * f w` ASSUME_TAC THENL
   [REWRITE_TAC[conjform] THEN ASM_SIMP_TAC[UHP_NEG_CNJ] THEN
    REWRITE_TAC[conjform; CNJ_MUL; CNJ_CNJ; CNJ_NEG; COMPLEX_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `eta * cnj eta = Cx(&1)` MP_TAC THENL
   [MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`; `w:complex`]
      WFRICKE_WFRICKE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `fricke_involution N (&k) (fricke_involution N (&k) f) w =
      fricke_involution N (&k) (\v. eta * conjform f v) w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC WFRICKE_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WFRICKE_CMUL; ETA_AX; WFRICKE_CONJFORM] THEN
    SUBGOAL_THEN `~(--Cx(&1) pow k = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_NEG_EQ_0; CX_INJ] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~((f:complex->complex) w = Cx(&0))` THEN
    SPEC_TAC(`--Cx(&1) pow k`,`s:complex`) THEN
    SPEC_TAC(`(f:complex->complex) w`,`a:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`norm(eta:complex)`; `2`] REAL_POW_EQ_1_IMP) THEN
  ASM_REWRITE_TAC[ARITH_EQ; REAL_ABS_NORM]);;

(* ------------------------------------------------------------------------- *)
(* The twisted Fricke relation and the functional equation of L(f,psi,s).    *)
(* ------------------------------------------------------------------------- *)

let TWIST_FRICKE_TERM = prove
 (`!N r chi k f z u.
        ~(N = 0) /\ ~(r = 0) /\ coprime(N,r) /\ coprime(u,r) /\
        dirichlet_character N chi /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
               ==> modular_slash (&k) B f w =
                   chi (num_of_int ((B$2$2) rem &N)) * f w) /\
        z IN upper_halfplane
        ==> f(--inv(Cx(&(N * r EXP 2)) * z) + Cx(&u / &r)) =
            chi r * (Cx(&r) * Cx(&N) * z) pow k *
            inv(Cx(sqrt(&N)) pow k) *
            fricke_involution N (&k) f (z + Cx(&(mf_finv N r u) / &r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `u:num`] FINV) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `v = mf_finv N r u` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CONG_0; divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  ABBREV_TAC `w = z + Cx(&v / &r)` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[UHP_TRANSLATE]; ALL_TAC] THEN
  SUBGOAL_THEN `--inv(Cx(&N) * w) IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC UHP_NEG_INV THEN MATCH_MP_TAC UHP_CMUL_NUM THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(z = Cx(&0)) /\ ~(w = Cx(&0)) /\ ~(Cx(&r) = Cx(&0)) /\
    ~(Cx(&N) = Cx(&0)) /\ ~(Cx(sqrt(&N)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane`; UNDISCH_TAC `w IN upper_halfplane`;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_SIMP_TAC[SQRT_NUM_POS]] THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN MESON_TAC[IM_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `(B:mat2) = (ring_mat2 (&t) (&u) (&(N * v)) (&r):mat2)` THEN
  SUBGOAL_THEN `B IN congruence_subgroup_0 N /\
      B$2$2 = &r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `N * u * v + 1 = r * t` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                  GSYM INT_OF_NUM_ADD] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&N) * Cx(&u) * Cx(&v) + Cx(&1) = Cx(&r) * Cx(&t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; CX_INJ; REAL_OF_NUM_MUL;
                REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear B (--inv(Cx(&N) * w)) =
    --inv(Cx(&(N * r EXP 2)) * z) + Cx(&u / &r) /\
    automorphy_factor B (--inv(Cx(&N) * w)) = Cx(&r) * z / w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2; int_of_num_th]
    THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; CX_MUL; CX_POW;
                CX_DIV] THEN
    UNDISCH_TAC `z + Cx(&v / &r) = w` THEN REWRITE_TAC[CX_DIV] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `~(z + Cx(&v) / Cx(&r) = Cx(&0))` THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN UNDISCH_TAC `~(Cx(&r) = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN
    UNDISCH_TAC `Cx(&N) * Cx(&u) * Cx(&v) + Cx(&1) = Cx(&r) * Cx(&t)` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&r) * z / w) pow k * (Cx(&N) * w) pow k = (Cx(&r) * Cx(&N) * z) pow k`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash (&k) B f (--inv(Cx(&N) * w)) =
    (chi:num->complex) r * f(--inv(Cx(&N) * w))`
  MP_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `chi (num_of_int (((B:mat2)$2$2) rem &N)) *
        f(--inv(Cx(&N) * w))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ZCHAR_NUM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> can (find_term ((=) `fractional_linear`)) (concl th)))
    THEN
  REWRITE_TAC[SLASH_APPLY; FRICKE_INVOLUTION_NUM; SLASH_FRICKE] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~((Cx(&r) * z / w) pow k = Cx(&0)) /\
    ~((Cx(&N) * w) pow k = Cx(&0)) /\
    ~(Cx(sqrt(&N)) pow k = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; DE_MORGAN_THM] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; complex_div; COMPLEX_INV_EQ_0];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(Cx(&r) * z / w) pow k * (Cx(&N) * w) pow k =
    (Cx(&r) * Cx(&N) * z) pow k` THEN
  SPEC_TAC(`(f:complex->complex)(fractional_linear B (--inv(Cx(&N) * w)))`,
           `p:complex`) THEN
  SPEC_TAC(`(f:complex->complex)(--inv(Cx(&N) * w))`,`q:complex`) THEN
  SPEC_TAC(`(Cx(&r) * z / w) pow k`,`a:complex`) THEN
  SPEC_TAC(`(Cx(&N) * w) pow k`,`b:complex`) THEN
  SPEC_TAC(`(Cx(&r) * Cx(&N) * z) pow k`,`c:complex`) THEN
  SPEC_TAC(`Cx(sqrt(&N)) pow k`,`s:complex`) THEN
  SPEC_TAC(`(chi:num->complex) r`,`x:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let WFRICKE_TWISTOP = prove
 (`!N r chi chr k f z.
        ~(N = 0) /\ ~(r = 0) /\ coprime(N,r) /\
        dirichlet_character N chi /\ dirichlet_character r chr /\
        cusp_form_char k N chi f /\ z IN upper_halfplane
        ==> fricke_involution (N * r EXP 2) (&k) (twistop r chr f) z =
            chi r * chr(r - 1) * chr N *
            twistop r (\n. cnj(chr n)) (fricke_involution N (&k) f) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `cusp_form_char k N chi f`) THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [FRICKE_INVOLUTION_NUM] THEN
  REWRITE_TAC[SLASH_FRICKE; twistop; CNJ_CNJ] THEN
  SUBGOAL_THEN
   `vsum {u | u < r}
      (\u. cnj(chr u) * f(--inv(Cx(&(N * r EXP 2)) * z) + Cx(&u / &r))) =
    chi r * (Cx(&r) * Cx(&N) * z) pow k * inv(Cx(sqrt(&N)) pow k) *
    vsum {u | u < r}
      (\u. cnj(chr u) *
       fricke_involution N (&k) f (z + Cx(&(mf_finv N r u) / &r)))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `coprime(u,r)` THENL
     [MP_TAC(SPECL [`N:num`; `r:num`; `chi:num->complex`; `k:num`;
                    `f:complex->complex`; `z:complex`; `u:num`]
        TWIST_FRICKE_TERM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_AC];
      SUBGOAL_THEN `(chr:num->complex) u = Cx(&0)` SUBST1_TAC THENL
       [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
      REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `r:num`; `chr:num->complex`;
                 `\v. fricke_involution N (&k) f (z + Cx(&v / &r))`]
                 FINV_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SQRT_NUM_TWIST; CX_MUL] THEN
  SUBGOAL_THEN
   `(Cx(&r) * Cx(sqrt(&N))) pow k * (Cx(&r) * Cx(&N) * z) pow k =
    (Cx(&(N * r EXP 2)) * z) pow k * Cx(sqrt(&N)) pow k`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    REWRITE_TAC[CX_MUL; CX_POW] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((Cx(&(N * r EXP 2)) * z) pow k = Cx(&0)) /\
    ~(Cx(sqrt(&N)) pow k = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; DE_MORGAN_THM; COMPLEX_ENTIRE] THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; MULT_EQ_0; EXP_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < sqrt(&N) /\ &0 < Im z` MP_TAC THENL
     [ASM_SIMP_TAC[SQRT_NUM_POS; GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    MESON_TAC[IM_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  SPEC_TAC(`vsum {v | v < r}
              (\v. (chr:num->complex) v *
               fricke_involution N (&k) f (z + Cx(&v / &r)))`,
           `t:complex`) THEN
  SPEC_TAC(`(Cx(&r) * Cx(sqrt(&N))) pow k`,`a:complex`) THEN
  SPEC_TAC(`(Cx(&r) * Cx(&N) * z) pow k`,`b:complex`) THEN
  SPEC_TAC(`(Cx(&(N * r EXP 2)) * z) pow k`,`c:complex`) THEN
  SPEC_TAC(`Cx(sqrt(&N)) pow k`,`s:complex`) THEN
  SPEC_TAC(`(chi:num->complex) r`,`x:complex`) THEN
  SPEC_TAC(`(chr:num->complex)(r - 1)`,`p:complex`) THEN
  SPEC_TAC(`(chr:num->complex) N`,`q:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let TWIST_WFRICKE = prove
 (`!N r chi chr k f z.
        ~(N = 0) /\ ~(r = 0) /\ coprime(N,r) /\
        dirichlet_character N chi /\ primchar r chr /\
        cusp_form_char k N chi f /\ z IN upper_halfplane
        ==> fricke_involution (N * r EXP 2) (&k) (twist r chr f) z =
            (chi r * chr N * gsum r chr 1 pow 2 / Cx(&r)) *
            twist r (\n. cnj(chr n)) (fricke_involution N (&k) f) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primchar]) THEN
  REWRITE_TAC[twist; CNJ_CNJ; ETA_AX; WFRICKE_CMUL] THEN
  ASM_SIMP_TAC[WFRICKE_TWISTOP] THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] GSUM_CNJ) THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] GSUM_NORM) THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] CHARACTER_NEG1_SQUARE) THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `r - 1`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(r - 1,r)` ASSUME_TAC THENL
   [MP_TAC(ARITH_RULE `~(r = 0) ==> r = (r - 1) + 1`) THEN
    ASM_REWRITE_TAC[] THEN ABBREV_TAC `s = r - 1` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx(&r) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SPEC_TAC(`twistop r (\n. cnj((chr:num->complex) n))
           (fricke_involution N (&k) f) z`,
           `t:complex`) THEN
  SPEC_TAC(`gsum r (\n. cnj((chr:num->complex) n)) 1`,`h:complex`) THEN
  SPEC_TAC(`cnj(gsum r chr 1)`,`c:complex`) THEN
  SPEC_TAC(`gsum r chr 1`,`g:complex`) THEN
  SPEC_TAC(`cnj((chr:num->complex)(r - 1))`,`q:complex`) THEN
  SPEC_TAC(`(chr:num->complex)(r - 1)`,`p:complex`) THEN
  SPEC_TAC(`(chr:num->complex) N`,`n:complex`) THEN
  SPEC_TAC(`(chi:num->complex) r`,`x:complex`) THEN
  SPEC_TAC(`Cx(&r)`,`m:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

the_interface := mf_newform_late_saved_interface;;
