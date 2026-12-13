(* ========================================================================= *)
(* The vocabulary of the newform theory of FLT, continued: the lemmas        *)
(* on Atkin-Lehner matrices with characters, on forms with a character at a  *)
(* multiple of their level and on twists by arbitrary characters, which rest *)
(* on the files up to FLT/mf_gamma02.ml.                                     *)
(*                                                                           *)
(* The numeral priorities num, real, complex are pinned after the needs      *)
(* lines and the interface is restored at the end of the file.               *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_newform_late.ml";;

let mf_newform_level_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The strong main lemma with character: vanishing of a(n) for n prime to    *)
(* some Q /= 0 makes a form in S_k(N,chi) old.                              *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_CHAR_EXTEND = prove
 (`!k N M chi f.
        ~(M = 0) /\ N divides M /\ dirichlet_character N chi /\
        cusp_form_char k N chi f
        ==> cusp_form_char k M
              (\a. if coprime(a,M) then chi a else Cx(&0)) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `M:num`; `1`; `chi:num->complex`;
                 `\a. if coprime(a,M) then (chi:num->complex) a else Cx(&0)`;
                 `f:complex->complex`] MODULAR_FORM_CHAR_DILATE_LIFT) THEN
  ASM_SIMP_TAC[MULT_CLAUSES; ARITH_EQ; COMPLEX_MUL_LID; ETA_AX;
               CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
  UNDISCH_TAC `cusp_form_char k N chi f` THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; MODULAR_FORM_CHAR_MULT; cusp_form_mult;
              modular_form_mult] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orthogonality of newforms with character across levels, and almo_char.    *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_CHAR_MONO_GEN = prove
 (`!k M l chr xi f.
        ~(l = 0) /\ M divides l /\ dirichlet_character M chr /\
        (!a. coprime(a,l) ==> xi a = chr a) /\ cusp_form_char k M chr f
        ==> cusp_form_char k l xi f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `M:num`; `l:num`; `1`; `chr:num->complex`;
                 `xi:num->complex`; `f:complex->complex`]
    MODULAR_FORM_CHAR_DILATE_LIFT) THEN
  ASM_SIMP_TAC[MULT_CLAUSES; ARITH_EQ; COMPLEX_MUL_LID; ETA_AX;
               CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
  UNDISCH_TAC `cusp_form_char k M chr f` THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; MODULAR_FORM_CHAR_MULT; cusp_form_mult;
              modular_form_mult] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* W_q maps S_k(q L, chi) to S_k(q L, alchar q L chi).                       *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_ALCHAR = prove
 (`!q L chi u v w.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\
        (u * v == &1) (mod &q) /\ (w == u) (mod &q) /\ (w == v) (mod &L)
        ==> chi (num_of_int (w rem &(q * L))) =
            (alchar q L chi) (num_of_int (v rem &(q * L)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character (L * q) chi /\ coprime(L,q)`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(q:num,L)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_character q (charpart q L chi) /\
    dirichlet_character L (charpart L q chi)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CHARPART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `chi (num_of_int (w rem &(q * L))) =
    charpart q L chi (num_of_int (w rem &(q * L))) *
        charpart L q chi (num_of_int (w rem &(q * L))) /\
    (alchar q L chi) (num_of_int (v rem &(q * L))) =
    cnj(charpart q L chi (num_of_int (v rem &(q * L)))) *
        charpart L q chi (num_of_int (v rem &(q * L)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; alchar] THEN ASM_SIMP_TAC[GSYM CHARPART_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `charpart q L chi`] DIRICHLET_CHARACTER_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `L:num`; `\n. cnj(charpart q L chi n)`;
                 `charpart L q chi`; `v:int`] ZCHAR_PRODUCT) THEN
  MP_TAC(ISPECL [`q:num`; `L:num`; `charpart q L chi`; `charpart L q chi`;
                 `w:int`] ZCHAR_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ETA_AX] THEN BINOP_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(charpart q L chi) (num_of_int (u rem &q))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ZCHAR_CONG_INT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ZCHAR_CNJ_INVERSE THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `((u:int) * v == &1) (mod &q)` THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC ZCHAR_CONG_INT THEN ASM_REWRITE_TAC[]]);;

let CUSP_FORM_ALMAT_ALCHAR = prove
 (`!q L W k chi f.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\ almat (q * L) q W /\
        cusp_form_char k (q * L) chi f
        ==> cusp_form_char k (q * L) (alchar q L chi)
            (modular_slash (&k) W f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORM_CHAR_INVARIANT) THEN
  UNDISCH_TAC `cusp_form_char k (q * L) chi f` THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (W:mat2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALMAT_DET_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`B:mat2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `W:mat2`; `B:mat2`] ALMAT_CONJ_CHAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
        &0 < ring_matrix_det integer_ring (B:mat2)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_DET_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SLASH_MUL] THEN
    TRANS_TAC EQ_TRANS
     `modular_slash (&k) W
         (\w. chi (num_of_int (((A:mat2)$2$2) rem &(q * L))) *
          (f:complex->complex) w) z`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SLASH_CMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ZCHAR_ALCHAR THEN EXISTS_TAC `(B:mat2)$1$1` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(B:mat2) IN congruence_subgroup_0 (q * L)` THEN
    SPEC_TAC(`B:mat2`,`B:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT;
                GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:num`; `W:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators and W_q with character: a twisted commutation.        *)
(* ------------------------------------------------------------------------- *)

let WEIGHT_ALMAT_CHAR = prove
 (`!q L chi n R h R'.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\ coprime(n,q * L) /\
        R IN hecke_matrices n /\ h IN congruence_subgroup_0 (q * L) /\
            R' IN hecke_matrices n /\
        (R$1$1 == h$2$2 * R'$2$2) (mod &q) /\
        (R$1$1 * h$2$2 == R'$1$1) (mod &L)
        ==> alchar q L chi (num_of_int(R$1$1)) *
            chi (num_of_int ((h$2$2) rem &(q * L))) =
            cnj(charpart q L chi n) * chi(num_of_int(R'$1$1))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(R:mat2) IN hecke_matrices n` THEN
  UNDISCH_TAC `(R':mat2) IN hecke_matrices n` THEN
  REWRITE_TAC[IN_HECKE_MATRICES; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':num`; `b':num`; `d':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST_ALL_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`al:num`; `be:num`; `de:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN `dirichlet_character (L * q) chi /\ coprime(L,q)`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(q:num,L)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_character q (charpart q L chi) /\
    dirichlet_character L (charpart L q chi)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CHARPART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(q,al) /\ coprime(q,a') /\ coprime(q,d')`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(n,q * L)`; `al * de = (n:num)`; `a' * d' = (n:num)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `chi (num_of_int (((h:mat2)$2$2) rem &(q * L))) =
    charpart q L chi (num_of_int ((h$2$2) rem &(q * L))) *
        charpart L q chi (num_of_int ((h$2$2) rem &(q * L)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_SIMP_TAC[GSYM CHARPART_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `L:num`; `charpart q L chi`; `charpart L q chi`;
                 `(h:mat2)$2$2`] ZCHAR_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`q:num`; `L:num`; `chi:num->complex`; `a':num`]
    CHARPART_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `a' * d' = (n:num)` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL
   (ASSUME `dirichlet_character q (charpart q L chi)`)] THEN
  REWRITE_TAC[alchar; CNJ_MUL] THEN
  SUBGOAL_THEN
   `charpart q L chi al =
    (charpart q L chi) (num_of_int (((h:mat2)$2$2) rem &q)) *
        charpart q L chi d'`
  MP_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `charpart q L chi`; `al:num`] ZCHAR_NUM) THEN
    MP_TAC(ISPECL [`q:num`; `charpart q L chi`; `d':num`] ZCHAR_NUM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
    MATCH_MP_TAC ZCHAR_CONG_INT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `charpart L q chi a' =
    charpart L q chi al *
        (charpart L q chi) (num_of_int (((h:mat2)$2$2) rem &L))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `charpart L q chi`; `al:num`] ZCHAR_NUM) THEN
    MP_TAC(ISPECL [`L:num`; `charpart L q chi`; `a':num`] ZCHAR_NUM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ZCHAR_CONG_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cnj(charpart q L chi al) * charpart q L chi al = Cx(&1) /\
    cnj(charpart q L chi a') * charpart q L chi a' = Cx(&1) /\
    cnj(charpart q L chi d') * charpart q L chi d' = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ] THEN
    MP_TAC(ISPECL [`q:num`; `charpart q L chi`] DIRICHLET_CHARACTER_NORM) THEN
    ASM_SIMP_TAC[COMPLEX_POW_ONE];
    ALL_TAC] THEN
  CONV_TAC COMPLEX_RING);;

let HECKEW_ALMAT_CHAR = prove
 (`!q L W chi n k f z.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\ almat (q * L) q W /\
        ~(n = 0) /\ coprime(n,q * L) /\
        cusp_form_char k (q * L) chi f /\ z IN upper_halfplane
        ==> heckew (alchar q L chi) n k (modular_slash (&k) W f) z =
            cnj(charpart q L chi n) *
                modular_slash (&k) W (heckew chi n k f) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORM_CHAR_INVARIANT) THEN
  SUBGOAL_THEN
   `!R. R IN hecke_matrices n
        ==> ?h R'. h IN congruence_subgroup_0 (q * L) /\
            R' IN hecke_matrices n /\
                   ring_matrix_mul integer_ring W R =
                       ring_matrix_mul integer_ring h
                           (ring_matrix_mul integer_ring R' W) /\
                   (R$1$1 == h$2$2 * R'$2$2) (mod &q) /\
                   (R$1$1 * h$2$2 == R'$1$1) (mod &L)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALMAT_HNF_CONJ_CHAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:mat2->mat2`
   (X_CHOOSE_TAC `sg:mat2->mat2`)) THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (W:mat2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALMAT_DET_POS]; ALL_TAC] THEN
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
    MP_TAC(SPECL [`L:num`; `q:num`; `W:mat2`;
                  `ring_matrix_mul integer_ring ((hh:mat2->mat2) R1)
                      (mat2_adj(hh R2))`]
      ALMAT_NORMALIZES_INV) THEN
    SUBST1_TAC(ISPECL [`L:num`; `q:num`] MULT_SYM) THEN
    ASM_SIMP_TAC[GAMMA0_MUL; GAMMA0_ADJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring ((hh:mat2->mat2) R2) =
        &1` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SL2Z_DET THEN MATCH_MP_TAC GAMMA0_IN_SL2Z THEN
      EXISTS_TAC `q * L:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC HNF_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `B:mat2`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_IN_SL2Z THEN EXISTS_TAC `q * L:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MAT2_MUL_LCANCEL THEN EXISTS_TAC `W:mat2` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&0 < ring_matrix_det integer_ring (W:mat2)` THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring W (ring_matrix_mul integer_ring B R2) =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring ((hh:mat2->mat2) R1) (mat2_adj(hh R2)))
               (ring_matrix_mul integer_ring W R2)`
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
  ASM_SIMP_TAC[SLASH_HECKEW] THEN REWRITE_TAC[heckew] THEN
  SUBGOAL_THEN
   `vsum (hecke_matrices n)
      (\M. alchar q L chi (num_of_int(M$1$1)) *
           modular_slash (&k) M (modular_slash (&k) W f) z) =
    cnj(charpart q L chi n) *
    vsum (hecke_matrices n)
      (\M. chi(num_of_int(M$1$1)) *
       modular_slash (&k) W (modular_slash (&k) M f) z)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (hecke_matrices n)
        (\R. cnj(charpart q L chi n) *
             chi(num_of_int(((sg:mat2->mat2) R)$1$1)) *
             modular_slash (&k) W (modular_slash (&k) (sg R) f) z)` THEN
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
                (ring_matrix_mul integer_ring ((sg:mat2->mat2) R) W)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC GAMMA0_DET_POS THEN EXISTS_TAC `q * L:num` THEN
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
                         (W:mat2)`;
                     `f:complex->complex`; `z:complex`] SLASH_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `modular_slash (&k) (ring_matrix_mul integer_ring ((sg:mat2->mat2) R) W)
           (modular_slash (&k) ((hh:mat2->mat2) R) f) z =
        chi (num_of_int (((hh R)$2$2) rem &(q * L))) *
        modular_slash (&k) (ring_matrix_mul integer_ring (sg R) W) f z`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `modular_slash (&k)
             (ring_matrix_mul integer_ring ((sg:mat2->mat2) R) W)
                 (\w. chi (num_of_int ((((hh:mat2->mat2) R)$2$2) rem &(q * L)))
                  *
                                                        (f:complex->complex) w)
                                                            z` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[];
          REWRITE_TAC[SLASH_CMUL]];
        ALL_TAC] THEN
      MP_TAC(SPECL [`q:num`; `L:num`; `chi:num->complex`; `n:num`; `R:mat2`;
                    `(hh:mat2->mat2) R`; `(sg:mat2->mat2) R`]
        WEIGHT_ALMAT_CHAR) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`modular_slash (&k)
               (ring_matrix_mul integer_ring ((sg:mat2->mat2) R) W) f z`,
               `t:complex`) THEN
      SPEC_TAC(`(chi:num->complex)
               (num_of_int ((((hh:mat2->mat2) R)$2$2) rem &(q * L)))`,
               `x:complex`) THEN
      SPEC_TAC(`alchar q L chi (num_of_int((R:mat2)$1$1))`,`y:complex`) THEN
      SPEC_TAC(`cnj(charpart q L chi n)`,`u:complex`) THEN
      SPEC_TAC(`(chi:num->complex)(num_of_int(((sg:mat2->mat2) R)$1$1))`,
               `v:complex`) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`sg:mat2->mat2`;
      `\R. cnj(charpart q L chi n) *
           chi(num_of_int(R$1$1)) *
               modular_slash (&k) W (modular_slash (&k) R f) z`;
      `hecke_matrices n`] VSUM_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[o_DEF];
    ALL_TAC] THEN
  SPEC_TAC(`vsum (hecke_matrices n)
              (\M. chi(num_of_int(M$1$1)) *
                   modular_slash (&k) W (modular_slash (&k) M f)
                       z)`,`v:complex`) THEN
  SPEC_TAC(`Cx(&n) pow (k - 1)`,`c:complex`) THEN
  SPEC_TAC(`cnj(charpart q L chi n)`,`u:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Twists by an arbitrary Dirichlet character.                               *)
(* ------------------------------------------------------------------------- *)

let TWIST_ANY = prove
 (`!N r chi chr k f.
        1 <= k /\ ~(N = 0) /\ ~(r = 0) /\ dirichlet_character N chi /\
        dirichlet_character r chr /\ cusp_form_char k N chi f
        ==> ?g. cusp_form_char k (N * r EXP 2) (\n. chi n * chr n pow 2) g /\
                !n. qcoefficient (&1) g n = chr n * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] CHARACTER_PRIMITIVE_INDUCED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `chr0:num->complex`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(u = 0) /\ dirichlet_character u chr0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[DIVIDES_ZERO]; ASM_MESON_TAC[primchar]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `chr0:num->complex`; `f:complex->complex`]
    QEXP1_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cusp_form_char k (N * u EXP 2) (\n. chi n * chr0 n pow 2)
                   (twist u chr0 f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_TWIST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `S = {p | prime p /\ p divides r /\ ~(p divides u)}` THEN
  SUBGOAL_THEN `!p. p IN S <=> prime p /\ p divides r /\ ~(p divides u)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides r}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `u * nproduct S (\p:num. p) divides r` ASSUME_TAC THENL
   [MP_TAC(SPEC `S:num->bool` NPRODUCT_PRIMES_DIVIDES_COFACTOR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nproduct S (\p:num. p) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(N * u EXP 2 * nproduct S (\p:num. p) = 0) /\
    (N * u EXP 2) divides (N * u EXP 2 * nproduct S (\p:num. p)) /\
    (N * u EXP 2 * nproduct S (\p:num. p)) divides N * r EXP 2 /\
    (N * u EXP 2 * nproduct S (\p:num. p)) * nproduct S (\p:num. p)
    divides N * r EXP 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `u * nproduct S (\p:num. p) divides r` THEN
    SPEC_TAC(`nproduct S (\p:num. p)`,`P:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_character (N * u EXP 2 * nproduct S (\p:num. p))
      (\a. if coprime(a,N * u EXP 2 * nproduct S (\p:num. p))
           then (chi:num->complex) a * chr0 a pow 2 else Cx(&0)) /\
    cusp_form_char k (N * u EXP 2 * nproduct S (\p:num. p))
      (\a. if coprime(a,N * u EXP 2 * nproduct S (\p:num. p))
           then (chi:num->complex) a * chr0 a pow 2 else Cx(&0))
      (twist u chr0 f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`N * u EXP 2`; `N * u EXP 2 * nproduct S (\p:num. p)`;
                    `\n. (chi:num->complex) n * chr0 n pow 2`]
        DIRICHLET_CHARACTER_EXTEND_ZERO) THEN
      ASM_SIMP_TAC[DIRICHLET_CHARACTER_TWIST];
      MP_TAC(SPECL [`k:num`; `N * u EXP 2`;
                    `N * u EXP 2 * nproduct S (\p:num. p)`;
                    `\n. (chi:num->complex) n * chr0 n pow 2`;
                    `twist u chr0 f`] CUSP_FORM_CHAR_EXTEND) THEN
      ASM_SIMP_TAC[DIRICHLET_CHARACTER_TWIST]];
    ALL_TAC] THEN
  MP_TAC(SPEC `S:num->bool` DEPLETE_SET_CHAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k:num`; `N * u EXP 2 * nproduct S (\p:num. p)`;
    `\a. if coprime(a,N * u EXP 2 * nproduct S (\p:num. p))
         then (chi:num->complex) a * chr0 a pow 2 else Cx(&0)`;
    `twist u chr0 f`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `p divides nproduct S (\p:num. p)` MP_TAC THENL
     [MP_TAC(ISPECL [`\p:num. p`; `S:num->bool`; `p:num`] NPRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_SMT_TAC[DIVIDES_LMUL];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `h:complex->complex` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_MONO_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`(N * u EXP 2 * nproduct S (\p:num. p)) * nproduct S (\p:num. p)`;
      `\a. if coprime(a,N * u EXP 2 * nproduct S (\p:num. p))
           then (chi:num->complex) a * chr0 a pow 2 else Cx(&0)`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `coprime(a,N * u EXP 2 * nproduct S (\p:num. p)) /\ coprime(a:num,r)`
    (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC
     [`(N * u EXP 2 * nproduct S (\p:num. p)) divides N * r EXP 2`;
      `coprime(a,N * r EXP 2)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `~coprime(n:num,r)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[COPRIME_PRIME_EQ]; REWRITE_TAC[COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN `(chr0:num->complex) n = Cx(&0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `dirichlet_character u (chr0:num->complex)` THEN
    REWRITE_TAC[dirichlet_character] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    UNDISCH_TAC `~coprime(n:num,r)` THEN
    REWRITE_TAC[COPRIME_PRIME_EQ; NOT_FORALL_THM] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

the_interface := mf_newform_level_saved_interface;;
