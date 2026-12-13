(* ========================================================================= *)
(* The genus of the function field of GD = Gamma_1(N) INTER Gamma_0(N q)     *)
(* against the genus of X_1(N q), for a prime q that does not divide N and   *)
(* 5 <= N, over an algebraic closure of the rationals:                       *)
(*                                                                           *)
(*      g(X_1(N q)) - 1 <= (q - 1) (g(X_D) - 1)                    (G6_UNR)  *)
(*                                                                           *)
(* (equality holds: the covering is unramified; the inequality is what is    *)
(* used). The proof compares the two genus formulas, with G1 = Gamma_1(N q), *)
(* dc(G) = the number of the double cosets G x <+-T> and deg(G) = the degree *)
(* of the field of G over k(j):                                              *)
(*                                                                           *)
(*   12 g(G1) + 6 dc(G1) = index(+-G1) + 12   (the genus formula of X_1);    *)
(*   2 g(GD) + c + n0 + n1 = deg(GD) + 2      (the three fibres of j);       *)
(*   c <= dc(GD)                              (the poles of j);              *)
(*   3 n0 <= deg(GD), 2 n1 <= deg(GD)   (ORD_GE_THREE_TWO_X1X0: a zero of j  *)
(*       or of j - 1728 lies over a place of the field of Gamma_1(N), where  *)
(*       the orders are 3 and 2);                                            *)
(*   index(+-G1) <= (q - 1) deg(GD)   (INDEX_SUP_NEG_GAMMAH_LE_FINRANK_      *)
(*       ADJOIN_JQ, the lower bound of the degree for every group Gamma_H,   *)
(*       and X1X0_SUP_NEG_COSETS_CARD_LE);                                   *)
(*   (q - 1) dc(GD) <= dc(G1)                 (X1X0_DOUBLE_COSETS_CARD_LE).  *)
(* ========================================================================= *)

let mg_ig_unr_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_genus.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_unr_base.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_ord32.ml";;

let mg_ig_unr_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The group Gamma_H of H.{+-1} is +-Gamma_H, and the degree of the field of *)
(* Gamma_H over k(j) is at least the index of +-Gamma_H.                     *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_SUP_NEG_EQ = prove
 (`!M (Hu:num->bool).
        ~(M = 0)
        ==> gammaH M {u | ?t. t IN Hu /\
                            ((&u:int == &t) (mod &M) \/
                             (&u:int == -- &t) (mod &M))} =
            {x | x IN gammaH M Hu \/ mat2_neg x IN gammaH M Hu}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION] THEN
  ASM_SIMP_TAC[IN_GAMMAH_SUP_NEG] THEN
  REWRITE_TAC[IN_ELIM_THM; FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_GAMMAH; mat2_neg;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_DIVIDES_RNEG] THEN
  ASM_CASES_TAC `a * d - b * c:int = &1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(&M:int) divides c` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INTEGER_RULE
   `!d t m:int. (d == --t) (mod m) <=> (--d == t) (mod m)`] THEN
  MESON_TAC[]);;

let INDEX_SUP_NEG_GAMMAH_LE_FINRANK_ADJOIN_JQ = prove
 (`!(k:A ring) M (Hu:num->bool).
     field k /\ ring_char k = 0 /\ ~(M = 0) /\ zmod_unit_subgroup M Hu /\
     (!j. j IN Hu ==> j < M)
     ==> CARD
         (group_cosets modular_group
          {x | x IN gammaH M Hu \/ mat2_neg x IN gammaH M Hu}) <=
         extension_degree
          (subfield_generated (qexp_function_field_c k (gammaH M Hu))
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k (gammaH M Hu)) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `gammaH M Hu subgroup_of modular_group /\
    FINITE(group_cosets modular_group(gammaH M Hu)) /\ sl2_t IN gammaH M Hu /\
    {x | x IN gammaH M Hu \/ mat2_neg x IN gammaH M Hu}
    subgroup_of modular_group`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `Hu:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MAT2_TPOW_1] THEN
      MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
      UNDISCH_TAC `zmod_unit_subgroup M Hu` THEN
      SIMP_TAC[zmod_unit_subgroup];
      MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M Hu`]
    FINITE_EXTENSION_ADJOIN_JQ_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `Hu:num->bool`]
    INDEX_GAMMAH_SUP_NEG_LE_DEGREE_QEXP_FIELD) THEN
  ASM_SIMP_TAC[GAMMAH_SUP_NEG_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) (congruence_subgroup_0 M))
       SUBSET
    ring_carrier(qexp_function_field_c k (gammaH M Hu))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    REWRITE_TAC[GAMMAH_SUBSET_GAMMA0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
    DEDEKIND_PSI_LE_FINRANK_ADJOIN_JQ_QEXP_FIELD_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th ->
        ASM_REWRITE_TAC[th]);
      MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_0 M`]
        ADJOIN_JQ_SUBSET_QEXP_FUNCTION_FIELD_C) THEN
      ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z; INSERT_SUBSET] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `gammaH M Hu`; `congruence_subgroup_0 M`]
        FINITE_EXTENSION_QEXP_FIELD_SUBSET) THEN
      ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z] THEN SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 M`;
    `{x | x IN gammaH M Hu \/ mat2_neg x IN gammaH M Hu}`]
    SL2Z_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_MAT2; IN_GAMMAH;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  mat2_neg; INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG;
                  INT_DIVIDES_RNEG] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `gammaH M Hu` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M Hu`; `congruence_subgroup_0 M`]
    QEXP_FIELD_DEGREE_TOWER) THEN
  ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GAMMA0_SL2Z_ARITHMETIC] THEN
  MP_TAC(SPEC `M:num` DEDEKIND_PSI_GAMMA0_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* +-G1 has at most q - 1 cosets in +-GD: a coset is determined by the lower *)
(* right entry modulo q of its element of GD, a unit modulo q.               *)
(* ------------------------------------------------------------------------- *)

let X1X0_D_NOT_DIVISIBLE = prove
 (`!N q y. prime q /\ y IN congruence_subgroup_0 (N * q)
  ==> ~((&q:int) divides y$2$2)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_MAT2] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT; GSYM
              INT_OF_NUM_MUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&q:int) divides &1` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&q:int) divides d`; `(&N * &q:int) divides c`;
      `a * d - b * c:int = &1`] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1]]);;

let X1X0_SUP_NEG_COSETS_CARD_LE = prove
 (`!N q. ~(N = 0) /\ prime q /\ coprime(N,q)
         ==> FINITE {right_coset modular_group
                      {x | x IN congruence_subgroup_1 (N * q) \/
                           mat2_neg x IN congruence_subgroup_1 (N * q)} x |
                     x | x IN
                         congruence_subgroup_1 N INTER
                             congruence_subgroup_0 (N * q) \/
                         mat2_neg x IN
                             congruence_subgroup_1 N INTER
                                 congruence_subgroup_0 (N * q)} /\
             CARD {right_coset modular_group
                    {x | x IN congruence_subgroup_1 (N * q) \/
                         mat2_neg x IN congruence_subgroup_1 (N * q)} x |
                   x | x IN
                       congruence_subgroup_1 N INTER
                           congruence_subgroup_0 (N * q) \/
                       mat2_neg x IN
                           congruence_subgroup_1 N INTER
                               congruence_subgroup_0 (N * q)} <=
             q - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC
   `g1 =
       {x | x IN congruence_subgroup_1 (N * q) \/
        mat2_neg x IN congruence_subgroup_1 (N * q)}` THEN
  SUBGOAL_THEN `g1 subgroup_of modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "g1" THEN MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?gq. !u. 1 <= u /\ u <= q - 1
             ==> gq u IN
                 congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
                 ((gq u)$2$2 == &u) (mod &q)`
  (X_CHOOSE_THEN `gq:num->mat2` (LABEL_TAC "gq")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC X1X0_EXISTS_D THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`1 <= u`; `u <= q - 1`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset modular_group g1 x |
     x | x IN congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) \/
         mat2_neg x IN
             congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)}
                 SUBSET
    IMAGE (\u. right_coset modular_group g1 ((gq:num->mat2) u)) (1..q-1)`
  ASSUME_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (\u. right_coset modular_group g1 ((gq:num->mat2) u))
              (1..q-1)` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `CARD(IMAGE (\u. right_coset modular_group g1 ((gq:num->mat2) u))
                   (1..q-1))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN
        ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
        MP_TAC(ISPECL
         [`\u. right_coset modular_group g1 ((gq:num->mat2) u)`; `1..q-1`]
         CARD_IMAGE_LE) THEN
        REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1]]]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_NUMSEG] THEN
  X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?y. y IN congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
       (y = x \/ y = mat2_neg x)`
  (X_CHOOSE_THEN `y:mat2` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yx")))
  THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [EXISTS_TAC `x:mat2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `mat2_neg x` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `y IN congruence_subgroup_0 (N * q) /\
      y IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `y IN
           congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)`) THEN
    REWRITE_TAC[IN_INTER] THEN MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [USE_THEN "yx" MP_TAC THEN
    MP_TAC(ASSUME `y IN group_carrier modular_group`) THEN
    MESON_TAC[MAT2_NEG_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(y:mat2)$2$2`; `q:num`] INT_CONG_NUM_LT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:num` THEN
  SUBGOAL_THEN `~(u = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `y:mat2`] X1X0_D_NOT_DIVISIBLE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(&0:int == (y:mat2)$2$2) (mod &q)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= u /\ u <= q - 1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(u = 0)`; `u < q`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "gq" (MP_TAC o SPEC `u:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(gq:num->mat2) u IN
      group_carrier modular_group` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(gq:num->mat2) u IN
           congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)`) THEN
    REWRITE_TAC[IN_INTER] THEN MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_group`; `g1:mat2->bool`; `x:mat2`; `(gq:num->mat2) u`]
   RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[SL2Z_GROUP; group_div] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "g1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring y (mat2_adj ((gq:num->mat2) u)) IN
       congruence_subgroup_1 (N * q)`
  MP_TAC THENL
   [MATCH_MP_TAC X1X0_MUL_ADJ_IN_GAMMA1 THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&u:int == (y:mat2)$2$2) (mod &q)`;
      `(((gq:num->mat2) u)$2$2 == &u) (mod &q)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  USE_THEN "yx" (DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[MAT2_NEG_MUL_LEFT]);;

(* ------------------------------------------------------------------------- *)
(* The orders of j and of j - 1728 at their zeros on the field of GD are at  *)
(* least 3 and 2: a place of that field restricts to a place of the field of *)
(* Gamma_1(N), where the orders are 3 and 2, and the order above is the      *)
(* ramification index times the order below.                                 *)
(* ------------------------------------------------------------------------- *)

let ORD_TOWER_ARITH = prove
 (`!e m (a:int) z.
        0 < e /\ &0 < a /\ a = &e * z /\ (&0 < z ==> z = &m) ==> &m <= a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `&0:int < a` THEN
  ASM_REWRITE_TAC[INT_MUL_POS_LT; INT_OF_NUM_LT; LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN
  UNDISCH_TAC `0 < e` THEN SPEC_TAC(`e:num`,`e:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[LT_REFL; MULT_CLAUSES] THEN ARITH_TAC);;

let ORD_GE_THREE_TWO_X1X0 = prove
 (`!(k:B ring) (h:real->B) N q.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ 4 <= N /\ ~(q = 0)
     ==> (!w. curve_place
               (k,qexp_function_field_c k
                (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)))
               (laurent_const k) w /\
              &0 < curve_ord
                    (qexp_function_field_c k
                     (congruence_subgroup_1 N INTER
                      congruence_subgroup_0 (N * q)))
                    w (modular_jq k)
              ==> &3 <= curve_ord
                         (qexp_function_field_c k
                           (congruence_subgroup_1 N INTER
                            congruence_subgroup_0 (N * q)))
                         w (modular_jq k)) /\
         (!w. curve_place
               (k,qexp_function_field_c k
                (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)))
               (laurent_const k) w /\
              &0 < curve_ord
                    (qexp_function_field_c k
                     (congruence_subgroup_1 N INTER
                      congruence_subgroup_0 (N * q)))
                    w (ring_sub (laurent_field k) (modular_jq k)
                         (ring_of_num (laurent_field k) 1728))
              ==> &2 <= curve_ord
                         (qexp_function_field_c k
                           (congruence_subgroup_1 N INTER
                            congruence_subgroup_0 (N * q)))
                         w (ring_sub (laurent_field k) (modular_jq k)
                              (ring_of_num (laurent_field k) 1728)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `4 <= N` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `congruence_subgroup_1 N SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gd =
      congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)` THEN
      STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `congruence_subgroup_1 N`] GAMMA1_SUPERGROUP_FACTS)
  THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 N`]
         QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `gd:mat2->bool`] QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:B ring) (congruence_subgroup_1 N))
       SUBSET
    ring_carrier(qexp_function_field_c k gd)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN EXPAND_TAC "gd" THEN
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `gd:mat2->bool`; `congruence_subgroup_1 N`]
    FINITE_EXTENSION_QEXP_FIELD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th' = last(CONJUNCTS th) in
    ASSUME_TAC th' THEN
    ASSUME_TAC(MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION th') THEN
    ASSUME_TAC(MATCH_MP FINITE_IMP_FIELD_EXTENSION th')) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    ORD_EQ_THREE_TWO_LBC_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o3") (LABEL_TAC "o2")) THEN
  SUBGOAL_THEN
   `!x m. x IN
       ring_carrier(qexp_function_field_c (k:B ring) (congruence_subgroup_1 N))
           /\
          (!v. curve_place
           (k,qexp_function_field_c k (congruence_subgroup_1 N))
                           (laurent_const k) v /\
               &0 <
                   curve_ord
                       (qexp_function_field_c k (congruence_subgroup_1 N)) v x
               ==> curve_ord
                   (qexp_function_field_c k (congruence_subgroup_1 N)) v x =
                       &m)
          ==> !w. curve_place (k,qexp_function_field_c k gd)
                              (laurent_const k) w /\
                  &0 < curve_ord (qexp_function_field_c k gd) w x
                  ==> &m <= curve_ord (qexp_function_field_c k gd) w x`
  (LABEL_TAC "tower") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `v = {y | y IN ring_carrier(qexp_function_field_c (k:B ring)
                                   (congruence_subgroup_1 N)) /\
               y IN w}` THEN
    SUBGOAL_THEN
     `curve_place (k:B ring,qexp_function_field_c k (congruence_subgroup_1 N))
                  (laurent_const k) v`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:B ring`; `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 N)`;
        `qexp_function_field_c (k:B ring) gd`; `laurent_const (k:B ring)`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
       CURVE_PLACE_RESTRICT) THEN
      ASM_REWRITE_TAC[I_O_ID; I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN
         ring_carrier(qexp_function_field_c (k:B ring)
                      (congruence_subgroup_1 N))
          ==> (y IN w <=> y IN v)`
    ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 N)`;
      `qexp_function_field_c (k:B ring) gd`; `laurent_const (k:B ring)`;
      `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `v:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `x:((1->num)->B)#((1->num)->B)->bool`]
     CURVE_ORD_RESTRICT) THEN
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 N)`;
      `qexp_function_field_c (k:B ring) gd`; `laurent_const (k:B ring)`;
      `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `v:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
    W(fun (_,gl) ->
      let etm = rand(lhand gl) in
      DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ORD_TOWER_ARITH THEN
      MAP_EVERY EXISTS_TAC
       [etm;
        `curve_ord (qexp_function_field_c (k:B ring) (congruence_subgroup_1 N))
            v x`]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "tower" (MP_TAC o SPECL [`modular_jq (k:B ring)`; `3`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (laurent_field k) (modular_jq (k:B ring))
             (ring_of_num (laurent_field k) 1728) IN
    ring_carrier(qexp_function_field_c k (congruence_subgroup_1 N))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 N`]
           QEXP_FIELD_JQ_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)]) THEN
    MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 N`]
      ADJOIN_JQ_SUBSET_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(last(CONJUNCTS th))) THEN
    REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  REMOVE_THEN "tower" (MP_TAC o SPECL
   [`ring_sub (laurent_field k) (modular_jq (k:B ring))
              (ring_of_num (laurent_field k) 1728)`; `2`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The genus inequality.                                                     *)
(* ------------------------------------------------------------------------- *)

let UNR_ARITH = prove
 (`!r gx gd c n0 n1 dg i1 dc1 dcd.
        12 * gx + 6 * dc1 = i1 + 12 /\
        2 * gd + c + n0 + n1 = dg + 2 /\
        c <= dcd /\ 3 * n0 <= dg /\ 2 * n1 <= dg /\
        i1 <= r * dg /\ r * dcd <= dc1
        ==> gx + r <= r * gd + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `r * (2 * gd + c + n0 + n1) = r * (dg + 2) /\
    r * c <= r * dcd /\ r * (3 * n0) <= r * dg /\ r * (2 * n1) <= r * dg`
  MP_TAC THENL [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`12 * gx + 6 * dc1 = i1 + 12`; `i1 <= r * dg`; `r * dcd <= dc1`] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB] THEN ARITH_TAC);;

(* The statement: for M = N q with q prime, q not dividing N, and 5 <= N,    *)
(* over an algebraically closed field algebraic over the rationals.          *)

let G6_UNR = prove
 (`!(k:B ring) (h:real->B) M q.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let gx = curve_genus (k,x1_function_field_bar k h M)
                              (laurent_const k)
         and gd = curve_genus
                   (k,laurent_base_change (rational_field,k) h
                        (x1x0_function_field_c rational_field (M DIV q) M))
                   (laurent_const k) in
         gx + (q - 1) <= (q - 1) * gd + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N = M DIV q` THEN
  SUBGOAL_THEN `M = N * q` SUBST_ALL_TAC THENL
   [EXPAND_TAC "N" THEN UNDISCH_TAC `q divides M` THEN
    REWRITE_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= N` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(N,q)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides N * q)` THEN
    REWRITE_TAC[EXP_2] THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `5 <= N * q` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `N * 1` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES];
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      UNDISCH_TAC `~(q = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= N * q` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= N * q` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[x1_function_field_bar; x1_function_field; x1_function_field_c;
              x1x0_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`k:B ring`; `congruence_subgroup_1 N INTER
          congruence_subgroup_0 (N * q)`]
    QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N * q:num`]
    TWELVE_MUL_GENUS_LBC_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(LABEL_TAC "c12") THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N * q:num`; `congruence_subgroup_1 N INTER
    congruence_subgroup_0 (N * q)`]
    TWO_MUL_GENUS_ADD_CARD_FIBRES_EQ_FINRANK_ADD_TWO_OF_GAMMA1_LE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(LABEL_TAC "c11" o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N * q:num`; `congruence_subgroup_1 N INTER
    congruence_subgroup_0 (N * q)`]
    NATCARD_PLACE_ORD_NEG_LBC_LE_DOUBLE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cusp" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `q:num`]
    ORD_GE_THREE_TWO_X1X0) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `5 <= N` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q))`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `ring_0 (k:B ring)`; `3`] CURVE_ZEROS_CARD_MUL_LE) THEN
  ASM_SIMP_TAC[QEXP_FIELD_JQ_SUB_CONST; RING_0] THEN
  DISCH_THEN(LABEL_TAC "z0" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q))`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `ring_of_num (k:B ring) 1728`; `2`] CURVE_ZEROS_CARD_MUL_LE) THEN
  ASM_SIMP_TAC[QEXP_FIELD_JQ_SUB_CONST; RING_OF_NUM] THEN
  DISCH_THEN(LABEL_TAC "z1" o CONJUNCT2) THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_DOUBLE_COSETS_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dc") THEN
  SUBGOAL_THEN
   `CARD
       (group_cosets modular_group
        {x | x IN congruence_subgroup_1 (N * q) \/
         mat2_neg x IN congruence_subgroup_1 (N * q)}) <=
    (q - 1) *
    extension_degree
     (subfield_generated
       (qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)))
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      qexp_function_field_c k
          (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q))) I`
  (LABEL_TAC "deg") THENL
   [MP_TAC(SPECL [`N:num`; `q:num`] X1X0_EQ_GAMMAH) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `hu = {d | d < N * q /\ coprime(d,N * q) /\ (d == 1) (mod N)}` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o SYM))) THEN
    MP_TAC(ISPECL [`k:B ring`; `N * q:num`; `hu:num->bool`]
      INDEX_SUP_NEG_GAMMAH_LE_FINRANK_ADJOIN_JQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{x | x IN congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) \/
            mat2_neg x IN
                congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)}`;
      `{x | x IN congruence_subgroup_1 (N * q) \/
        mat2_neg x IN congruence_subgroup_1 (N * q)}`]
     SL2Z_INDEX_TOWER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN
        REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
        MP_TAC(ASSUME
         `congruence_subgroup_1 (N * q) SUBSET
             congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)`) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
        EXISTS_TAC `congruence_subgroup_1 (N * q)` THEN
        REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC SL2Z_SUP_NEG_SUBGROUP THEN
          REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
          MP_TAC(SPECL [`N * q:num`; `{1}:num->bool`]
            GAMMAH_SL2Z_ARITHMETIC) THEN
          ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
          SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC LE_MULT2 THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(SPECL [`N:num`; `q:num`] X1X0_SUP_NEG_COSETS_CARD_LE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "c12" (fun t1 -> REMOVE_THEN "c11" (fun t2 ->
  REMOVE_THEN "cusp" (fun t3 -> REMOVE_THEN "z0" (fun t4 ->
  REMOVE_THEN "z1" (fun t5 -> REMOVE_THEN "deg" (fun t6 ->
  REMOVE_THEN "dc" (fun t7 ->
    MP_TAC(end_itlist CONJ [t1; t2; t3; t4; t5; t6; t7])))))))) THEN
  MATCH_ACCEPT_TAC UNR_ARITH);;

the_interface := mg_ig_unr_saved_interface;;
type_invention_error := mg_ig_unr_saved_tie;;
