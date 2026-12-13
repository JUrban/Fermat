(* ========================================================================= *)
(* The field of modular functions of level N over the complex numbers is     *)
(* Galois over C(j) with group SL2(Z) modulo Gamma(N) and -1.                *)
(*                                                                           *)
(* kn is any field of fractions of level_n_ring N through f. SL2(Z) acts on  *)
(* the ring by translation, hence on kn by automorphisms over the constants  *)
(* (level_n_action, LEVEL_N_ACTION_EXISTS, LEVEL_N_ACTION_MUL); the action   *)
(* of gm is trivial exactly when gm or -gm lies in Gamma(N)                  *)
(* (LEVEL_N_ACTION_EQ_I: the Fricke functions separate), so the image is a   *)
(* finite group of automorphisms whose number is the index of that subgroup  *)
(* (LEVEL_N_ACTION_IMAGE_CARD). An element fixed by the action is a          *)
(* quotient of two fixed elements of the ring (the product of the            *)
(* conjugates of the denominator), and a fixed element of the ring is a      *)
(* polynomial in j by the level one Hauptmodul theorem                       *)
(* (LEVEL_N_RING_INVARIANT_IN_CJ): the fixed field is C(j)                   *)
(* (LEVEL_N_ACTION_FIXED_FIELD). Artin's theorem gives the degree and the    *)
(* Galois property; j is transcendental because it is not constant.          *)
(*                                                                           *)
(* General lemmas: FIELD_OF_FRACTIONS_PERMUTATIONS_EQ, GAMMAN_PM_SUBGROUP,   *)
(* GAMMAN_PM_ADJ, FUNCTION_INVERSE_EQ_LEMMA.                                 *)
(* ========================================================================= *)

let mg_cpx_galois_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cpx_ring.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_hauptmodul.ml";;
needs "FLT/mf_gamma0counts.ml";;

let mg_cpx_galois_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let FIELD_OF_FRACTIONS_PERMUTATIONS_EQ = prove
 (`!(r:A ring) (k:B ring) f s s'.
        field_of_fractions (r,k) f /\
        s permutes ring_carrier k /\ ring_automorphism k s /\
        s' permutes ring_carrier k /\ ring_automorphism k s' /\
        (!a. a IN ring_carrier r ==> s (f a) = s' (f a))
        ==> s = s'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (s:B->B) x = s' x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_OF_FRACTIONS_HOMS_EQ THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `k:B ring`; `f:A->B`] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism]) THEN
    ASM_SMT_TAC[field_of_fractions; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier k` THENL
   [ASM_SIMP_TAC[]; ASM_SMT_TAC[permutes]]);;

let FUNCTION_INVERSE_EQ_LEMMA = prove
 (`!(p:A->A) q q'.
        q' o q = I /\ q o q' = I ==> (p o q' = I <=> p = q)`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN MESON_TAC[]);;

let GAMMAN_PM_SUBGROUP = prove
 (`!N.
  {gm | gm IN principal_congruence_subgroup N \/
   mat2_neg gm IN principal_congruence_subgroup N}
       subgroup_of modular_group /\
       principal_congruence_subgroup N SUBSET
           {gm | gm IN principal_congruence_subgroup N \/
            mat2_neg gm IN principal_congruence_subgroup N}`,
  GEN_TAC THEN CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MP_TAC(SPEC `N:num` SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP) THEN
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MAT2_NEG_IN_SL2Z];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `gm:mat2` THEN
    SUBGOAL_THEN `mat2_neg(mat2_adj gm) = mat2_adj(mat2_neg gm)`
    SUBST1_TAC THENL
     [SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; mat2_adj; mat2_neg; INT_NEG_NEG];
      ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_RIGHT] THEN
      ASM_SIMP_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_LEFT] THEN
      ASM_SIMP_TAC[];
      DISJ1_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul integer_ring gm gm' =
           ring_matrix_mul integer_ring (mat2_neg gm) (mat2_neg gm')`
      SUBST1_TAC THENL
       [REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG];
        ASM_SIMP_TAC[]]]]);;

let GAMMAN_PM_ADJ = prove
 (`!N gm. mat2_adj gm IN principal_congruence_subgroup N \/
  mat2_neg(mat2_adj gm) IN principal_congruence_subgroup N <=>
          gm IN principal_congruence_subgroup N \/
              mat2_neg gm IN principal_congruence_subgroup N`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `N:num` GAMMAN_PM_SUBGROUP) THEN
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
  SMT_TAC[MAT2_ADJ_ADJ]);;

(* ------------------------------------------------------------------------- *)
(* The action of SL2(Z) on the field: sg gm is the automorphism that         *)
(* permutes the carrier and sends f a to f (a o gm^-1).                      *)
(* ------------------------------------------------------------------------- *)

let level_n_action = new_definition
 `level_n_action (N:num) (kn:B ring) (f:(complex->complex)->B)
                 (sg:mat2->B->B) <=>
        !gm. gm IN group_carrier modular_group
             ==> sg gm permutes ring_carrier kn /\
                 ring_automorphism kn (sg gm) /\
                 !a. a IN ring_carrier(level_n_ring N)
                     ==> sg gm (f a) =
                         f (level_n_translate (mat2_adj gm) a)`;;

let LEVEL_N_ACTION_EXISTS = prove
 (`!N (kn:B ring) f.
        field_of_fractions (level_n_ring N,kn) f
        ==> ?sg. level_n_action N kn f sg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[level_n_action] THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`level_n_ring N`; `kn:B ring`; `f:(complex->complex)->B`;
                 `level_n_translate (mat2_adj gm)`]
    FIELD_OF_FRACTIONS_AUTOMORPHISM) THEN
  ASM_SIMP_TAC[LEVEL_N_TRANSLATE_AUTOMORPHISM; MAT2_ADJ_IN_SL2Z]);;

let LEVEL_N_ACTION_MUL = prove
 (`!N (kn:B ring) f sg gm gm'.
        field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\ gm IN group_carrier modular_group /\
            gm' IN group_carrier modular_group
        ==> sg (ring_matrix_mul integer_ring gm gm') = sg gm o sg gm'`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`level_n_ring N`; `kn:B ring`; `f:(complex->complex)->B`]
   FIELD_OF_FRACTIONS_PERMUTATIONS_EQ) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; PERMUTES_COMPOSE;
               RING_AUTOMORPHISM_COMPOSE] THEN
  X_GEN_TAC `a:complex->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM; MAT2_MUL_IN_SL2Z; LEVEL_N_TRANSLATE_IN_RING;
               MAT2_ADJ_IN_SL2Z; LEVEL_N_TRANSLATE_COMPOSE; MAT2_ADJ_MUL]);;

let LEVEL_N_ACTION_EQ_I = prove
 (`!N (kn:B ring) f sg gm.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\ gm IN group_carrier modular_group
        ==>
        (sg gm = I
         <=> gm IN principal_congruence_subgroup N \/
             mat2_neg gm IN principal_congruence_subgroup N)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `gm:mat2` o
    GEN_REWRITE_RULE I [level_n_action]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism (level_n_ring N,kn) (f:(complex->complex)->B)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ONCE_REWRITE_TAC[GSYM GAMMAN_PM_ADJ] THEN
    MATCH_MP_TAC LEVEL_N_TRANSLATE_FIXES_IMP_GAMMAN THEN
    ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    ABBREV_TAC
     `x = RESTRICTION upper_halfplane (fricke_function (&a / &N,&b / &N))` THEN
    SUBGOAL_THEN `x IN ring_carrier(level_n_ring N)` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[LEVEL_N_FRICKE_IN_RING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:(complex->complex)->B) (level_n_translate (mat2_adj gm) x) = f x`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:complex->complex`) THEN
      ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[ring_monomorphism; LEVEL_N_TRANSLATE_IN_RING;
                  MAT2_ADJ_IN_SL2Z];
    MATCH_MP_TAC(ISPECL
     [`level_n_ring N`; `kn:B ring`; `f:(complex->complex)->B`]
     FIELD_OF_FRACTIONS_PERMUTATIONS_EQ) THEN
    ASM_REWRITE_TAC[PERMUTES_I; RING_AUTOMORPHISM_I; I_THM] THEN
    X_GEN_TAC `a:complex->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC LEVEL_N_TRANSLATE_EQ_SELF THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[GAMMAN_PM_ADJ]]);;

let LEVEL_N_ACTION_INVERSES = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> sg (ring_matrix_1 integer_ring) = I /\
            !gm. gm IN group_carrier modular_group
                 ==> sg gm o sg (mat2_adj gm) = I /\
                     sg (mat2_adj gm) o sg gm = I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `(ring_matrix_1 integer_ring:mat2)`]
                   LEVEL_N_ACTION_EQ_I) THEN
    ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z] THEN DISCH_THEN SUBST1_TAC THEN
    DISJ1_TAC THEN
    MP_TAC(SPEC `N:num` SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP) THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    DISCH_TAC THEN X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`] LEVEL_N_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`gm:mat2`; `mat2_adj gm`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`mat2_adj gm`; `gm:mat2`]) THEN
    ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (gm:mat2) = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `gm IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
      ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; MAT2_MUL_ADJ_RIGHT]]]);;

let LEVEL_N_ACTION_COSET = prove
 (`!N (kn:B ring) f sg gm gm'.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\ gm IN group_carrier modular_group /\
            gm' IN group_carrier modular_group
        ==> (sg gm = sg gm' <=>
             right_coset modular_group
              {gm | gm IN principal_congruence_subgroup N \/
               mat2_neg gm IN principal_congruence_subgroup N} gm =
             right_coset modular_group
              {gm | gm IN principal_congruence_subgroup N \/
               mat2_neg gm IN principal_congruence_subgroup N} gm')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`modular_group`;
                 `{gm | gm IN principal_congruence_subgroup N \/
                   mat2_neg gm IN principal_congruence_subgroup N}`;
                 `gm:mat2`; `gm':mat2`] RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[GAMMAN_PM_SUBGROUP; SL2Z_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[group_div; SL2Z_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `ring_matrix_mul integer_ring (gm:mat2)
                     (mat2_adj gm')`]
    LEVEL_N_ACTION_EQ_I) THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `gm:mat2`; `mat2_adj gm'`]
    LEVEL_N_ACTION_MUL) THEN
  ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FUNCTION_INVERSE_EQ_LEMMA THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `gm':mat2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image of the action: a finite group of automorphisms, as many as the  *)
(* right cosets of Gamma(N) with its negatives.                              *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_ACTION_IMAGE_CARD = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> FINITE (IMAGE sg (group_carrier modular_group)) /\
            CARD (IMAGE sg (group_carrier modular_group)) =
            CARD
                (group_cosets modular_group
                 {gm | gm IN principal_congruence_subgroup N \/
                  mat2_neg gm IN principal_congruence_subgroup N})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `hp =
      {gm | gm IN principal_congruence_subgroup N \/
       mat2_neg gm IN principal_congruence_subgroup N}` THEN
  SUBGOAL_THEN
   `!gm gm'. gm IN group_carrier modular_group /\
       gm' IN group_carrier modular_group
             ==> ((sg:mat2->B->B) gm = sg gm' <=>
                  right_coset modular_group hp gm =
                  right_coset modular_group hp gm')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "hp" THEN
    MATCH_MP_TAC LEVEL_N_ACTION_COSET THEN
    MAP_EVERY EXISTS_TAC [`kn:B ring`; `f:(complex->complex)->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group hp)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
    EXISTS_TAC `N:num` THEN EXPAND_TAC "hp" THEN
    ASM_REWRITE_TAC[GAMMAN_PM_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (sg:mat2->B->B) (group_carrier modular_group) =
    IMAGE (\c. sg (sl2z_coset_rep hp c)) (group_cosets modular_group hp)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `right_coset modular_group hp gm` THEN
      SUBGOAL_THEN `right_coset modular_group hp gm IN
          group_cosets modular_group hp`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_GROUP_COSETS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`hp:mat2->bool`; `right_coset modular_group hp gm`]
        SL2Z_COSET_REP) THEN
      ASM_MESON_TAC[];
      X_GEN_TAC `c:mat2->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `sl2z_coset_rep hp c` THEN
      ASM_MESON_TAC[SL2Z_COSET_REP]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:mat2->bool`; `c':mat2->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hp:mat2->bool`; `c:mat2->bool`] SL2Z_COSET_REP) THEN
  MP_TAC(SPECL [`hp:mat2->bool`; `c':mat2->bool`] SL2Z_COSET_REP) THEN
  ASM_SMT_TAC[]);;

let LEVEL_N_ACTION_IMAGE_SUBGROUP = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> (IMAGE sg (group_carrier modular_group)) subgroup_of
            symmetric_group (ring_carrier kn) /\
            (!s. s IN IMAGE sg (group_carrier modular_group)
             ==> ring_automorphism kn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [level_n_action]) THEN
  REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP; SUBSET; FORALL_IN_IMAGE;
              FORALL_IN_IMAGE_2; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
    ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z];
    X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `mat2_adj gm` THEN ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
    MATCH_MP_TAC INVERSE_UNIQUE_o THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_matrix_mul integer_ring (gm:mat2) (gm':mat2)` THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z]]);;

(* ------------------------------------------------------------------------- *)
(* Functions on the upper half plane that restrict to elements of the ring   *)
(* whose images lie in C(j): constants, j, sums, products, polynomials in j. *)
(* ------------------------------------------------------------------------- *)

let level_n_cj = new_definition
 `level_n_cj (N:num) (kn:B ring) (f:(complex->complex)->B)
             (u:complex->complex) <=>
        RESTRICTION upper_halfplane u IN ring_carrier(level_n_ring N) /\
        f (RESTRICTION upper_halfplane u) IN
        ring_carrier
         (subfield_generated kn
           (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)))`;;

let LEVEL_N_CJ_CONST = prove
 (`!N (kn:B ring) f c.
        field_of_fractions (level_n_ring N,kn) f
        ==> level_n_cj N kn f (\z. c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[level_n_cj; GSYM level_n_const; LEVEL_N_CONST_IN_RING] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; LEVEL_N_CONST_IN_RING];
    REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_UNIV; o_THM] THEN MESON_TAC[]]);;

let LEVEL_N_CJ_JINV = prove
 (`!N (kn:B ring) f.
        field_of_fractions (level_n_ring N,kn) f
        ==> level_n_cj N kn f klein_j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[level_n_cj; GSYM level_n_jgen; LEVEL_N_JGEN_IN_RING] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  REWRITE_TAC[IN_INSERT] THEN
  ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER; LEVEL_N_JGEN_IN_RING]);;

let LEVEL_N_CJ_ADD_MUL = prove
 (`!N (kn:B ring) f u v.
        field_of_fractions (level_n_ring N,kn) f /\
        level_n_cj N kn f u /\ level_n_cj N kn f v
        ==> level_n_cj N kn f (\z. u z + v z) /\
            level_n_cj N kn f (\z. u z * v z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[level_n_cj] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION upper_halfplane (\z. (u:complex->complex) z + v z) =
    ring_add (level_n_ring N) (RESTRICTION upper_halfplane u)
        (RESTRICTION upper_halfplane v) /\
    RESTRICTION upper_halfplane (\z. (u:complex->complex) z * v z) =
    ring_mul (level_n_ring N) (RESTRICTION upper_halfplane u)
        (RESTRICTION upper_halfplane v)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[LEVEL_N_RING_CLAUSES; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (level_n_ring N,kn) (f:(complex->complex)->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[RING_ADD_IN_SUBFIELD_GENERATED;
               RING_MUL_IN_SUBFIELD_GENERATED]);;

let LEVEL_N_CJ_POW = prove
 (`!N (kn:B ring) f k.
        field_of_fractions (level_n_ring N,kn) f
        ==> level_n_cj N kn f (\z. klein_j z pow k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow] THEN
  ASM_SIMP_TAC[LEVEL_N_CJ_CONST] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`; `klein_j`;
                 `\z. klein_j z pow k`] LEVEL_N_CJ_ADD_MUL) THEN
  ASM_SIMP_TAC[LEVEL_N_CJ_JINV]);;

let LEVEL_N_CJ_VSUM = prove
 (`!N (kn:B ring) f c m.
        field_of_fractions (level_n_ring N,kn) f
        ==> level_n_cj N kn f (\z. vsum (0..m) (\i. c i * klein_j z pow i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
  SUBGOAL_THEN
   `!i. level_n_cj N (kn:B ring) f (\z. (c:num->complex) i * klein_j z pow i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `\z:complex. (c:num->complex) i`; `\z. klein_j z pow i`]
      LEVEL_N_CJ_ADD_MUL) THEN
    ASM_SIMP_TAC[LEVEL_N_CJ_CONST; LEVEL_N_CJ_POW];
    ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `\z. vsum (0..m) (\i. (c:num->complex) i * klein_j z pow i)`;
                 `\z. (c:num->complex) (SUC m) * klein_j z pow (SUC m)`]
    LEVEL_N_CJ_ADD_MUL) THEN
  ASM_SIMP_TAC[]);;

let LEVEL_N_RING_INVARIANT_IN_CJ = prove
 (`!N (kn:B ring) f x.
        field_of_fractions (level_n_ring N,kn) f /\
        x IN ring_carrier(level_n_ring N) /\
        (!gm. gm IN group_carrier modular_group ==> level_n_translate gm x = x)
        ==> f x IN
            ring_carrier
             (subfield_generated kn
               (f level_n_jgen INSERT
                IMAGE (f o level_n_const) (:complex)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `x:complex->complex`]
    LEVEL_N_RING_POLE_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(SPECL [`m:num`; `x:complex->complex`]
    (CONJUNCT1 LEVELONE_HAUPTMODUL_PACKAGE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LEVEL_N_RING_HOLOMORPHIC];
      MAP_EVERY X_GEN_TAC [`gm:mat2`; `z:complex`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `gm:mat2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `z:complex`) THEN
      ASM_SIMP_TAC[LEVEL_N_TRANSLATE_APPLY]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex`) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `c:num->complex`; `m:num`] LEVEL_N_CJ_VSUM) THEN
  ASM_REWRITE_TAC[level_n_cj] THEN
  SUBGOAL_THEN
   `RESTRICTION upper_halfplane (\z. vsum (0..m) (\i. c i * klein_j z pow i)) =
       x`
   (fun th -> SIMP_TAC[th]) THEN
  TRANS_TAC EQ_TRANS `RESTRICTION upper_halfplane (x:complex->complex)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION_EXTENSION];
    ASM_MESON_TAC[LEVEL_N_RING_RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Products over the image of the action: the norm of an element of the      *)
(* ring is the image of an element of the ring, fixed by the action, and a   *)
(* multiple of the element.                                                  *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_ACTION_ORBIT_PRODUCT = prove
 (`!N (kn:B ring) f sg t b.
        field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\
        t SUBSET IMAGE sg (group_carrier modular_group) /\
            b IN ring_carrier(level_n_ring N)
        ==> ?p. p IN ring_carrier(level_n_ring N) /\
                ring_product kn t (\s. s (f b)) = f p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (level_n_ring N,kn) (f:(complex->complex)->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kn:B ring`;
    `\y:B. ?p. p IN ring_carrier(level_n_ring N) /\
               y = (f:(complex->complex)->B) p`;
    `\s:B->B. s ((f:(complex->complex)->B) b)`;
    `t:(B->B)->bool`] RING_PRODUCT_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_1 (level_n_ring N)` THEN
    ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `p:complex->complex` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `q:complex->complex` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `ring_mul (level_n_ring N) p q` THEN
    ASM_SIMP_TAC[RING_MUL] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:B->B) IN
        IMAGE sg (group_carrier modular_group)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `level_n_translate (mat2_adj gm) b` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN
    ASM_SIMP_TAC[LEVEL_N_TRANSLATE_IN_RING; MAT2_ADJ_IN_SL2Z]]);;

let LEVEL_N_ACTION_FIXED_RING_ELEMENT = prove
 (`!N (kn:B ring) f sg a.
        field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\
        a IN ring_carrier(level_n_ring N) /\
        (!gm. gm IN group_carrier modular_group ==> sg gm (f a) = f a)
        ==> f a IN
            ring_carrier
             (subfield_generated kn
               (f level_n_jgen INSERT
                IMAGE (f o level_n_const) (:complex)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_RING_INVARIANT_IN_CJ THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) (level_n_translate gm a) = f a`
  MP_TAC THENL
   [ASM_MESON_TAC[MAT2_ADJ_ADJ; MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  ASM_SMT_TAC[field_of_fractions; ring_monomorphism;
                LEVEL_N_TRANSLATE_IN_RING]);;

let FIELD_MUL_DIV_CANCEL = prove
 (`!r (x:A) y.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~(y = ring_0 r)
        ==> ring_mul r (ring_mul r x y) (ring_inv r y) = x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

let RING_MUL_SWAP_LEMMA = prove
 (`!r (x:A) b p.
        x IN ring_carrier r /\ b IN ring_carrier r /\ p IN ring_carrier r
        ==> ring_mul r (ring_mul r b x) p = ring_mul r x (ring_mul r b p)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_mul r b (ring_mul r x p):A` THEN
  ASM_MESON_TAC[RING_MUL_AC; RING_MUL]);;

let LEVEL_N_ACTION_NORM = prove
 (`!N (kn:B ring) f sg b.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\
        b IN ring_carrier(level_n_ring N) /\ ~(b = ring_0 (level_n_ring N))
        ==> ?b1 p1. b1 IN ring_carrier(level_n_ring N) /\
                    p1 IN ring_carrier(level_n_ring N) /\
                    ~(f b1 = ring_0 kn) /\
                    f b1 = ring_mul kn (f b) (f p1) /\
                    !gm. gm IN group_carrier modular_group
                        ==> sg gm (f b1) = f b1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_IMAGE_CARD) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!gm. gm IN group_carrier modular_group
      ==> (sg:mat2->B->B) gm IN IMAGE sg (group_carrier modular_group)`
  MP_TAC THENL [SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `IMAGE (sg:mat2->B->B)
                     (group_carrier modular_group)`;
                 `b:complex->complex`] LEVEL_N_ACTION_ORBIT_PRODUCT) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `IMAGE (sg:mat2->B->B)
                     (group_carrier modular_group) DELETE I`;
                 `b:complex->complex`] LEVEL_N_ACTION_ORBIT_PRODUCT) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; DELETE_SUBSET] THEN
  ABBREV_TAC `gg = IMAGE (sg:mat2->B->B) (group_carrier modular_group)` THEN
  ABBREV_TAC
   `bn = ring_product kn gg (\s:B->B. s ((f:(complex->complex)->B) b))` THEN
  ABBREV_TAC
   `prd = ring_product kn (gg DELETE I)
           (\s:B->B. s ((f:(complex->complex)->B) b))` THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:complex->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:complex->complex` STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `field (kn:B ring) /\
    ring_homomorphism (level_n_ring N,kn) (f:(complex->complex)->B) /\
    ring_monomorphism (level_n_ring N,kn) f`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) b IN ring_carrier kn /\ ~(f b = ring_0 kn)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_monomorphism (level_n_ring N,kn) (f:(complex->complex)->B)` THEN
    REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(I:B->B) IN gg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(gg:(B->B)->bool) subgroup_of symmetric_group (ring_carrier kn)` THEN
    SIMP_TAC[subgroup_of; SYMMETRIC_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kn:B ring`; `gg:(B->B)->bool`] ARTIN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `bn = ring_mul kn ((f:(complex->complex)->B) b) prd`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["bn"; "prd"] THEN
    SUBGOAL_THEN `(gg:(B->B)->bool) = I INSERT (gg DELETE I)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; I_THM; IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bn:B = ring_0 kn)` ASSUME_TAC THENL
   [EXPAND_TAC "bn" THEN
    MP_TAC(ISPECL [`kn:B ring`; `gg:(B->B)->bool`;
                   `\s:B->B. s ((f:(complex->complex)->B) b)`]
      INTEGRAL_DOMAIN_PRODUCT_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `s:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `ring_monomorphism (kn,kn) (s:B->B)` MP_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s:B->B. s IN gg ==> s (bn:B) = bn` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:B->B`;
      `subfield_generated kn (fixed_field kn (gg:(B->B)->bool))`;
      `kn:B ring`; `(f:(complex->complex)->B) b`]
     GALOIS_PRODUCT_IN_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b1:complex->complex`; `p1:complex->complex`] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    type_of(lhand(concl th)) = `:B`))) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fixed field of the action is C(j).                                    *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_ACTION_FIXED_FIELD = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> fixed_field kn (IMAGE sg (group_carrier modular_group)) =
            ring_carrier
             (subfield_generated kn
               (f level_n_jgen INSERT
                IMAGE (f o level_n_const) (:complex)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (kn:B ring) /\
    ring_homomorphism (level_n_ring N,kn) (f:(complex->complex)->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_FIXED_FIELD; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [field_of_fractions]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:complex->complex`
     (X_CHOOSE_THEN `b:complex->complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `b:complex->complex`]
      LEVEL_N_ACTION_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:complex->complex`
     (X_CHOOSE_THEN `p1:complex->complex` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `a1 = ring_mul (level_n_ring N) a p1` THEN
    SUBGOAL_THEN `a1 IN ring_carrier(level_n_ring N)` ASSUME_TAC THENL
     [EXPAND_TAC "a1" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:(complex->complex)->B) a IN ring_carrier kn /\
      f b IN ring_carrier kn /\ f p1 IN ring_carrier kn /\
      f b1 IN ring_carrier kn /\ f a1 IN ring_carrier kn`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:(complex->complex)->B) a1 = ring_mul kn x (f b1)`
    ASSUME_TAC THENL
     [EXPAND_TAC "a1" THEN
      TRANS_TAC EQ_TRANS
       `ring_mul kn ((f:(complex->complex)->B) a) (f p1)` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
      UNDISCH_THEN `ring_mul kn ((f:(complex->complex)->B) b) x = f a`
       (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SWAP_LEMMA THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_THEN
     `(f:(complex->complex)->B) b1 = ring_mul kn (f b) (f p1)`
     (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!gm. gm IN group_carrier modular_group
           ==> (sg:mat2->B->B) gm ((f:(complex->complex)->B) a1) = f a1`
    ASSUME_TAC THENL
     [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_homomorphism (kn,kn) ((sg:mat2->B->B) gm)`
      ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN
        ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:(complex->complex)->B) a1 IN
      ring_carrier
       (subfield_generated kn
         (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex))) /\
      f b1 IN
      ring_carrier
       (subfield_generated kn
         (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_THEN `(f:(complex->complex)->B) a1 = ring_mul kn x (f b1)`
       (K ALL_TAC) THEN
      CONJ_TAC THEN MATCH_MP_TAC LEVEL_N_ACTION_FIXED_RING_ELEMENT THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `sg:mat2->B->B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x = ring_mul kn ((f:(complex->complex)->B) a1) (ring_inv kn (f b1))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FIELD_MUL_DIV_CANCEL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kn:B ring`;
      `(f:(complex->complex)->B) level_n_jgen INSERT
       IMAGE (f o level_n_const) (:complex)`;
      `(f:(complex->complex)->B) b1`] RING_INV_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_INV THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_UNIV;
                  IN_FIXED_FIELD; o_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN
      ASM_SIMP_TAC[LEVEL_N_JGEN_IN_RING; LEVEL_N_CONST_IN_RING;
                   LEVEL_N_TRANSLATE_CLAUSES; MAT2_ADJ_IN_SL2Z] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; LEVEL_N_JGEN_IN_RING;
                    LEVEL_N_CONST_IN_RING];
      MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN
      ASM_SIMP_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM]]]);;

(* ------------------------------------------------------------------------- *)
(* The constants, and j is transcendental over them.                         *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_CONST_MONOMORPHISM = prove
 (`!N. ring_monomorphism (complex_ring,level_n_ring N) level_n_const`,
  GEN_TAC THEN REWRITE_TAC[ring_monomorphism; RING_HOMOMORPHISM] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
              LEVEL_N_CONST_IN_RING; LEVEL_N_RING_CLAUSES] THEN
  REWRITE_TAC[level_n_const; RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION];
    SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`] THEN
    DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]]);;

let LEVEL_N_CONST_FIELD_EXTENSION = prove
 (`!N (kn:B ring) f.
        field_of_fractions (level_n_ring N,kn) f
        ==> field_extension (complex_ring,kn) (f o level_n_const)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[field_extension; FIELD_COMPLEX_RING] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `level_n_ring N` THEN
  REWRITE_TAC[LEVEL_N_CONST_MONOMORPHISM] THEN
  ASM_SMT_TAC[field_of_fractions]);;

let LEVEL_N_JGEN_TRANSCENDENTAL = prove
 (`!N (kn:B ring) f.
        field_of_fractions (level_n_ring N,kn) f
        ==> transcendental_over (complex_ring,kn) (f o level_n_const)
                                (f level_n_jgen)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism (level_n_ring N,kn) (f:(complex->complex)->B)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  MATCH_MP_TAC TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED THEN
  REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LEVEL_N_CONST_FIELD_EXTENSION];
    ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; LEVEL_N_JGEN_IN_RING];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `level_n_jgen = level_n_const c` MP_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism; LEVEL_N_JGEN_IN_RING;
                  LEVEL_N_CONST_IN_RING];
    ALL_TAC] THEN
  REWRITE_TAC[level_n_jgen; level_n_const; RESTRICTION_EXTENSION] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `c + Cx(&1)` KLEIN_J_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let LEVEL_N_EXISTS_MONOIDHOM_ALGEQUIV_FIXED_FIELD_EQ_ADJOIN = prove
 (`!N (kn:B ring) (f:(complex->complex)->B).
     ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f
     ==>
     (!gm fn. gm IN group_carrier modular_group /\
      fn IN ring_carrier(level_n_ring N)
                 ==> level_n_translate gm fn IN
                     ring_carrier(level_n_ring N)) /\
         ?sg. (!gm. gm IN group_carrier modular_group
                    ==> sg gm IN group_carrier
                          (galois_group (complex_ring,kn)
                                        (f o level_n_const))) /\
              (!gm gm'. gm IN group_carrier modular_group /\
               gm' IN group_carrier modular_group
                        ==> sg (ring_matrix_mul integer_ring gm gm') =
                            sg gm o sg gm') /\
              (!gm fn. gm IN group_carrier modular_group /\
               fn IN ring_carrier(level_n_ring N)
                      ==> sg gm (f fn) =
                          f (level_n_translate (mat2_adj gm) fn)) /\
              (!gm. gm IN group_carrier modular_group
                    ==> (sg gm = I <=>
                         gm IN principal_congruence_subgroup N \/
                             mat2_neg gm IN principal_congruence_subgroup N))
                                 /\
              {x | x IN ring_carrier kn /\
                   !gm. gm IN group_carrier modular_group ==> sg gm x = x} =
              ring_carrier
               (subfield_generated kn
                 (f level_n_jgen INSERT
                  IMAGE (f o level_n_const) (:complex))) /\
              transcendental_over (complex_ring,kn) (f o level_n_const)
                (f level_n_jgen) /\
              finite_extension
               (subfield_generated kn
                 (f level_n_jgen INSERT
                  IMAGE (f o level_n_const) (:complex)),kn) I /\
              extension_degree
               (subfield_generated kn
                 (f level_n_jgen INSERT
                  IMAGE (f o level_n_const) (:complex)),kn) I =
              CARD
                  (group_cosets modular_group
                   {gm | gm IN principal_congruence_subgroup N \/
                    mat2_neg gm IN principal_congruence_subgroup N}) /\
              galois_extension
               (subfield_generated kn
                 (f level_n_jgen INSERT
                  IMAGE (f o level_n_const) (:complex)),kn) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SIMP_TAC[LEVEL_N_TRANSLATE_IN_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_ACTION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `sg:mat2->B->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_FIXED_FIELD) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_IMAGE_CARD) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
         [`kn:B ring`; `IMAGE (sg:mat2->B->B) (group_carrier modular_group)`]
    ARTIN_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN
    ASM_SIMP_TAC[LEVEL_N_CONST_IN_RING; LEVEL_N_TRANSLATE_CLAUSES;
                 MAT2_ADJ_IN_SL2Z];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_ACTION_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`N:num`; `kn:B ring`; `f:(complex->complex)->B`] THEN
    ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[level_n_action]) THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_ACTION_EQ_I THEN
    MAP_EVERY EXISTS_TAC [`kn:B ring`; `f:(complex->complex)->B`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t ->
             is_const t && fst(dest_const t) = "fixed_field"))
          (lhand(concl th)))) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_FIXED_FIELD; FORALL_IN_IMAGE];
    MATCH_MP_TAC LEVEL_N_JGEN_TRANSCENDENTAL THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

the_interface := mg_cpx_galois_saved_interface;;
type_invention_error := mg_cpx_galois_saved_tie;;
