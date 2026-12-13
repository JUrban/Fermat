(* ========================================================================= *)
(* The degrees of the Hecke embeddings of X_H(M) and of X_1(M).              *)
(*                                                                           *)
(* For a subgroup G of SL2(Z) between Gamma_1(M) and Gamma_0(M) and a prime  *)
(* l the index of G INTER Gamma_0(M l) in G is l when l divides M and l + 1  *)
(* otherwise (RELINDEX_INTER_GAMMA0_MUL_PRIME: the cosets of Gamma_0(M l)    *)
(* in Gamma_0(M) all meet Gamma_1(M)). Over the complex numbers the degree   *)
(* of the q-expansion function field of Gamma_H(M) INTER Gamma_0(M l) over   *)
(* that of Gamma_H(M) is at most this index and, since the field holds       *)
(* j(q^(M l)), at least this index; the degree of the inclusion is the same  *)
(* over every field with a homomorphism from the rationals. Hence the        *)
(* degree of the first Hecke embedding: FINRANK_ALONG_HECKE_ALPHA_H_BAR,     *)
(* FINRANK_ALONG_HECKE_ALPHA_ONE_BAR, and the lower bound over the           *)
(* rationals LE_RELRANK_XH_FUNCTION_FIELD_XH_TOP_FUNCTION_FIELD_C_OF_NOT_DVD.*)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

let mg_ops_degree_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_inputs_h.ml";;
type_invention_error := true;;

let mg_ops_degree_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The index of G INTER Gamma_0(M l) in G.                                   *)
(* ------------------------------------------------------------------------- *)

(* The number of cosets of Gamma_0(N p) in Gamma_0(N), p prime.              *)

let GAMMA0_RELINDEX_MUL_PRIME = prove
 (`!N p. ~(N = 0) /\ prime p
         ==> CARD
             {right_coset modular_group (congruence_subgroup_0 (N * p)) gg |
                   gg | gg IN congruence_subgroup_0 N} =
             (if p divides N then p else p + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N * p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
  `~(CARD (group_cosets modular_group (congruence_subgroup_0 N)) = 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `right_coset modular_group (congruence_subgroup_0 N)
        (ring_matrix_1 integer_ring)` THEN
    MATCH_MP_TAC RIGHT_COSET_IN_GAMMA0_COSETS THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`modular_group`; `congruence_subgroup_0 (N * p)`;
          `congruence_subgroup_0
          N`]
         CARD_RIGHT_COSETS_TOWER) THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SL2Z_GROUP; GSYM group_cosets]
  THEN
  ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; GAMMA0_MONO;
               DIVIDES_RMUL;
               DIVIDES_REFL] THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GAMMA0_INDEX_TOWER; EQ_MULT_LCANCEL] THEN
  MESON_TAC[]);;

(* Every coset of Gamma_0(L l) in Gamma_0(L) meets Gamma_1(L).               *)

let GAMMA0_MUL_COSET_MEETS_GAMMA1 = prove
 (`!L l k. ~(L = 0) /\ prime l /\ k IN congruence_subgroup_0 L
           ==> ?gh. gh IN congruence_subgroup_0 (L * l) /\
               ring_matrix_mul integer_ring gh k IN congruence_subgroup_1 L`,
  REPEAT GEN_TAC THEN SPEC_TAC(`k:mat2`,`k:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `l:num`; `a:int`] EXISTS_COPRIME_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`a * d - b * c:int = &1`; `(&L:int) divides c`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?f:int. (&e * f == &1) (mod &(L * l))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(e:num,L * l)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`L * l:num`; `f:int`; `&0:int`; `&0:int`; `&e:int`]
         SL2Z_MOD_SURJECTIVE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(&e * f:int == &1) (mod &(L * l))` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` MP_TAC) THEN
  SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN REWRITE_TAC[FORALL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; IN_MODULAR_GROUP_MAT2] THEN
  STRIP_TAC THEN
  EXISTS_TAC `(ring_mat2 a' b' c' d':mat2)` THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; IN_GAMMA1;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`a * d - b * c:int = &1`; `(&L:int) divides c`;
    `(&e:int == a) (mod &L)`; `(&e * f:int == &1) (mod &(L * l))`;
    `a' * d' - b' * c':int = &1`; `(a':int == f) (mod &(L * l))`;
    `(b':int == &0) (mod &(L * l))`; `(c':int == &0) (mod &(L * l))`;
    `(d':int == &e) (mod &(L * l))`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

(* The index of G INTER Gamma_0(M l) in G, for G between Gamma_1(M) and      *)
(* Gamma_0(M): the cosets correspond to those of Gamma_0(M l) in Gamma_0(M). *)

let RELINDEX_INTER_GAMMA0_MUL_PRIME = prove
 (`!M G l.
     ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\
     G SUBSET congruence_subgroup_0 M /\ prime l
     ==>
     CARD(IMAGE
          (right_coset modular_group (G INTER congruence_subgroup_0 (M * l)))
              G) =
         (if l divides M then l else l + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(M * l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `G SUBSET group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS; GAMMA0_SUBSET_SL2Z]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `l:num`] GAMMA0_RELINDEX_MUL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{right_coset modular_group (congruence_subgroup_0 (M * l)) gg | gg | gg IN
     congruence_subgroup_0 M} =
    IMAGE (right_coset modular_group (congruence_subgroup_0 (M * l))) G`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:mat2` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:mat2`]
        GAMMA0_MUL_COSET_MEETS_GAMMA1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `gh:mat2` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_matrix_mul integer_ring (gh:mat2) (k:mat2)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      MP_TAC(ISPECL
             [`congruence_subgroup_0 (M * l)`; `k:mat2`; `ring_matrix_mul
              integer_ring (gh:mat2) (k:mat2)`]
        SL2Z_COSET_EQ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
        ASM_MESON_TAC[GAMMA0_IN_SL2Z; GAMMA1_SUBSET_SL2Z; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `gh IN congruence_subgroup_0 (M * l)` THEN
      UNDISCH_TAC `k IN congruence_subgroup_0 M` THEN
      SPEC_TAC(`k:mat2`,`k:mat2`) THEN SPEC_TAC(`gh:mat2`,`gh:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INTEGER_MATRIX_MUL_MAT2; mat2_adj] THEN
      REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`a' * d' - b' * c':int = &1`; `a * d - b * c:int = &1`] THEN
        CONV_TAC INT_RING;
        UNDISCH_TAC `(&(M * l):int) divides c` THEN
        CONV_TAC INTEGER_RULE];
      X_GEN_TAC `gg:mat2` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `gg:mat2` THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_EQ_FIBRES THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_cosets modular_group (congruence_subgroup_0 (M * l))`
    THEN
    ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_cosets; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier modular_group /\
      y IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring x (mat2_adj y) IN
      (G:mat2->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`; `x:mat2`; `mat2_adj y`]
      IN_SUBGROUP_MUL) THEN
    MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`; `y:mat2`]
      IN_SUBGROUP_INV) THEN
    ASM_SIMP_TAC[SL2Z_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ; SUBGROUP_OF_INTER;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               IN_INTER]);;

(* ------------------------------------------------------------------------- *)
(* The degree over the complex numbers is the index.                         *)
(* ------------------------------------------------------------------------- *)

let XH_HECKE_ALPHA_DEGREE_C = prove
 (`!M (H:int->bool) l.
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime l
     ==> finite_extension
          (qexp_function_field_c complex_ring (gammaH M {n | &n IN H}),
           qexp_function_field_c complex_ring
             (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * l))) I /\
         extension_degree
          (qexp_function_field_c complex_ring (gammaH M {n | &n IN H}),
           qexp_function_field_c complex_ring
             (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * l))) I =
         (if l divides M then l else l + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(M * l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)}` ASSUME_TAC THENL
   [ASM_MESON_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  ABBREV_TAC `G = gammaH M {n | &n IN (H:int->bool)}` THEN
  SUBGOAL_THEN
   `G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G /\
       G SUBSET congruence_subgroup_0 M /\
    (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[GAMMAH_SUBGROUP; GAMMA1_SUBSET_GAMMAH;
                 GAMMAH_SUBSET_GAMMA0; MAT2_TPOW_IN_GAMMAH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    QEXP_FUNCTION_FIELD_C_GAMMAH_DEGREE_LE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M:num`; `G:mat2->bool`; `l:num`]
    RELINDEX_INTER_GAMMA0_MUL_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `M * l:num`;
    `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
     int_form_ratios_c complex_ring (G INTER congruence_subgroup_0 (M * l))`]
   REL_INDEX_GAMMA0_LE_EXTENSION_DEGREE_C) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; ETA_AX] THEN
  SUBGOAL_THEN `congruence_subgroup_0 (M * l) INTER G =
      G INTER congruence_subgroup_0 (M * l)`
  SUBST1_TAC THENL [MATCH_ACCEPT_TAC INTER_COMM; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT;
               FIELD_COMPLEX_RING] THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_COMPLEX_RING];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
      REWRITE_TAC[INTER_SUBSET];
      MP_TAC(ISPECL [`complex_ring`; `G INTER congruence_subgroup_0 (M * l)`]
        QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC QEXPAND_MODULAR_JQ_IN_INT_FORM_RATIOS_C THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING; INTER_SUBSET]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (dest_binary "<=") o concl)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[LE_ANTISYM]);;

(* ------------------------------------------------------------------------- *)
(* The degree of an inclusion of q-expansion function fields is the same     *)
(* over every field with a homomorphism from the rationals.                  *)
(* ------------------------------------------------------------------------- *)

let QEXP_FUNCTION_FIELD_C_BASE_CHANGE_DEGREE = prove
 (`!(k:B ring) (h:real->B) G G'.
     field k /\ ring_homomorphism(rational_field,k) h /\ G' SUBSET G
     ==> extension_degree
          (qexp_function_field_c k G,qexp_function_field_c k G') I =
         extension_degree
          (qexp_function_field_c rational_field G,
           qexp_function_field_c rational_field G') I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
     int_form_ratios_c rational_field (G:mat2->bool)`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
     int_form_ratios_c rational_field (G':mat2->bool)`]
   LAURENT_BASE_CHANGE_EXTENSION_DEGREE) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!Ga. IMAGE (laurent_const rational_field) (ring_carrier rational_field)
         UNION int_form_ratios_c rational_field Ga SUBSET
         ring_carrier(laurent_field rational_field)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT;
             FIELD_RATIONAL_FIELD] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_RATIONAL_FIELD];
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN ASM_REWRITE_TAC[]]);;

(* The degree of the field of Gamma_H(M) INTER Gamma_0(M l) over the field   *)
(* of Gamma_H(M), over every field.                                          *)

let XH_HECKE_ALPHA_DEGREE = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ prime l
     ==> extension_degree
          (qexp_function_field_c k (gammaH M {n | &n IN H}),
           qexp_function_field_c k
             (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * l))) I =
         (if l divides M then l else l + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * l)`]
    QEXP_FUNCTION_FIELD_C_BASE_CHANGE_DEGREE) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`;
                 `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * l)`]
    QEXP_FUNCTION_FIELD_C_BASE_CHANGE_DEGREE) THEN
  REWRITE_TAC[INTER_SUBSET; FIELD_COMPLEX_RING] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[XH_HECKE_ALPHA_DEGREE_C]);;

(* The same for Gamma_1(M): the case of the trivial subgroup.                *)

let X1_HECKE_ALPHA_DEGREE = prove
 (`!(k:B ring) (h:real->B) M l.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     prime l
     ==> extension_degree
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))) I
                   =
         (if l divides M then l else l + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `{&1:int}`; `l:num`]
    XH_HECKE_ALPHA_DEGREE) THEN
  SUBGOAL_THEN `{n | &n IN {&1:int}} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The degrees of the first Hecke embedding.                                 *)
(* ------------------------------------------------------------------------- *)

let FINRANK_ALONG_HECKE_ALPHA_H_BAR = prove
 (`!(L:B ring) (h:real->B) M (H:int->bool) l.
     field L /\ ring_homomorphism (rational_field,L) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime l /\ ~(l divides M)
     ==> extension_degree
          (laurent_base_change (rational_field,L) h (xh_function_field M H),
           laurent_base_change (rational_field,L) h
             (xh_top_function_field_c rational_field M H (M * l)))
          (hecke_alpha_h_bar L M H l) = l + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_alpha_h_bar (L:B ring) M H l = I` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_h_bar; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c;
              xh_top_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    XH_HECKE_ALPHA_DEGREE) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_ops_degree_saved_interface;;
type_invention_error := mg_ops_degree_saved_tie;;
