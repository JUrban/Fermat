(* ========================================================================= *)
(* The inputs of the Hecke and diamond correspondences of X_1(M).            *)
(*                                                                           *)
(* For a field k with a ring homomorphism h from the rationals, M nonzero    *)
(* and l nonzero, the two degeneracy maps from the function field of X_1(M)  *)
(* over k to the field of Gamma_1(M) INTER Gamma_0(M l) (the inclusion and   *)
(* the map q |-> q^l) are finite, hence separable in characteristic 0, so    *)
(* the fundamental identity holds along the second and principal divisors    *)
(* push forward to principal divisors along the first:                       *)
(* hecke_inputs_one_along k h M l (HECKE_INPUTS_ONE_ALONG_FIELD). With the   *)
(* diamond automorphisms and their base changes this gives the inputs of     *)
(* all the operators on J_1(M) (HECKE_DIAMOND_INPUTS_ALL), so that the Hecke *)
(* operator of J_1(M) at every prime is the correspondence and not the zero  *)
(* map (HECKE_OPERATOR_ONE_ALONG_EQ_PIC0).                                   *)
(*                                                                           *)
(* The first section is general: finiteness of the inclusion and of the      *)
(* q-expansion map between the q-expansion function fields of two subgroups  *)
(* of SL2(Z) that contain a principal congruence subgroup and the            *)
(* translation, and the two inputs of a correspondence from finiteness in    *)
(* characteristic 0.                                                         *)
(* ========================================================================= *)

let mg_ops_inputs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/xhdiamondcomm.ml";;
needs "FLT/modcurve_x1bar.ml";;
type_invention_error := true;;

let mg_ops_inputs_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Function fields of congruence type.                                       *)
(* ------------------------------------------------------------------------- *)

(* The inclusion of the q-expansion function fields of G' inside G is a      *)
(* finite extension, when both contain a principal congruence subgroup and   *)
(* the translation.                                                          *)

let QEXP_FUNCTION_FIELD_C_FINITE_INCLUSION = prove
 (`!(k:B ring) (h:real->B) G G' N N'.
     field k /\ ring_homomorphism(rational_field,k) h /\
     G subgroup_of modular_group /\ ~(N = 0) /\
         principal_congruence_subgroup N SUBSET G /\
     sl2_t IN G /\
     G' subgroup_of modular_group /\ ~(N' = 0) /\
         principal_congruence_subgroup N' SUBSET G' /\
     sl2_t IN G' /\ G' SUBSET G
     ==> finite_extension
          (qexp_function_field_c k G,qexp_function_field_c k G') I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `qexp_function_field_c (k:B ring) G'`;
    `laurent_const (k:B ring)`; `laurent_const (k:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`]
   CURVE_MAP_FINITE_OF_TRANSCENDENTAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_SIMP_TAC[LAURENT_FIELD; GSYM QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`; `N:num`]
      QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `N':num`] THEN
    ASM_REWRITE_TAC[]]);;

(* The map q |-> q^m from the q-expansion function field of G into that of   *)
(* G' is a finite extension, under the entrywise condition on G and G'.      *)

let QEXP_FUNCTION_FIELD_C_FINITE_QEXPAND = prove
 (`!(k:B ring) (h:real->B) G G' N N' m.
     field k /\ ring_homomorphism(rational_field,k) h /\
     G subgroup_of modular_group /\ ~(N = 0) /\
         principal_congruence_subgroup N SUBSET G /\
     sl2_t IN G /\
     G' subgroup_of modular_group /\ ~(N' = 0) /\
         principal_congruence_subgroup N' SUBSET G' /\
     sl2_t IN G' /\ ~(m = 0) /\
     (!gm. gm IN G'
           ==> ?gn. gn IN G /\ gn$1$1 = gm$1$1 /\
                    gn$1$2 = &m * gm$1$2 /\
                    &m * gn$2$1 = gm$2$1 /\ gn$2$2 = gm$2$2)
     ==> finite_extension
          (qexp_function_field_c k G,qexp_function_field_c k G')
          (laurent_qexpand k m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `G SUBSET group_carrier modular_group /\
      G' SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `qexp_function_field_c (k:B ring) G'`;
    `laurent_const (k:B ring)`; `laurent_const (k:B ring)`;
    `laurent_qexpand (k:B ring) m`]
   CURVE_MAP_FINITE_OF_TRANSCENDENTAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION;
               LAURENT_QEXPAND_CONST] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_HOMOMORPHISM THEN
    EXISTS_TAC `laurent_field (k:B ring)` THEN
    ASM_SIMP_TAC[LAURENT_FIELD; RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
      ASM_REWRITE_TAC[MAT2_TPOW_1]];
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`; `N:num`]
      QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `N':num`] THEN
    ASM_REWRITE_TAC[]]);;

(* The two inputs of a correspondence between function fields over a field   *)
(* of characteristic 0: the fundamental identity along a finite map jb and   *)
(* the pushforward of principal divisors along a finite map ja.              *)

let CURVE_CORRESPONDENCE_INPUTS_CHAR0 = prove
 (`!(k:A ring) (l:B ring) (l':C ring) (h:A->B) (ja:B->C) (jb:B->C).
     ring_char k = 0 /\ field_extension (k,l) h /\
     finite_extension (l,l') ja /\ finite_extension (l,l') jb
     ==> (!v. curve_place (k,l) h v
              ==> nsum {w | curve_place (k,l') (jb o h) w /\
                            !x. x IN ring_carrier l
                                ==> (jb x IN w <=> x IN v)}
                       (\w. ramification_index
                             (subring_generated l v,subring_generated l' w)
                             jb
                             {y | y IN w /\
                                  (y = ring_0 l' \/
                                   ~(ring_inv l' y IN w))} *
                            curve_place_degree (k,l') (jb o h) w) =
                  extension_degree (l,l') jb *
                  curve_place_degree (k,l) h v) /\
         (!d. d IN curve_principal_divisors (k,l') (ja o h)
              ==> curve_divisor_pushforward (l,l') ja d IN
                  curve_principal_divisors (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension (l:B ring,l':C ring) ja /\
    separable_extension (l:B ring,l':C ring) jb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_FUNDAMENTAL_IDENTITY_DEGREE;
               CURVE_PRINCIPAL_DIVISORS_PUSHFORWARD]);;

(* ------------------------------------------------------------------------- *)
(* The inputs of the Hecke correspondence of X_1(M) along l.                 *)
(* ------------------------------------------------------------------------- *)

(* The map q |-> q^l carries the function field of X_1(M) into the field of  *)
(* Gamma_1(M) INTER Gamma_0(M l).                                            *)

let HECKE_BETA_ONE_DEFINED_OF_NE_ZERO = prove
 (`!M l. ~(l = 0) ==> hecke_beta_one_defined M l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_beta_one_defined; x1_function_field;
              x1_function_field_c; x1x0_function_field_c] THEN
  MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`;
                 `congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * l)`; `l:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; GAMMA1_SUBSET_SL2Z;
                    CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
      REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* The inputs hold over every field k with a homomorphism from the           *)
(* rationals, at every nonzero l.                                            *)

let HECKE_INPUTS_ONE_ALONG_FIELD = prove
 (`!(k:B ring) (h:real->B) M l.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     ~(l = 0)
     ==> hecke_inputs_one_along k h M l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_one_defined M l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_ONE_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_alpha_one_bar (k:B ring) M l = I /\
    hecke_beta_one_bar (k:B ring) M l = laurent_qexpand k l`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_one_bar; hecke_beta_one_bar;
                    hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of;
                    I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M),
      qexp_function_field_c k
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))) I /\
    finite_extension
     (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M),
      qexp_function_field_c k
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)))
     (laurent_qexpand k l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_INCLUSION THEN
      MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * l:num`] THEN
      ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                   GAMMAN_SUBSET_GAMMA1; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                   MULT_EQ_0; IN_INTER; GSYM MAT2_TPOW_1;
                   CONGRUENCE_SUBGROUP_1_TRANSLATION;
                   CONGRUENCE_SUBGROUP_0_TRANSLATION; INTER_SUBSET];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_QEXPAND THEN
      MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * l:num`] THEN
      ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                   GAMMAN_SUBSET_GAMMA1; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                   MULT_EQ_0; GSYM MAT2_TPOW_1; IN_INTER;
                   CONGRUENCE_SUBGROUP_1_TRANSLATION;
                   CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN
      ASM_REWRITE_TAC[IN_INTER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
       (k:B ring,qexp_function_field_c k (congruence_subgroup_1 M))
                    (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))`;
    `laurent_const (k:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `laurent_qexpand (k:B ring) l`]
   CURVE_CORRESPONDENCE_INPUTS_CHAR0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[hecke_inputs_one_along; x1_function_field_bar;
              x1_function_field; x1_function_field_c;
              x1x0_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               FINITE_IMP_ALGEBRAIC_EXTENSION]);;

(* Hence the Hecke operator of J_1(M) along l is the correspondence.         *)

let HECKE_OPERATOR_ONE_ALONG_EQ_PIC0 = prove
 (`!(k:B ring) (h:real->B) M l.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     ~(l = 0)
     ==> hecke_operator_one_along k h M l = hecke_pic0_one_bar k h M l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_ONE_ALONG_EQ THEN
  MATCH_MP_TAC HECKE_INPUTS_ONE_ALONG_FIELD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inputs of all the Hecke and diamond operators of J_1(M).              *)
(* ------------------------------------------------------------------------- *)

(* The diamond automorphism of the function field of X_1(M) and its base     *)
(* change to k, for d coprime to M.                                          *)

let DIAMOND_AUT_INPUTS_FIELD = prove
 (`!(k:B ring) (h:real->B) M d.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     coprime(d,M)
     ==> (?s. s IN group_carrier
                    (galois_group (rational_field,x1_function_field M)
                                  (laurent_const rational_field)) /\
              is_diamond_aut M d s) /\
         (?s'. s' IN group_carrier
                      (galois_group (k,x1_function_field_bar k h M)
                                    (laurent_const k)) /\
               is_base_change_aut_of k h (x1_function_field M)
                 (diamond_aut M d) s')`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC EXISTS_IS_DIAMOND_AUT THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
           [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
            d`]
      QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS) THEN
    MP_TAC(SPECL [`M:num`; `d:num`] DIAMOND_AUT_IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[x1_function_field_bar; x1_function_field;
                    x1_function_field_c] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

let HECKE_DIAMOND_INPUTS_ALL = prove
 (`!(k:B ring) (h:real->B) M.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0)
     ==> hecke_diamond_inputs_all k h M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_diamond_inputs_all] THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC HECKE_INPUTS_ONE_ALONG_FIELD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[PRIME_0];
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIAMOND_AUT_INPUTS_FIELD THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_ops_inputs_saved_interface;;
type_invention_error := mg_ops_inputs_saved_tie;;
