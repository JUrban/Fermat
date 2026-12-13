(* ========================================================================= *)
(* Diamond operators on J_1(M). The diamond automorphisms <d> of the         *)
(* function field of X_1(M) over Q (FLT/jonehecke.ml) are unique and         *)
(* compose (<e> o <d> = <d * e>), so they commute; hence the diamond         *)
(* operators diamond_one_bar k h M d on the Jacobian jone k h M over a field *)
(* k commute, and they are multiplicative on arguments coprime to M when     *)
(* the diamond automorphisms and their base changes exist.                   *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "Library/fieldtheory.ml";;
needs "FLT/jonehecke.ml";;
needs "FLT/mf_arith.ml";;

(* ------------------------------------------------------------------------- *)
(* A base change automorphism of a subfield of the rational Laurent field    *)
(* is unique: two elements of the Galois group of the base change over k     *)
(* that extend the same s0 are equal (they agree on the generators).         *)
(* ------------------------------------------------------------------------- *)
let BASE_CHANGE_AUT_UNIQUE = prove
 (`!(l:B ring) (h:real->B) f0 s0 s s'.
     field l /\
     s IN group_carrier (galois_group
            (l,laurent_base_change (rational_field,l) h f0) (laurent_const l))
                /\
     s' IN group_carrier (galois_group
            (l,laurent_base_change (rational_field,l) h f0) (laurent_const l))
                /\
     is_base_change_aut_of l h f0 s0 s /\ is_base_change_aut_of l h f0 s0 s'
     ==> s = s'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_const (l:B ring)`;
    `s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
        bool)`;
    `s':(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
        bool)`;
    `l:B ring`; `laurent_base_change (rational_field,l) (h:real->B) f0`;
    `IMAGE (laurent_coeffmap (rational_field,l) (h:real->B)) (ring_carrier f0)`]
   GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[laurent_base_change] THEN
    ASM_MESON_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    REWRITE_TAC[laurent_base_change; SUBFIELD_GENERATED_IDEMPOT];
    RULE_ASSUM_TAC(REWRITE_RULE[is_base_change_aut_of]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* diamond_aut M d maps the function field of X_1(M) over Q into itself.     *)
(* ------------------------------------------------------------------------- *)
let DIAMOND_AUT_IN_X1_FUNCTION_FIELD = prove
 (`!M d y. y IN ring_carrier(x1_function_field M)
           ==> diamond_aut M d y IN ring_carrier(x1_function_field M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_aut] THEN COND_CASES_TAC THEN
  REWRITE_TAC[I_THM] THEN FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SMT_TAC[PERMUTES_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* For d coprime to M there is a matrix in Gamma_0(M) with upper-left entry  *)
(* congruent to d mod M.                                                     *)
(* ------------------------------------------------------------------------- *)
let GAMMA0_EXISTS_MAT2_A_CONG = prove
 (`!M d. coprime(d,M)
  ==> ?gm. gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `&d:int`] GAMMA0_EXISTS_D) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[num_coprime]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `mat2_adj A` THEN ASM_SIMP_TAC[GAMMA0_ADJ] THEN
  SUBGOAL_THEN `!B. (mat2_adj B)$1$1 = B$2$2`
   (fun th -> ASM_REWRITE_TAC[th; INT_CONG_REFL]) THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `B:mat2` (cases "mat2")) THEN
  REWRITE_TAC[mat2_adj; RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* The slashed q-expansion lies in the complex Laurent field.                *)
(* ------------------------------------------------------------------------- *)
let SLASH_QEXP_C_IN = prove
 (`!w g gm. slash_qexp_c w g gm IN ring_carrier(laurent_field complex_ring)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[slash_qexp_c] THEN
  MP_TAC(ISPEC `complex_ring` LRE_EMBED_HOM) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
      THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[LRW_POWSER1_CARRIER; COMPLEX_RING_CLAUSES; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* A matrix of Gamma_0(M) maps modular forms for Gamma_1(M) of weight w to   *)
(* modular forms for Gamma_1(M) of weight w (Gamma_0(M) normalizes           *)
(* Gamma_1(M)).                                                              *)
(* ------------------------------------------------------------------------- *)
let MODULAR_FORM_SLASH_GAMMA0 =
  let QH502_GAMMA1_CONJ = prove
   (`!M gm A. gm IN congruence_subgroup_0 M /\ A IN congruence_subgroup_1 M
              ==> ring_matrix_mul integer_ring
                  (ring_matrix_mul integer_ring gm A) (mat2_adj gm) IN
                      congruence_subgroup_1 M /\
                  ring_matrix_mul integer_ring gm A =
                  ring_matrix_mul integer_ring
                      (ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring gm A) (mat2_adj gm)) gm`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(A:mat2) IN congruence_subgroup_0 M /\
        (A$2$2 == &1) (mod &M) /\
                  ring_matrix_det integer_ring (gm:mat2) =
                      &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(A:mat2) IN congruence_subgroup_1 M` THEN
      UNDISCH_TAC `(gm:mat2) IN congruence_subgroup_0
         M` THEN
      STRUCT_CASES_TAC(ISPEC `gm:mat2` (cases "mat2")) THEN
      STRUCT_CASES_TAC(ISPEC `A:mat2` (cases "mat2")) THEN
      REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMA1;
                  RING_MAT2_COMPONENT;
                  INTEGER_MATRIX_DET_MAT2] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_MUL_ADJ_GAMMA1 THEN ASM_SIMP_TAC[GAMMA0_MUL] THEN
      MATCH_MP_TAC INT_CONG_TRANS THEN
      EXISTS_TAC `(gm:mat2)$2$2 * (A:mat2)$2$2` THEN
      ASM_SIMP_TAC[MAT2_D_MUL_GAMMA0] THEN
      UNDISCH_TAC `((A:mat2)$2$2 == &1) (mod &M)` THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_RID]]) in
 prove
 (`!w M g gm. modular_form w (congruence_subgroup_1 M) g /\
  gm IN congruence_subgroup_0 M
              ==> modular_form w (congruence_subgroup_1 M)
                  (modular_slash (&w) gm g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`w:num`; `congruence_subgroup_1 M`; `congruence_subgroup_1 M`;
          `gm:mat2`;
      `g:complex->complex`]
                MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_DET_POS];
    ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
    ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `gm:mat2`; `A:mat2`] QH502_GAMMA1_CONJ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slashed q-expansion of a form for Gamma_1(M) with a nonzero integral  *)
(* q-expansion by a matrix of Gamma_0(M) is nonzero.                         *)
(* ------------------------------------------------------------------------- *)
let SLASH_QEXP_C_NZ =
  let QH502_SLASH_QEXP_C_QCOEFF_0 = prove
   (`!w g gm. slash_qexp_c w g gm = ring_0 (laurent_field complex_ring)
              ==> !n. qcoefficient (&1) (modular_slash (&w) gm g) n = Cx(&0)`,
    REPEAT GEN_TAC THEN MP_TAC(ISPEC `complex_ring` LAURENT_FIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; ring_monomorphism] THEN STRIP_TAC THEN
    REWRITE_TAC[slash_qexp_c] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
    `(\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g) (m one)) =
                  ring_0 (powser_ring complex_ring (:1))` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      REWRITE_TAC[LRW_POWSER1_CARRIER; COMPLEX_RING_CLAUSES; IN_UNIV];
      REWRITE_TAC[POWSER_RING; FUN_EQ_THM] THEN
      DISCH_THEN(fun th -> X_GEN_TAC `n:num` THEN MP_TAC(SPEC `(\v:1. n:num)`
          th)) THEN
      SIMP_TAC[poly_0; poly_const; COND_ID; COMPLEX_RING_CLAUSES]]) in
  let QH502_SLASH_QEXP_C_ZERO_IMP = prove
   (`!w M g gm. modular_form w (congruence_subgroup_1 M) g /\
    gm IN congruence_subgroup_0 M /\
                slash_qexp_c w g gm = ring_0 (laurent_field complex_ring)
                ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP QH502_SLASH_QEXP_C_QCOEFF_0) THEN
    SUBGOAL_THEN `(gm:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> modular_slash (&w) gm g z = Cx(&0)` ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
             [`w:num`; `congruence_subgroup_1 M`; `modular_slash (&w) gm g`;
              `1`]
                    MODULAR_FORM_QEXPANSION_WIDTH) THEN
      ASM_SIMP_TAC[MODULAR_FORM_SLASH_GAMMA0; LE_REFL] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_GAMMA1] THEN CONV_TAC INTEGER_RULE; ALL_TAC]
           THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0] THEN
      MESON_TAC[SERIES_UNIQUE; SERIES_0];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w:num`; `gm:mat2`; `g:complex->complex`; `z:complex`]
                  SLASH_SLASH_ADJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[MODULAR_SLASH_NUM] THEN BETA_TAC THEN
    SUBGOAL_THEN `fractional_linear (mat2_adj gm) z IN upper_halfplane`
     (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO]) THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(gm:mat2) IN congruence_subgroup_0 M` THEN
    STRUCT_CASES_TAC(ISPEC `gm:mat2` (cases "mat2")) THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; mat2_adj;
                INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC) in
 prove
 (`!w M g pg gm.
     modular_form w (congruence_subgroup_1 M) g /\ is_integral_qexp g pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
         /\
     gm IN congruence_subgroup_0 M
     ==> ~(slash_qexp_c w g gm = ring_0 (laurent_field complex_ring))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(int_series_c rational_field pg =
                 ring_0 (laurent_field rational_field))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `g:complex->complex`; `gm:mat2`]
                QH502_SLASH_QEXP_C_ZERO_IMP) THEN ASM_REWRITE_TAC[] THEN
                    DISCH_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) g = (\n. Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; SERIES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `pg = (\m:1->num. &0:int)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
    UNDISCH_TAC `is_integral_qexp (g:complex->complex) pg` THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    DISCH_THEN(MP_TAC o SPEC `(m:1->num) one`) THEN
    ASM_REWRITE_TAC[CX_INJ] THEN
    SUBGOAL_THEN `(\i:1. (m:1->num) one) = m` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_SERIES_C; RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
  MP_TAC(ISPEC `rational_field` LRE_EMBED_HOM) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
  AP_TERM_TAC THEN REWRITE_TAC[POLY_RING; poly_0; poly_const; COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* There is at most one diamond automorphism <d> of the function field of    *)
(* X_1(M) over Q in its Galois group.                                        *)
(* ------------------------------------------------------------------------- *)
let IS_DIAMOND_AUT_UNIQUE = prove
 (`!M d (s:(((1->num)->real)#((1->num)->real)->bool)->
           ((1->num)->real)#((1->num)->real)->bool) s'.
     s IN group_carrier (galois_group (rational_field,x1_function_field M)
                          (laurent_const rational_field)) /\
     s' IN group_carrier (galois_group (rational_field,x1_function_field M)
                          (laurent_const rational_field)) /\
     is_diamond_aut M d s /\ is_diamond_aut M d s'
     ==> s = s'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_IMAGE; IN_UNIV; CX_ADD;
                CX_MUL; CX_NEG] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(x1_function_field M) SUBSET
                ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_const rational_field`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       ((1->num)->real)#((1->num)->real)->bool`;
    `s':(((1->num)->real)#((1->num)->real)->bool)->
        ((1->num)->real)#((1->num)->real)->bool`;
    `rational_field`; `x1_function_field M`;
    `int_form_ratios_c rational_field (congruence_subgroup_1 M)`]
   GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c;
                QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    REWRITE_TAC[x1_function_field; x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                SUBFIELD_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`X:((1->num)->real)#((1->num)->real)->bool`; `w:num`;
    `f:complex->complex`; `g:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(X:((1->num)->real)#((1->num)->real)->bool) IN
                 ring_carrier(x1_function_field M)` THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; permutes]) THEN
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `coprime(d:num,M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[is_diamond_aut]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GAMMA0_EXISTS_MAT2_A_CONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`d:num`; `M:num`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       ((1->num)->real)#((1->num)->real)->bool`] is_diamond_aut) THEN
  MP_TAC(ISPECL [`d:num`; `M:num`;
    `s':(((1->num)->real)#((1->num)->real)->bool)->
        ((1->num)->real)#((1->num)->real)->bool`] is_diamond_aut) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`w:num`; `f:complex->complex`; `g:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`w:num`; `f:complex->complex`; `g:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBSET; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBSET; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `laurent_field complex_ring`
    INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  EXISTS_TAC `slash_qexp_c (w:num) (g:complex->complex) (gm:mat2)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD; FIELD_COMPLEX_RING];
    REWRITE_TAC[SLASH_QEXP_C_IN];
    ASM_SMT_TAC[SLASH_QEXP_C_NZ];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET; PERMUTES_IN_IMAGE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET; PERMUTES_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Diamond automorphisms compose: if s is <d> and t is <e> then t o s is     *)
(* <d * e> (every element of the field is a ratio of forms with integral     *)
(* q-expansions; a matrix for d * e factors through one for d).              *)
(* ------------------------------------------------------------------------- *)
let IS_DIAMOND_AUT_TRANS =
  let QH502_LAURENT_EMBED_OF = prove
   (`!a:num->complex.
       laurent_embed complex_ring (\m:1->num. a (m one)) =
       laurent_of complex_ring (\i. if &0 <= i then a (num_of_int i) else
           Cx(&0))`,
    GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring`
        THEN
    SUBGOAL_THEN `(\m:1->num. (a:num->complex) (m one)) IN
                  ring_carrier(powser_ring complex_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; COMPLEX_RING_CLAUSES; IN_UNIV];
         ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `\i. if &0 <= i then (a:num->complex) (num_of_int i) else
                       Cx(&0)`;
                   `&0:int`] LAURENT_OF) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ANTS_TAC THENL [REWRITE_TAC[GSYM INT_NOT_LT] THEN MESON_TAC[]; STRIP_TAC]
        THEN
    ASM_SIMP_TAC[LAURENT_COEFF_EMBED; FIELD_COMPLEX_RING;
        COMPLEX_RING_CLAUSES; coeff] THEN
    MP_TAC(ISPEC `complex_ring` LRE_EMBED_HOM) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; ring_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]) in
  let QH503_IS_INTEGRAL_QEXP_LAURENT = prove
   (`!(f:complex->complex) (p:(1->num)->int).
       is_integral_qexp f p <=>
       int_series_c complex_ring p =
       laurent_of complex_ring
         (\i. if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `int_series_c complex_ring (p:(1->num)->int) =
      laurent_of complex_ring
        (\i. if &0 <= i then Cx(real_of_int(p (\j:1. num_of_int i)))
             else Cx(&0))`
    SUBST1_TAC THENL
     [MP_TAC(ISPEC `\n. Cx(real_of_int((p:(1->num)->int) (\j:1. n)))`
        QH502_LAURENT_EMBED_OF) THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[INT_SERIES_C; COMPLEX_RING_OF_INT] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
      REPEAT AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
      ALL_TAC] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff complex_ring (&n:int)`) THEN
    MP_TAC(ISPECL [`complex_ring`;
      `\i. if &0 <= i then Cx(real_of_int((p:(1->num)->int) (\j:1. num_of_int
          i)))
           else Cx(&0)`; `&0:int`] LAURENT_OF) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ANTS_TAC THENL [REWRITE_TAC[GSYM INT_NOT_LT] THEN MESON_TAC[]; STRIP_TAC]
        THEN
    MP_TAC(ISPECL [`complex_ring`;
      `\i. if &0 <=
          i then qcoefficient (&1) (f:complex->complex) (num_of_int i)
           else Cx(&0)`; `&0:int`] LAURENT_OF) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ANTS_TAC THENL [REWRITE_TAC[GSYM INT_NOT_LT] THEN MESON_TAC[]; STRIP_TAC]
        THEN
    ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN MESON_TAC[]) in
  let QH503_CPRODUCT_01 = prove
   (`!h:num->complex. cproduct {0,1} h = h 0 * h 1`,
    GEN_TAC THEN
    SIMP_TAC[CPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; ARITH_EQ] THEN
    CONV_TAC COMPLEX_RING) in
  let QH503_RING_PRODUCT_01 = prove
   (`!r (h:num->A). h 0 IN ring_carrier r /\ h 1 IN ring_carrier r
                    ==> ring_product r {0,1} h = ring_mul r (h 0) (h 1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `0`; `h:num->A`; `{1}`]
      (CONJUNCT2 RING_PRODUCT_CLAUSES)) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; ARITH_EQ; RING_PRODUCT_SING]) in
  let QH503_IS_INTEGRAL_QEXP_MUL = prove
   (`!w1 w2 M (f:complex->complex) g pf pg.
       modular_form w1 (congruence_subgroup_1 M) f /\
           modular_form w2 (congruence_subgroup_1 M) g /\
       is_integral_qexp f pf /\ is_integral_qexp g pg
       ==> is_integral_qexp (\z. f z * g z)
             (ring_mul (powser_ring integer_ring (:1)) pf pg)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w (u:complex->complex). modular_form w (congruence_subgroup_1 M) u
        ==> ?a. !z. z IN upper_halfplane
                    ==> ((\n. a n * nome (&1) z pow n) sums u z) (from 0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) (u:complex->complex)` THEN
      MP_TAC(ISPECL
             [`w:num`; `congruence_subgroup_1 M`; `u:complex->complex`; `1`]
                    MODULAR_FORM_QEXPANSION_WIDTH) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GAMMA1] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:complex->complex.
        laurent_of complex_ring
          (\i. if &0 <= i then qcoefficient (&1) u (num_of_int i) else Cx(&0))
              IN
        ring_carrier(laurent_field complex_ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`complex_ring`;
        `\i. if &0 <=
            i then qcoefficient (&1) (u:complex->complex) (num_of_int i)
             else Cx(&0)`; `&0:int`] LAURENT_OF) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      ANTS_TAC THENL [REWRITE_TAC[GSYM INT_NOT_LT] THEN MESON_TAC[];
          SIMP_TAC[]];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[QH503_IS_INTEGRAL_QEXP_LAURENT]) THEN
    REWRITE_TAC[QH503_IS_INTEGRAL_QEXP_LAURENT] THEN
    MP_TAC(ISPECL [`powser_ring integer_ring (:1)`; `laurent_field
        complex_ring`;
                   `int_series_c complex_ring`] RING_HOMOMORPHISM_MUL) THEN
    SIMP_TAC[RING_HOMOMORPHISM_INT_SERIES_C; FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o SPECL [`pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
    ASM_SIMP_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `\i:num. if i = 0 then (f:complex->complex) else
        g`;
                   `{0,1}`] QCOEFF_CPRODUCT_LAURENT) THEN
    REWRITE_TAC[REAL_LT_01; FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                NOT_IN_EMPTY; ARITH_EQ] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[QH503_CPRODUCT_01; ARITH_EQ; ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) QH503_RING_PRODUCT_01 o rand o snd)
        THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ETA_AX]) in
  let QH503_INT_SERIES_C_Q = prove
   (`!p q:(1->num)->int.
       int_series_c rational_field p IN
         ring_carrier(laurent_field rational_field) /\
       int_series_c rational_field
         (ring_mul (powser_ring integer_ring (:1)) p q) =
       ring_mul (laurent_field rational_field)
         (int_series_c rational_field p) (int_series_c rational_field q) /\
       int_series_c rational_field
         (ring_add (powser_ring integer_ring (:1)) p q) =
       ring_add (laurent_field rational_field)
         (int_series_c rational_field p) (int_series_c rational_field q)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `rational_field` RING_HOMOMORPHISM_INT_SERIES_C) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV]) in
  let QH503_IS_INTEGRAL_QEXP_ADD = prove
   (`!w1 w2 M (f:complex->complex) g pf pg.
       modular_form w1 (congruence_subgroup_1 M) f /\
           modular_form w2 (congruence_subgroup_1 M) g /\
       is_integral_qexp f pf /\ is_integral_qexp g pg
       ==> is_integral_qexp (\z. f z + g z)
             (ring_add (powser_ring integer_ring (:1)) pf pg)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w (u:complex->complex). modular_form w (congruence_subgroup_1 M) u
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&1) u n * nome (&1) z pow n) sums u z)
                    (from 0)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
             [`w:num`; `congruence_subgroup_1 M`; `u:complex->complex`; `1`]
                    MODULAR_FORM_QEXPANSION_WIDTH) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GAMMA1] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `g:complex->complex`;
                   `qcoefficient (&1) (f:complex->complex)`;
                   `qcoefficient (&1) (g:complex->complex)`] QCOEFF_ADD) THEN
    ANTS_TAC THENL [REWRITE_TAC[REAL_LT_01] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP; POWSER_RING; poly_add; INTEGER_RING;
        CX_ADD;
                    int_add_th]) in
  let QH503_FIELD_DIV_RULES = prove
   (`!(q:A ring) a b c d.
       field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
       c IN ring_carrier q /\ d IN ring_carrier q /\
       ~(b = ring_0 q) /\ ~(d = ring_0 q)
       ==> ring_mul q (ring_div q a b) (ring_div q c d) =
           ring_div q (ring_mul q a c) (ring_mul q b d) /\
           ring_add q (ring_div q a b) (ring_div q c d) =
           ring_div q (ring_add q (ring_mul q a d) (ring_mul q c b))
                      (ring_mul q b d) /\
           ring_neg q (ring_div q a b) = ring_div q (ring_neg q a) b /\
           (~(a = ring_0 q) ==> ring_inv q (ring_div q a b) = ring_div q b a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT DISCH_TAC THEN FIELD_TAC) in
  let QH503_INT_FORM_RATIOS_C_MUL = prove
   (`!M x y. x IN int_form_ratios_c rational_field (congruence_subgroup_1 M) /\
             y IN int_form_ratios_c rational_field (congruence_subgroup_1 M)
             ==> ring_mul (laurent_field rational_field) x y IN
                 int_form_ratios_c rational_field (congruence_subgroup_1 M)`,
    GEN_TAC THEN REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->real)#((1->num)->real)->bool`;
      `y:((1->num)->real)#((1->num)->real)->bool`; `w1:num`;
      `f1:complex->complex`; `g1:complex->complex`;
      `pf1:(1->num)->int`; `pg1:(1->num)->int`] THEN
    REPEAT DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`w2:num`; `f2:complex->complex`; `g2:complex->complex`;
      `pf2:(1->num)->int`; `pg2:(1->num)->int`] THEN
    REPEAT DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MAP_EVERY EXISTS_TAC
     [`w1 + w2:num`; `\z:complex. (f1:complex->complex) z * f2 z`;
      `\z:complex. (g1:complex->complex) z * g2 z`;
      `ring_mul (powser_ring integer_ring (:1)) (pf1:(1->num)->int) pf2`;
      `ring_mul (powser_ring integer_ring (:1)) (pg1:(1->num)->int) pg2`] THEN
    ASM_SIMP_TAC[MODULAR_FORM_PRODUCT] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[QH503_IS_INTEGRAL_QEXP_MUL]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[QH503_IS_INTEGRAL_QEXP_MUL]; ALL_TAC] THEN
    REWRITE_TAC[QH503_INT_SERIES_C_Q] THEN
    SUBGOAL_THEN `!p. int_series_c rational_field p IN
                      ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL [MESON_TAC[QH503_INT_SERIES_C_Q]; ALL_TAC] THEN
    MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_SIMP_TAC[QH503_FIELD_DIV_RULES]]) in
  let QH503_INT_FORM_RATIOS_C_ADD = prove
   (`!M x y. x IN int_form_ratios_c rational_field (congruence_subgroup_1 M) /\
             y IN int_form_ratios_c rational_field (congruence_subgroup_1 M)
             ==> ring_add (laurent_field rational_field) x y IN
                 int_form_ratios_c rational_field (congruence_subgroup_1 M)`,
    GEN_TAC THEN REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->real)#((1->num)->real)->bool`;
      `y:((1->num)->real)#((1->num)->real)->bool`; `w1:num`;
      `f1:complex->complex`; `g1:complex->complex`;
      `pf1:(1->num)->int`; `pg1:(1->num)->int`] THEN
    REPEAT DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`w2:num`; `f2:complex->complex`; `g2:complex->complex`;
      `pf2:(1->num)->int`; `pg2:(1->num)->int`] THEN
    REPEAT DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `modular_form (w1 + w2) (congruence_subgroup_1 M)
                    (\z. (f2:complex->complex) z * g1 z)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[MODULAR_FORM_PRODUCT];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`w1 + w2:num`;
      `\z:complex. (f1:complex->complex) z * g2 z + f2 z * g1 z`;
      `\z:complex. (g1:complex->complex) z * g2 z`;
      `ring_add (powser_ring integer_ring (:1))
         (ring_mul (powser_ring integer_ring (:1)) (pf1:(1->num)->int) pg2)
         (ring_mul (powser_ring integer_ring (:1)) (pf2:(1->num)->int) pg1)`;
      `ring_mul (powser_ring integer_ring (:1)) (pg1:(1->num)->int) pg2`] THEN
    ASM_SIMP_TAC[MODULAR_FORM_PRODUCT; MODULAR_FORM_ADD] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC QH503_IS_INTEGRAL_QEXP_ADD THEN
      MAP_EVERY EXISTS_TAC [`w1 + w2:num`; `w1 + w2:num`; `M:num`] THEN
      ASM_SIMP_TAC[MODULAR_FORM_PRODUCT] THEN
      CONJ_TAC THEN MATCH_MP_TAC QH503_IS_INTEGRAL_QEXP_MUL THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[QH503_IS_INTEGRAL_QEXP_MUL]; ALL_TAC] THEN
    REWRITE_TAC[QH503_INT_SERIES_C_Q] THEN
    SUBGOAL_THEN `!p. int_series_c rational_field p IN
                      ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL [MESON_TAC[QH503_INT_SERIES_C_Q]; ALL_TAC] THEN
    MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_SIMP_TAC[QH503_FIELD_DIV_RULES]]) in
  let QH503_INT_FORM_RATIOS_C_INV = prove
   (`!M x. x IN int_form_ratios_c rational_field (congruence_subgroup_1 M) /\
           ~(x = ring_0 (laurent_field rational_field))
           ==> ring_inv (laurent_field rational_field) x IN
               int_form_ratios_c rational_field (congruence_subgroup_1 M)`,
    GEN_TAC THEN REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->real)#((1->num)->real)->bool`; `w:num`;
      `f:complex->complex`; `g:complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `!p. int_series_c rational_field p IN
                      ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL [MESON_TAC[QH503_INT_SERIES_C_Q]; ALL_TAC] THEN
    MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(int_series_c rational_field pf =
                    ring_0 (laurent_field rational_field))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        free_in `ring_div (laurent_field rational_field)` (concl th))) THEN
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `g:complex->complex`; `f:complex->complex`;
      `pg:(1->num)->int`; `pf:(1->num)->int`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`laurent_field rational_field`;
      `int_series_c rational_field pf`; `int_series_c rational_field pg`;
      `int_series_c rational_field pf`; `int_series_c rational_field pg`]
      QH503_FIELD_DIV_RULES) THEN
    ASM_SIMP_TAC[]) in
  let QH503_INT_SERIES_C_CONST = prove
   (`!a:int.
       int_series_c rational_field (\m:1->num. if m = monomial_1 then a else
           &0) =
       laurent_const rational_field (real_of_int a) /\
       is_integral_qexp (\z. Cx(real_of_int a))
                        (\m:1->num. if m = monomial_1 then a else &0)`,
    GEN_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_SERIES_C; laurent_const; poly_const] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG;
                  RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                  int_neg_th] THEN
      SPEC_TAC(`a:int`,`a:int`) THEN
      REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG;
                  RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                  int_neg_th];
      REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01; monomial_1; FUN_EQ_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th]]) in
  let QH503_FIELD_DIV_EQ = prove
   (`!(q:A ring) a b x.
       field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
       x IN ring_carrier q /\ ~(b = ring_0 q) /\ ring_mul q b x = a
       ==> x = ring_div q a b`,
    FIELD_TAC) in
  let QH503_LAURENT_CONST_IN_INT_FORM_RATIOS_C = prove
   (`!M c. c IN ring_carrier rational_field
           ==> laurent_const rational_field c IN
               int_form_ratios_c rational_field (congruence_subgroup_1 M)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM;
                                      rational]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:real` (X_CHOOSE_THEN `n:real`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m IN ring_carrier rational_field /\
                  n IN ring_carrier rational_field /\
                  &0 IN ring_carrier rational_field` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_INTEGER;
                   RATIONAL_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(laurent_const rational_field n =
                    ring_0 (laurent_field rational_field))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `laurent_const rational_field n =
                    laurent_const rational_field (&0)` MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                       `laurent_const rational_field`] RING_HOMOMORPHISM_0) THEN
        ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN MESON_TAC[];
        DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff rational_field (&0)`) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `\z:complex. Cx(real_of_int(int_of_real m))`;
      `\z:complex. Cx(real_of_int(int_of_real n))`;
      `\mm:1->num. if mm = monomial_1 then int_of_real m else &0`;
      `\mm:1->num. if mm = monomial_1 then int_of_real n else &0`] THEN
    REWRITE_TAC[MODULAR_FORM_CONST; QH503_INT_SERIES_C_CONST] THEN
    ASM_SIMP_TAC[REAL_OF_INT_OF_REAL] THEN
    MATCH_MP_TAC QH503_FIELD_DIV_EQ THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                   `laurent_const rational_field`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:real`; `m / n:real`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN ASM_SIMP_TAC[REAL_DIV_LMUL]) in
  let QH503_MEM_INT_FORM_RATIOS_C_OF_MEM = prove
   (`!M y. y IN ring_carrier(x1_function_field M)
           ==> y IN
               int_form_ratios_c rational_field (congruence_subgroup_1 M)`,
    GEN_TAC THEN
    REWRITE_TAC[x1_function_field; x1_function_field_c; QEXP_FUNCTION_FIELD_C]
        THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN REWRITE_TAC[] THEN
    MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      MESON_TAC[QH503_LAURENT_CONST_IN_INT_FORM_RATIOS_C];
      MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                     `laurent_const rational_field`] RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC QH503_LAURENT_CONST_IN_INT_FORM_RATIOS_C THEN
      REWRITE_TAC[RING_0];
      MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                     `laurent_const rational_field`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC QH503_LAURENT_CONST_IN_INT_FORM_RATIOS_C THEN
      REWRITE_TAC[RING_1];
      X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_neg (laurent_field rational_field) x =
        ring_mul (laurent_field rational_field)
          (laurent_const rational_field
            (ring_neg rational_field (ring_1 rational_field))) x`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                       `laurent_const rational_field`] RING_HOMOMORPHISM_NEG)
                           THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `ring_1 rational_field`) THEN
        REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                       `laurent_const rational_field`] RING_HOMOMORPHISM_1) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
        MATCH_MP_TAC QH503_INT_FORM_RATIOS_C_MUL THEN
        ASM_SIMP_TAC[QH503_LAURENT_CONST_IN_INT_FORM_RATIOS_C; RING_NEG;
                     RING_1]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC QH503_INT_FORM_RATIOS_C_INV THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC QH503_INT_FORM_RATIOS_C_ADD THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC QH503_INT_FORM_RATIOS_C_MUL THEN
      ASM_REWRITE_TAC[]]) in
  let QH504_GAMMA0_FACTOR = prove
   (`!M d e gd gm.
       gd IN congruence_subgroup_0 M /\ (gd$1$1 == &d) (mod &M) /\
       gm IN congruence_subgroup_0 M /\ (gm$1$1 == &(d * e)) (mod &M)
       ==> ring_matrix_mul integer_ring (mat2_adj gd) gm IN
           congruence_subgroup_0 M /\
           ((ring_matrix_mul integer_ring (mat2_adj gd) gm)$1$1 == &e) (mod &M)
               /\
           ring_matrix_mul integer_ring gd
               (ring_matrix_mul integer_ring (mat2_adj gd) gm) = gm`,
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `gd:mat2` (cases "mat2")) THEN
    STRUCT_CASES_TAC(ISPEC `gm:mat2` (cases "mat2")) THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj;
                IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT; injectivity
                "mat2"] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
    CONV_TAC INTEGER_RULE) in
  let QH504_QEXP_EMBED_UHP = prove
   (`!f g:complex->complex.
       (!z. z IN upper_halfplane ==> f z = g z)
       ==> laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
           =
           laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) g (m one))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) = qcoefficient (&1) g`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[]) in
  let QH504_SLASH_EQ_UHP = prove
   (`!k A (f:complex->complex) g z.
       A IN group_carrier modular_group /\
           (!w. w IN upper_halfplane ==> f w = g w) /\ z IN upper_halfplane
       ==> modular_slash (&k) A f z = modular_slash (&k) A g z`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN
    SUBGOAL_THEN `fractional_linear A z IN
        upper_halfplane` (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    INT_ARITH_TAC) in
  let QH504_QEXP_EMBED_INJ = prove
   (`!w M (f:complex->complex) g.
       modular_form w (congruence_subgroup_1 M) f /\
           modular_form w (congruence_subgroup_1 M) g /\
       laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) =
       laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one))
       ==> !z. z IN upper_halfplane ==> f z = g z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. qcoefficient (&1) (f:complex->complex) n =
        qcoefficient (&1) g n`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `complex_ring` LAURENT_FIELD) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; ring_monomorphism] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(\m:1->num. qcoefficient (&1) (f:complex->complex) (m one))
          =
                    (\m. qcoefficient (&1) g (m one))` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[LRW_POWSER1_CARRIER; COMPLEX_RING_CLAUSES; IN_UNIV];
        REWRITE_TAC[FUN_EQ_THM] THEN
        DISCH_THEN(fun th -> X_GEN_TAC `n:num` THEN
                             MP_TAC(SPEC `(\v:1. n:num)` th)) THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
        congruence_subgroup_1 M` ASSUME_TAC THENL
     [REWRITE_TAC[IN_GAMMA1] THEN CONV_TAC INTEGER_RULE; ALL_TAC]
         THEN
    MP_TAC(ISPECL
           [`w:num`; `congruence_subgroup_1 M`; `f:complex->complex`; `1`]
                  MODULAR_FORM_QEXPANSION_WIDTH) THEN
    MP_TAC(ISPECL
           [`w:num`; `congruence_subgroup_1 M`; `g:complex->complex`; `1`]
                  MODULAR_FORM_QEXPANSION_WIDTH) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[SERIES_UNIQUE]) in
  let QH504_QEXP_EMBED_MUL = prove
   (`!w1 w2 M (f:complex->complex) g.
       modular_form w1 (congruence_subgroup_1 M) f /\
           modular_form w2 (congruence_subgroup_1 M) g
       ==> laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (\z. f z * g z) (m one)) =
           ring_mul (laurent_field complex_ring)
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) f (m one)))
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) g (m one)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w (u:complex->complex). modular_form w (congruence_subgroup_1 M) u
        ==> ?a. !z. z IN upper_halfplane
                    ==> ((\n. a n * nome (&1) z pow n) sums u z) (from 0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) (u:complex->complex)` THEN
      MP_TAC(ISPECL
             [`w:num`; `congruence_subgroup_1 M`; `u:complex->complex`; `1`]
                    MODULAR_FORM_QEXPANSION_WIDTH) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GAMMA1] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:complex->complex.
        laurent_of complex_ring
          (\i. if &0 <= i then qcoefficient (&1) u (num_of_int i) else Cx(&0))
              IN
        ring_carrier(laurent_field complex_ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`complex_ring`;
        `\i. if &0 <=
            i then qcoefficient (&1) (u:complex->complex) (num_of_int i)
             else Cx(&0)`; `&0:int`] LAURENT_OF) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      ANTS_TAC THENL [REWRITE_TAC[GSYM INT_NOT_LT] THEN MESON_TAC[];
          SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[QH502_LAURENT_EMBED_OF] THEN
    MP_TAC(ISPECL [`&1:real`; `\i:num. if i = 0 then (f:complex->complex) else
        g`;
                   `{0,1}`] QCOEFF_CPRODUCT_LAURENT) THEN
    REWRITE_TAC[REAL_LT_01; FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                NOT_IN_EMPTY; ARITH_EQ] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[QH503_CPRODUCT_01; ARITH_EQ; ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) QH503_RING_PRODUCT_01 o lhand o snd)
        THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ETA_AX]) in
  let QH504_FIELD_DIV_MUL_EQ = prove
   (`!(q:A ring) a b c e.
       field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
       c IN ring_carrier q /\ ~(b = ring_0 q) /\
       ring_mul q (ring_div q a b) c = e
       ==> ring_mul q a c = ring_mul q b e`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIELD_TAC) in
  let QH504_COEFFMAP_INT_RATIO = prove
   (`!(f:complex->complex) g pf pg.
       is_integral_qexp f pf /\ is_integral_qexp g pg /\
       ~(int_series_c rational_field pg =
         ring_0 (laurent_field rational_field))
       ==> laurent_coeffmap (rational_field,complex_ring) Cx
            (ring_div (laurent_field rational_field)
              (int_series_c rational_field pf)
              (int_series_c rational_field pg)) =
           ring_div (laurent_field complex_ring)
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) f (m one)))
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) g (m one))) /\
           ~(laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) g (m one)) =
             ring_0 (laurent_field complex_ring))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_IMAGE; IN_UNIV; CX_ADD;
                  CX_MUL; CX_NEG] THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field rational_field) /\
                  field(laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
     [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN DISCH_TAC
        THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN DISCH_TAC
        THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      LAURENT_COEFFMAP_INT_SERIES_C) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN DISCH_TAC
        THEN
    SUBGOAL_THEN
     `int_series_c complex_ring pf =
      laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) /\
      int_series_c complex_ring pg =
      laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[QH503_IS_INTEGRAL_QEXP_LAURENT]) THEN
      ASM_REWRITE_TAC[QH502_LAURENT_EMBED_OF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                   `laurent_coeffmap (rational_field,complex_ring) Cx`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`int_series_c rational_field pf`;
                               `int_series_c rational_field pg`]) THEN
    REWRITE_TAC[QH503_INT_SERIES_C_Q] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one)) =
      laurent_coeffmap (rational_field,complex_ring) Cx
       (int_series_c rational_field pg)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                   `laurent_coeffmap (rational_field,complex_ring) Cx`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[RING_0; QH503_INT_SERIES_C_Q]) in
  let QH504_TRANS_QEXP_CORE = prove
   (`!M k k' (f:complex->complex) g f' g' pf' pg' gd ge.
       modular_form k (congruence_subgroup_1 M) f /\
           modular_form k (congruence_subgroup_1 M) g /\
       modular_form k' (congruence_subgroup_1 M) f' /\
           modular_form k' (congruence_subgroup_1 M) g' /\
       is_integral_qexp f' pf' /\ is_integral_qexp g' pg' /\
       ~(int_series_c rational_field pg' = ring_0 (laurent_field
           rational_field)) /\
       gd IN congruence_subgroup_0 M /\ ge IN congruence_subgroup_0 M /\
       ring_mul (laurent_field complex_ring)
        (laurent_coeffmap (rational_field,complex_ring) Cx
          (ring_div (laurent_field rational_field)
            (int_series_c rational_field pf') (int_series_c rational_field
                pg')))
        (slash_qexp_c k g gd) = slash_qexp_c k f gd
       ==> ring_mul (laurent_field complex_ring) (slash_qexp_c k' f' ge)
            (slash_qexp_c k g (ring_matrix_mul integer_ring gd ge)) =
           ring_mul (laurent_field complex_ring) (slash_qexp_c k' g' ge)
            (slash_qexp_c k f (ring_matrix_mul integer_ring gd ge))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f':complex->complex`; `g':complex->complex`;
                   `pf':(1->num)->int`; `pg':(1->num)->int`]
      QH504_COEFFMAP_INT_RATIO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
      ASSUME_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[slash_qexp_c]) THEN REWRITE_TAC[slash_qexp_c]
        THEN
    SUBGOAL_THEN
     `!u:complex->complex.
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) u (m one)) IN
        ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPEC `complex_ring` LRE_EMBED_HOM) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[LRW_POWSER1_CARRIER; COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field complex_ring) /\
        gd IN group_carrier modular_group /\ ge IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING] THEN
      ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`laurent_field complex_ring`;
      `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f' (m one))`;
      `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g' (m one))`;
      `laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (modular_slash (&k) gd g) (m one))`;
      `laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (modular_slash (&k) gd f) (m one))`]
     QH504_FIELD_DIV_MUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane ==> (\z. f' z * modular_slash (&k) gd g z) z =
                       (\z. g' z * modular_slash (&k) gd f z) z`
     (ASSUME_TAC o BETA_RULE) THENL
     [MATCH_MP_TAC QH504_QEXP_EMBED_INJ THEN
      MAP_EVERY EXISTS_TAC [`k' + k:num`; `M:num`] THEN
      ASM_SIMP_TAC[MODULAR_FORM_PRODUCT; MODULAR_FORM_SLASH_GAMMA0;
                   ETA_AX] THEN
      MP_TAC(ISPECL [`k':num`; `k:num`; `M:num`; `f':complex->complex`;
                     `modular_slash (&k) gd (g:complex->complex)`]
                     QH504_QEXP_EMBED_MUL)
                         THEN
      MP_TAC(ISPECL [`k':num`; `k:num`; `M:num`; `g':complex->complex`;
                     `modular_slash (&k) gd (f:complex->complex)`]
                     QH504_QEXP_EMBED_MUL)
                         THEN
      ASM_SIMP_TAC[MODULAR_FORM_SLASH_GAMMA0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> modular_slash (&k') ge f' z *
              modular_slash (&k) (ring_matrix_mul integer_ring gd ge) g z =
              modular_slash (&k') ge g' z *
                  modular_slash (&k) (ring_matrix_mul integer_ring gd ge) f z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k' + k:num`; `ge:mat2`;
                     `\z. (f':complex->complex) z * modular_slash (&k) gd g z`;
                     `\z. (g':complex->complex) z * modular_slash (&k) gd f z`;
                     `z:complex`] QH504_SLASH_EQ_UHP) THEN
      ASM_SIMP_TAC[SLASH_PRODUCT; ETA_AX; GSYM SLASH_MUL_SL2Z];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`k':num`; `k:num`; `M:num`; `modular_slash (&k') ge
            (f':complex->complex)`;
                   `modular_slash (&k)
                       (ring_matrix_mul integer_ring (gd:mat2) ge)
                           (g:complex->complex)`]
      QH504_QEXP_EMBED_MUL) THEN
    MP_TAC(ISPECL
           [`k':num`; `k:num`; `M:num`; `modular_slash (&k') ge
            (g':complex->complex)`;
                   `modular_slash (&k)
                       (ring_matrix_mul integer_ring (gd:mat2) ge)
                           (f:complex->complex)`]
      QH504_QEXP_EMBED_MUL) THEN
    ASM_SIMP_TAC[MODULAR_FORM_SLASH_GAMMA0; GAMMA0_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC QH504_QEXP_EMBED_UHP THEN ASM_SIMP_TAC[]) in
  let QH504_RING_MUL_SWAP3 = prove
   (`!(r:A ring) a b c d e.
       a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
       e IN ring_carrier r /\
       ring_mul r a c = d /\ ring_mul r d b = ring_mul r c e
       ==> ring_mul r (ring_mul r a b) c = ring_mul r e c`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN RING_TAC) in
 prove
 (`!M d e (s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#(
     (1->num)->real)->bool))
         (t:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
             num)->real)->bool)).
     s IN group_carrier (galois_group (rational_field,x1_function_field M)
                          (laurent_const rational_field)) /\
     t IN group_carrier (galois_group (rational_field,x1_function_field M)
                          (laurent_const rational_field)) /\
     is_diamond_aut M d s /\ is_diamond_aut M e t
     ==> is_diamond_aut M (d * e) (t o s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d:num,M:num) /\ coprime(e:num,M)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[is_diamond_aut]; ALL_TAC] THEN
  REWRITE_TAC[is_diamond_aut; COPRIME_LMUL; o_THM] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `f:complex->complex`; `g:complex->complex`;
                       `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gd:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:num`; `d:num`; `e:num`; `gd:mat2`; `gm:mat2`]
    QH504_GAMMA0_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `(ge:mat2) = ring_matrix_mul integer_ring (mat2_adj gd) gm` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field) (int_series_c rational_field pf)
      (int_series_c rational_field pg) IN ring_carrier(x1_function_field M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c;
                QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN REWRITE_TAC[QH503_INT_SERIES_C_Q];
      DISJ2_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(((1->num)->real)#((1->num)->real)->bool). x IN
       ring_carrier(x1_function_field M)
           ==> s x IN ring_carrier(x1_function_field M) /\
               t x IN ring_carrier(x1_function_field M) /\
               x IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_carrier(x1_function_field M) SUBSET
                  ring_carrier(laurent_field rational_field)` MP_TAC THENL
     [REWRITE_TAC[x1_function_field; x1_function_field_c;
                  QEXP_FUNCTION_FIELD_C;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    UNDISCH_TAC
        `(s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
            num)->real)->bool)) IN group_carrier (galois_group
      (rational_field,x1_function_field M) (laurent_const rational_field))` THEN
    UNDISCH_TAC
        `(t:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
            num)->real)->bool)) IN group_carrier (galois_group
      (rational_field,x1_function_field M) (laurent_const rational_field))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    SMT_TAC[PERMUTES_IN_IMAGE; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`;
    `(s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
        num)->real)->bool)) (ring_div (laurent_field rational_field)
       (int_series_c rational_field pf) (int_series_c rational_field pg))`]
    QH503_MEM_INT_FORM_RATIOS_C_OF_MEM) THEN
  ASM_SIMP_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':num` (X_CHOOSE_THEN `f':complex->complex`
    (X_CHOOSE_THEN `g':complex->complex` (X_CHOOSE_THEN `pf':(1->num)->int`
    (X_CHOOSE_THEN `pg':(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`d:num`; `M:num`;
      `s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
          num)->real)->bool)`] is_diamond_aut) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k:num`; `f:complex->complex`; `g:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gd:mat2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:num`; `M:num`;
      `t:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
          num)->real)->bool)`] is_diamond_aut) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k':num`; `f':complex->complex`; `g':complex->complex`;
    `pf':(1->num)->int`; `pg':(1->num)->int`; `ge:mat2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `k:num`; `k':num`; `f:complex->complex`;
    `g:complex->complex`; `f':complex->complex`; `g':complex->complex`;
    `pf':(1->num)->int`; `pg':(1->num)->int`; `gd:mat2`; `ge:mat2`]
    QH504_TRANS_QEXP_CORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx
     ((t:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
         num)->real)->bool)) (s (ring_div (laurent_field rational_field)
       (int_series_c rational_field pf) (int_series_c rational_field pg)))) IN
    ring_carrier(laurent_field complex_ring)` MP_TAC THENL
   [SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_IMAGE; IN_UNIV; CX_ADD;
                  CX_MUL; CX_NEG] THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `laurent_field complex_ring`
    INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  EXISTS_TAC `slash_qexp_c k' g' ge` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD; FIELD_COMPLEX_RING;
               SLASH_QEXP_C_IN; RING_MUL] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SLASH_QEXP_C_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC QH504_RING_MUL_SWAP3 THEN
  EXISTS_TAC `slash_qexp_c k' f' ge` THEN
  ASM_SIMP_TAC[SLASH_QEXP_C_IN]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators on jone k h M commute (the diamond automorphisms    *)
(* commute by uniqueness and IS_DIAMOND_AUT_TRANS, hence so do their base    *)
(* changes).                                                                 *)
(* ------------------------------------------------------------------------- *)
let DIAMOND_ONE_BAR_COMM =
  let QH502_DIAMOND_ONE_BAR_COMM_OF = prove
   (`!(k:B ring) (h:real->B) (M:num) (d:num) (e:num).
       diamond_aut_bar k h M d o diamond_aut_bar k h M e =
       diamond_aut_bar k h M e o diamond_aut_bar k h M d
       ==> diamond_one_bar k h M d o diamond_one_bar k h M e =
           diamond_one_bar k h M e o diamond_one_bar k h M d`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_one_bar] THEN
    ONCE_REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[o_THM; GSYM IMAGE_o] THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[o_THM; FRAG_EXTEND_COMPOSE]
        THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[o_THM; GSYM IMAGE_o] THEN
    ASM_REWRITE_TAC[]) in
  let QH502_BASE_CHANGE_AUT_COMM = prove
   (`!(l:B ring) (h:real->B) f0 s0 t0.
       field l /\ s0 o t0 = t0 o s0 /\
       (!y. y IN ring_carrier f0 ==> s0 y IN ring_carrier f0 /\
                                     t0 y IN ring_carrier f0)
       ==> base_change_aut l h f0 s0 o base_change_aut l h f0 t0 =
           base_change_aut l h f0 t0 o base_change_aut l h f0 s0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[base_change_aut] THEN
    ASM_CASES_TAC
     `?s. s IN group_carrier (galois_group
              (l,laurent_base_change (rational_field,l) (h:real->B) f0)
              (laurent_const l)) /\ is_base_change_aut_of l h f0 s0 s` THEN
    ASM_REWRITE_TAC[I_O_ID] THEN
    ASM_CASES_TAC
     `?s. s IN group_carrier (galois_group
              (l,laurent_base_change (rational_field,l) (h:real->B) f0)
              (laurent_const l)) /\ is_base_change_aut_of l h f0 t0 s` THEN
    ASM_REWRITE_TAC[I_O_ID] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SELECT_RULE)) THEN
    MAP_EVERY ABBREV_TAC
     [`a = @s. s IN group_carrier (galois_group
              (l,laurent_base_change (rational_field,l) (h:real->B) f0)
              (laurent_const l)) /\ is_base_change_aut_of l h f0 s0 s`;
      `b = @s. s IN group_carrier (galois_group
              (l,laurent_base_change (rational_field,l) (h:real->B) f0)
              (laurent_const l)) /\ is_base_change_aut_of l h f0 t0 s`] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BASE_CHANGE_AUT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:real->B`;
        `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
                          `(s0:(((1->num)->real)#((1->num)->real)->bool)->
                           (((1->num)->real)#((1->num)->real)->bool)) o
                           (t0:(((1->num)->real)#((1->num)->real)->bool)->
                           (((1->num)->real)#((1->num)->real)->bool))`] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; o_THM] THEN
    ASM_SIMP_TAC[PERMUTES_COMPOSE; RING_AUTOMORPHISM_COMPOSE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[is_base_change_aut_of]) THEN
    SUBGOAL_THEN
     `!y:(((1->num)->real)#((1->num)->real)->bool). s0 (t0 y) = t0 (s0 y)`
    ASSUME_TAC THENL [ASM_MESON_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    REWRITE_TAC[is_base_change_aut_of; o_THM] THEN ASM_SIMP_TAC[]) in
  let QH502_DIAMOND_AUT_BAR_COMM_OF = prove
   (`!(k:B ring) (h:real->B) (M:num) (d:num) (e:num).
       field k /\ diamond_aut M d o diamond_aut M e = diamond_aut M e o
           diamond_aut M d
       ==> diamond_aut_bar k h M d o diamond_aut_bar k h M e =
           diamond_aut_bar k h M e o diamond_aut_bar k h M d`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_aut_bar] THEN
    MATCH_MP_TAC QH502_BASE_CHANGE_AUT_COMM THEN
    ASM_SIMP_TAC[DIAMOND_AUT_IN_X1_FUNCTION_FIELD]) in
  let QH504_DIAMOND_AUT_COMM = prove
   (`!M d e. diamond_aut M d o diamond_aut M e =
             diamond_aut M e o diamond_aut M d`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC
     `?s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
         num)->real)->bool).
        s IN group_carrier (galois_group (rational_field,x1_function_field M)
                             (laurent_const rational_field)) /\
        is_diamond_aut M d s` THENL
     [ALL_TAC; ASM_REWRITE_TAC[diamond_aut; I_O_ID]] THEN
    ASM_CASES_TAC
     `?s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
         num)->real)->bool).
        s IN group_carrier (galois_group (rational_field,x1_function_field M)
                             (laurent_const rational_field)) /\
        is_diamond_aut M e s` THENL
     [ALL_TAC; ASM_REWRITE_TAC[diamond_aut; I_O_ID]] THEN
    SUBGOAL_THEN
     `!c. (?s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#(
         (1->num)->real)->bool).
             s IN group_carrier (galois_group
               (rational_field,x1_function_field M)
               (laurent_const rational_field)) /\
             is_diamond_aut M c s)
          ==> diamond_aut M c IN group_carrier (galois_group
               (rational_field,x1_function_field M)
               (laurent_const rational_field)) /\
              is_diamond_aut M c (diamond_aut M c)`
     (fun th -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th) THEN
                FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THENL
     [GEN_TAC THEN
      DISCH_THEN(fun th -> REWRITE_TAC[diamond_aut; th] THEN
                           MP_TAC(SELECT_RULE th)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IS_DIAMOND_AUT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `e * d:num`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[el 3 (CONJUNCTS GALOIS_GROUP)]
       (ISPEC `galois_group (rational_field,x1_function_field M)
                (laurent_const rational_field)` GROUP_MUL)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[el 3 (CONJUNCTS GALOIS_GROUP)]
       (ISPEC `galois_group (rational_field,x1_function_field M)
                (laurent_const rational_field)` GROUP_MUL)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IS_DIAMOND_AUT_TRANS];
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[IS_DIAMOND_AUT_TRANS]]) in
 prove
 (`!(k:B ring) (h:real->B) (M:num) (d:num) (e:num).
     field k
     ==> diamond_one_bar k h M d o diamond_one_bar k h M e =
         diamond_one_bar k h M e o diamond_one_bar k h M d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QH502_DIAMOND_ONE_BAR_COMM_OF THEN
  MATCH_MP_TAC QH502_DIAMOND_AUT_BAR_COMM_OF THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; MATCH_ACCEPT_TAC QH504_DIAMOND_AUT_COMM]);;

(* ------------------------------------------------------------------------- *)
(* For d, d' coprime to M, when the diamond automorphisms and their base     *)
(* changes exist, diamond_one_bar k h M (d * d') is the composite of the two *)
(* operators.                                                                *)
(* ------------------------------------------------------------------------- *)
let DIAMOND_ONE_BAR_MUL_OF_COPRIME =
  let QH504_DIAMOND_AUT_MUL = prove
   (`!M d d'.
       (!c. coprime(c,M)
            ==> ?s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                real)#((1->num)->real)->bool).
                  s IN group_carrier (galois_group
                    (rational_field,x1_function_field M)
                    (laurent_const rational_field)) /\
                  is_diamond_aut M c s) /\
       coprime(d,M) /\ coprime(d',M)
       ==> diamond_aut M (d * d') = diamond_aut M d o diamond_aut M d'`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. coprime(c,M)
          ==> diamond_aut M c IN group_carrier (galois_group
               (rational_field,x1_function_field M)
               (laurent_const rational_field)) /\
              is_diamond_aut M c (diamond_aut M c)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th))
         THEN
      DISCH_THEN(fun th -> REWRITE_TAC[diamond_aut; th] THEN
                           MP_TAC(SELECT_RULE th)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime((d:num) * (d':num),(M:num))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    MATCH_MP_TAC IS_DIAMOND_AUT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `d * d':num`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[el 3 (CONJUNCTS GALOIS_GROUP)]
       (ISPEC `galois_group (rational_field,x1_function_field M)
                (laurent_const rational_field)` GROUP_MUL)) THEN
      ASM_SIMP_TAC[];
      ONCE_REWRITE_TAC[MULT_SYM] THEN MATCH_MP_TAC IS_DIAMOND_AUT_TRANS THEN
      ASM_SIMP_TAC[]]) in
  let QH504_BASE_CHANGE_AUT_COMPOSE = prove
   (`!(l:B ring) (h:real->B) f0
       (s0:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
           num)->real)->bool)) t0.
       field l /\
       (?s. s IN group_carrier (galois_group (l:B ring,
          laurent_base_change (rational_field,l) (h:real->B)
              (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
          (laurent_const l)) /\ is_base_change_aut_of l h f0 s0 s) /\
       (?t. t IN group_carrier (galois_group (l:B ring,
          laurent_base_change (rational_field,l) (h:real->B)
              (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
          (laurent_const l)) /\ is_base_change_aut_of l h f0 t0 t) /\
       (!y. y IN ring_carrier f0 ==> t0 y IN ring_carrier f0)
       ==> base_change_aut l h f0 (s0 o t0) =
           base_change_aut l h f0 s0 o base_change_aut l h f0 t0`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!u0. (?s. s IN group_carrier (galois_group (l:B ring,
          laurent_base_change (rational_field,l) (h:real->B)
              (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
          (laurent_const l)) /\ is_base_change_aut_of l h f0 u0 s)
           ==> base_change_aut l h f0 u0 IN group_carrier (galois_group (l:B
               ring,
          laurent_base_change (rational_field,l) (h:real->B)
              (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
          (laurent_const l)) /\
               is_base_change_aut_of l h f0 u0 (base_change_aut l h f0 u0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(fun th -> REWRITE_TAC[base_change_aut; th] THEN
                           MP_TAC(SELECT_RULE th)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `base_change_aut l h f0 s0 IN group_carrier (galois_group (l:B ring,
          laurent_base_change (rational_field,l) (h:real->B)
              (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
          (laurent_const l)) /\
      is_base_change_aut_of l h f0 s0 (base_change_aut l h f0 s0) /\
      base_change_aut l h f0 t0 IN group_carrier (galois_group (l:B ring,
          laurent_base_change (rational_field,l) (h:real->B)
              (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
          (laurent_const l)) /\
      is_base_change_aut_of l h f0 t0 (base_change_aut l h f0 t0)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `base_change_aut l h f0 s0 o base_change_aut l h f0 t0 IN group_carrier
         (galois_group (l:B ring,
          laurent_base_change (rational_field,l) (h:real->B)
              (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
          (laurent_const l)) /\
      is_base_change_aut_of l h f0 (s0 o t0)
       (base_change_aut l h f0 s0 o base_change_aut l h f0 t0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[el 3 (CONJUNCTS GALOIS_GROUP)]
         (ISPEC `galois_group (l:B ring,laurent_base_change (rational_field,l)
                   (h:real->B) (f0:(((1->num)->real)#((1->num)->real)->bool)
                       ring)) (laurent_const l)` GROUP_MUL)) THEN
        ASM_REWRITE_TAC[];
        RULE_ASSUM_TAC(REWRITE_RULE[is_base_change_aut_of]) THEN
        REWRITE_TAC[is_base_change_aut_of; o_THM] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC BASE_CHANGE_AUT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:real->B`;
        `f0:(((1->num)->real)#((1->num)->real)->bool) ring`;
                          `(s0:(((1->num)->real)#((1->num)->real)->bool)->
                              (((1->num)->real)#((1->num)->real)->bool)) o
                                  (t0:(((1->num)->real)#((1->num)->real)->
                                      bool)->(((1->num)->real)#((1->num)->
                                          real)->bool))`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o SPEC
        `(s0:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#(
            (1->num)->real)->bool)) o
                (t0:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                    real)#((1->num)->real)->bool))`) THEN
    EXISTS_TAC `base_change_aut (l:B ring) (h:real->B)
        (f0:(((1->num)->real)#((1->num)->real)->bool) ring) s0 o
                base_change_aut l h f0 t0` THEN
    ASM_REWRITE_TAC[]) in
 prove
 (`!(k:B ring) (h:real->B) (M:num) (d:num) (d':num).
     field k /\
     (!c. coprime(c,M)
          ==> (?s. s IN group_carrier
                     (galois_group (rational_field,x1_function_field M)
                       (laurent_const rational_field)) /\
                   is_diamond_aut M c s) /\
              (?s'. s' IN group_carrier
                      (galois_group (k,x1_function_field_bar k h M)
                        (laurent_const k)) /\
                    is_base_change_aut_of k h (x1_function_field M)
                      (diamond_aut M c) s')) /\
     coprime(d,M) /\ coprime(d',M)
     ==> diamond_one_bar k h M (d * d') =
         diamond_one_bar k h M d o diamond_one_bar k h M d'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `diamond_aut_bar k h M (d * d') =
    diamond_aut_bar (k:B ring) (h:real->B) M d o diamond_aut_bar k h M d'`
  ASSUME_TAC THENL
   [REWRITE_TAC[diamond_aut_bar] THEN
    MP_TAC(ISPECL [`M:num`; `d:num`; `d':num`] QH504_DIAMOND_AUT_MUL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC QH504_BASE_CHANGE_AUT_COMPOSE THEN
    ASM_SIMP_TAC[DIAMOND_AUT_IN_X1_FUNCTION_FIELD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[x1_function_field_bar]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[diamond_one_bar] THEN
  ONCE_REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[o_THM; GSYM IMAGE_o] THEN
  GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[o_THM; FRAG_EXTEND_COMPOSE] THEN
  GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[o_THM; GSYM IMAGE_o] THEN
  ASM_REWRITE_TAC[]);;

