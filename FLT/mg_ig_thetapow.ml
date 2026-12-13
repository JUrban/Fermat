(* ========================================================================= *)
(* Modular forms of even weight from functions on the modular curve: if xs   *)
(* lies in the field of q-expansions over C of a subgroup G of finite index  *)
(* in SL_2(Z) that contains T, and                                           *)
(*                                                                           *)
(*   xs^6 j^(4m) (j - 1728)^(3m) is integral over C[j],                      *)
(*   xs^2 j^m (j - 1728)^m       is integral over C[1/j],                    *)
(*                                                                           *)
(* then xs * theta(j)^m is the q-expansion of a modular form of weight 2 m   *)
(* on G (theta = q d/dq). The first condition bounds the poles of xs on the  *)
(* upper half plane by the zeros of (E4^2 E6)^m, the second bounds its       *)
(* growth at the cusps.                                                      *)
(*                                                                           *)
(* The proof is that of the theorem for cusp forms in                        *)
(* FLT/mg_diff_orders.ml: xs = E(f1) / E(f2) for forms f1, f2 of some        *)
(* weight w; f1 (E4^2 E6)^m / (f2 Delta^m) is holomorphic by the comparison  *)
(* of the analytic orders, and of moderate growth at every cusp by the       *)
(* comparison of FLT/mg_ig_slashbound.ml; the quotient is a form of          *)
(* weight 2 m, and theta(j) Delta = -E4^2 E6.                                *)
(* ========================================================================= *)

let mg_ig_thetapow_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_slashbound.ml";;

let mg_ig_thetapow_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("ig1b_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

let EXISTS_MODULAR_FORM_QEXP_EQ_MUL_THETAL_POW_OF_INTEGRAL = prove
 (`!G m (xs:ig1b_lc).
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     1 <= m /\
     xs IN ring_carrier
            (laurent_base_change (rational_field,complex_ring) Cx
               (qexp_function_field_c rational_field G)) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) xs 6)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (4 * m))
          (ring_pow (laurent_field complex_ring)
             (ring_sub (laurent_field complex_ring)
                (modular_jq complex_ring)
                (ring_of_num (laurent_field complex_ring) 1728))
             (3 * m)))) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (ring_inv (laurent_field complex_ring) (modular_jq complex_ring)
          INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) xs 2)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) m)
          (ring_pow (laurent_field complex_ring)
             (ring_sub (laurent_field complex_ring)
                (modular_jq complex_ring)
                (ring_of_num (laurent_field complex_ring) 1728)) m)))
     ==> ?f. modular_form (2 * m) G f /\
             laurent_embed complex_ring
                 (\k:1->num. qcoefficient (&1) f (k one)) =
             ring_mul (laurent_field complex_ring) xs
               (ring_pow (laurent_field complex_ring)
                  (laurent_theta complex_ring (modular_jq complex_ring)) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:mat2->bool`; `xs:ig1b_lc`]
    EXISTS_MODULAR_FORM_MUL_QEXPANSION_EQ_OF_MEM_LBC_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xs IN ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `xs IN ring_carrier
           (laurent_base_change (rational_field,complex_ring) Cx
              (qexp_function_field_c rational_field G))` THEN
    SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                  CX_NEG; CX_ADD; CX_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `G SUBSET group_carrier modular_group` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`] SUBGROUP_OF_IMP_SUBSET)
    THEN
    ASM_REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element
     (subring_generated (laurent_field complex_ring)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
      laurent_field complex_ring) I
     (ring_mul (laurent_field complex_ring)
       (ring_mul (laurent_field complex_ring)
         (ring_pow (laurent_field complex_ring) (xs:ig1b_lc) 6)
         (ring_pow (laurent_field complex_ring)
            (modular_jq complex_ring) (4 * m)))
       (ring_pow (laurent_field complex_ring)
         (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
            (laurent_const complex_ring (Cx(&1728)))) (3 * m)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `modular_jq complex_ring IN ring_carrier(laurent_field complex_ring) /\
      (!a. laurent_const complex_ring a IN
           ring_carrier(laurent_field complex_ring))`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING] THEN
      MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
      SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num (laurent_field complex_ring) 1728 =
      laurent_const complex_ring (Cx(&1728))`
    ASSUME_TAC THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING))) THEN
      DISCH_THEN(MP_TAC o SPEC `1728`) THEN
      REWRITE_TAC[COMPLEX_RING_OF_NUM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `4 * m`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!am z. am IN group_carrier modular_group /\ z IN upper_halfplane
           ==> modular_slash (&14) am
               (\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u) z =
               eisenstein_e 4 z pow 2 * eisenstein_e 6 z) /\
    (!am z. am IN group_carrier modular_group /\ z IN upper_halfplane
     ==> modular_slash (&12) am modular_discriminant z =
         modular_discriminant z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`14`; `\u. eisenstein_e 4 u pow 2 *
        eisenstein_e 6 u`; `am:mat2`; `z:complex`]
       LEVEL_ONE_SLASH_INVARIANT);
      MP_TAC(ISPECL [`12`; `modular_discriminant`; `am:mat2`; `z:complex`]
       LEVEL_ONE_SLASH_INVARIANT)] THEN
    ASM_REWRITE_TAC[EISNORM_4_SQ_6_MODULAR_FORM; MODULAR_FORM_DELTA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!am z. am IN G /\ z IN upper_halfplane
     ==> modular_slash (&w) am f1 z = f1 z) /\
    (!am z. am IN G /\ z IN upper_halfplane
     ==> modular_slash (&w) am f2 z = f2 z) /\
    f1 holomorphic_on upper_halfplane /\ f2 holomorphic_on upper_halfplane /\
    eisenstein_e 4 holomorphic_on upper_halfplane /\
        eisenstein_e 6 holomorphic_on upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[ARITH] (SPEC `4` EISNORM_MODULAR_FORM)) THEN
    MP_TAC(REWRITE_RULE[ARITH] (SPEC `6` EISNORM_MODULAR_FORM)) THEN
    MAP_EVERY UNDISCH_TAC
     [`modular_form w G (f1:complex->complex)`;
      `modular_form w G (f2:complex->complex)`] THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `w + 14 * m`; `w + 12 * m`; `2 * m`;
    `\u. (f1:complex->complex) u *
         (eisenstein_e 4 u pow 2 * eisenstein_e 6 u) pow m`;
    `\u. (f2:complex->complex) u * modular_discriminant u pow m`]
   EXISTS_MODULAR_FORM_MUL_EQ_OF_ANALYTIC_ORDER_LE_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT; ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`am:mat2`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(am:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [UNDISCH_TAC `G SUBSET group_carrier modular_group` THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`w:num`; `14`; `m:num`; `am:mat2`; `f1:complex->complex`;
        `\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`; `z:complex`]
       SLASH_MUL_INVARIANT_POW) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`am:mat2`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(am:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [UNDISCH_TAC `G SUBSET group_carrier modular_group` THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`w:num`; `12`; `m:num`; `am:mat2`; `f2:complex->complex`;
        `modular_discriminant`; `z:complex`]
       SLASH_MUL_INVARIANT_POW) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `~(!z. z IN upper_halfplane ==> (f2:complex->complex) z = Cx(&0))` THEN
      REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
                  MODULAR_DISCRIMINANT_NONZERO];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC ANALYTIC_ORDER_LE_OF_ISINTEGRAL_ADJOIN_JQ_POW THEN
      MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `w:num`; `xs:ig1b_lc`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `am:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC EVENTUALLY_NORM_SLASH_LE_OF_INTEGRAL_JQ_INV THEN
      MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `xs:ig1b_lc`] THEN
      ASM_REWRITE_TAC[GSYM(CONJUNCT1 COMPLEX_RING_CLAUSES)]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fq"))) THEN
  EXISTS_TAC `\z. (--Cx(&1)) pow m * (f:complex->complex) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (f:complex->complex) /\ qexp1 (f1:complex->complex) /\
    qexp1 (f2:complex->complex) /\ qexp1 modular_discriminant`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`2 * m`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MAT2_TPOW_1];
      MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MAT2_TPOW_1];
      MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MAT2_TPOW_1];
      MAP_EVERY EXISTS_TAC [`12`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MODULAR_FORM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\u. modular_discriminant u pow m) /\
    qexp1 (\u. (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m)
        /\
    qexp1 (\z. (--Cx(&1)) pow m * (f:complex->complex) z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_POW THEN ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPECL
       [`\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`; `m:num`]
       QEXP1_POW) THEN
      REWRITE_TAC[QEXP_NEG_EISNORM_4_SQ_6_THETA];
      MP_TAC(ISPECL [`(--Cx(&1)) pow m`; `f:complex->complex`]
        QEXP1_CMUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\u. (f2:complex->complex) u * modular_discriminant u pow m) /\
    qexp1 (\u. (f1:complex->complex) u *
               (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`f2:complex->complex`; `\u. modular_discriminant u pow m`]
        QEXP1_MUL);
      MP_TAC(ISPECL
       [`f1:complex->complex`;
        `\u. (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m`]
       QEXP1_MUL)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (f1:complex->complex) z *
            (--Cx(&1) * (eisenstein_e 4 z pow 2 * eisenstein_e 6 z)) pow m =
            ((--Cx(&1)) pow m * (f:complex->complex) z) *
            ((f2:complex->complex) z * modular_discriminant z pow m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "fq" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain(laurent_field complex_ring) /\
    laurent_theta complex_ring (modular_jq complex_ring) IN
    ring_carrier(laurent_field complex_ring) /\
    ~(laurent_embed complex_ring
      (\k:1->num. qcoefficient (&1) modular_discriminant (k one)) =
      ring_0 (laurent_field complex_ring)) /\
    ~(laurent_embed complex_ring
        (\k:1->num. qcoefficient (&1) (f2:complex->complex) (k one)) =
      ring_0 (laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD; FIELD_COMPLEX_RING;
             LAURENT_THETA; MODULAR_JQ] THEN
    CONJ_TAC THEN MATCH_MP_TAC LAURENT_EMBED_QCOEFF_NONZERO THEN
    ASM_REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO] THEN
    DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field complex_ring`;
    `ring_mul (laurent_field complex_ring)
      (laurent_embed complex_ring
        (\k:1->num. qcoefficient (&1) (f2:complex->complex) (k one)))
      (ring_pow (laurent_field complex_ring)
        (laurent_embed complex_ring
          (\k:1->num. qcoefficient (&1) modular_discriminant (k one))) m)`]
          THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; LAURENT_EMBED_QCOEFF_IN;
               INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_mul (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\k:1->num. qcoefficient (&1) (f1:complex->complex) (k one)))
     (ring_pow (laurent_field complex_ring)
       (ring_mul (laurent_field complex_ring)
         (laurent_theta complex_ring (modular_jq complex_ring))
         (laurent_embed complex_ring
           (\k:1->num. qcoefficient (&1) modular_discriminant (k one)))) m)`
           THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`; `m:num`]
     LAURENT_EMBED_QCOEFF_POW) THEN
    MP_TAC(ISPECL
     [`f1:complex->complex`;
      `\u. (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL
     [`\u. (f1:complex->complex) u *
           (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m`;
      `\u. ((--Cx(&1)) pow m * (f:complex->complex) u) *
           ((f2:complex->complex) u * modular_discriminant u pow m)`]
     LAURENT_EMBED_QCOEFF_UHP_EQ) THEN
    MP_TAC(ISPECL
     [`\z. (--Cx(&1)) pow m * (f:complex->complex) z`;
      `\u. (f2:complex->complex) u * modular_discriminant u pow m`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL [`f2:complex->complex`; `\u. modular_discriminant u pow m`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL [`modular_discriminant`; `m:num`] LAURENT_EMBED_QCOEFF_POW)
    THEN
    ASM_REWRITE_TAC[QEXP_NEG_EISNORM_4_SQ_6_THETA] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ASM_SIMP_TAC[RING_MUL_POW; LAURENT_EMBED_QCOEFF_IN] THEN
    UNDISCH_THEN
     `ring_mul (laurent_field complex_ring) xs
       (laurent_embed complex_ring
         (\k:1->num. qcoefficient (&1) (f2:complex->complex) (k one))) =
      laurent_embed complex_ring
       (\k:1->num. qcoefficient (&1) (f1:complex->complex) (k one))`
     (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `!(l:am ring) a b c d.
        ring_mul l (ring_mul l a b) (ring_mul l c d) =
        ring_mul l (ring_mul l a c) (ring_mul l b d)`) THEN
    ASM_SIMP_TAC[RING_POW; LAURENT_EMBED_QCOEFF_IN]]);;

let EXISTS_MODULAR_FORM_GAMMA1_QEXP_EQ_MUL_THETAL_POW_OF_INTEGRAL = prove
 (`!M m (xs:ig1b_lc).
     ~(M = 0) /\ 1 <= m /\
     xs IN ring_carrier
            (laurent_base_change (rational_field,complex_ring) Cx
               (qexp_function_field_c rational_field
                (congruence_subgroup_1 M))) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) xs 6)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (4 * m))
          (ring_pow (laurent_field complex_ring)
             (ring_sub (laurent_field complex_ring)
                (modular_jq complex_ring)
                (ring_of_num (laurent_field complex_ring) 1728))
             (3 * m)))) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (ring_inv (laurent_field complex_ring) (modular_jq complex_ring)
          INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) xs 2)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) m)
          (ring_pow (laurent_field complex_ring)
             (ring_sub (laurent_field complex_ring)
                (modular_jq complex_ring)
                (ring_of_num (laurent_field complex_ring) 1728)) m)))
     ==> ?f. modular_form (2 * m) (congruence_subgroup_1 M) f /\
             laurent_embed complex_ring
                 (\k:1->num. qcoefficient (&1) f (k one)) =
             ring_mul (laurent_field complex_ring) xs
               (ring_pow (laurent_field complex_ring)
                  (laurent_theta complex_ring (modular_jq complex_ring)) m)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EXISTS_MODULAR_FORM_QEXP_EQ_MUL_THETAL_POW_OF_INTEGRAL THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
    EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1];
    REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE]);;

remove_type_abbrev "ig1b_lc";;
the_interface := mg_ig_thetapow_saved_interface;;
type_invention_error := mg_ig_thetapow_saved_tie;;
