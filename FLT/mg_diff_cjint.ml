(* ========================================================================= *)
(* Integrality of the Laurent series attached to a cusp form of weight two   *)
(* on a congruence subgroup: if G contains Gamma(n) and the translation T,   *)
(* f is a cusp form of weight 2 on G and Y * theta(J) is the q-expansion of  *)
(* f (J the Laurent series of the j-invariant, theta = q d/dq), then         *)
(*   Y^6 J^4 (J - 1728)^3              is integral over C[J],                *)
(*   Y^(2n) J^(n+1) (J - 1728)^n       is integral over C[1/J].              *)
(*                                                                           *)
(* The proofs are those of the two theorems for Gamma_0(n) of                *)
(* FLT/modcurve_thetajint.ml and FLT/modcurve_thetajinvint.ml                *)
(* (ISINTEGRAL_ADJOIN_COEFF_EMB_JQ_OF_MUL_THETAL_EQ_QEXPANSION and           *)
(* ISINTEGRAL_ADJOIN_COEFF_EMB_JQ_INV_OF_MUL_THETAL_EQ_QEXPANSION), which    *)
(* use the group only through the translation and through Gamma(n): f^6 /    *)
(* Delta is invariant under Gamma(n) and has a monic relation over C[j]      *)
(* that transfers to the q-expansions.                                       *)
(*                                                                           *)
(*   MODULAR_FORM_MULT_PERIODIC_T                                            *)
(*   CUSP_FORM_GAMMAN_POW_DIV_DELTA_BOUNDED                                  *)
(*   ISINTEGRAL_ADJOIN_JQ_OF_MUL_THETAL_EQ_QEXP_OF_FINITE_INDEX              *)
(*   CUSP_FORM_GAMMAN_SLASH_POW_DIV_DELTA_BOUNDED                            *)
(*   ISINTEGRAL_ADJOIN_JQ_INV_OF_MUL_THETAL_EQ_QEXP_OF_GAMMA_LE              *)
(* ========================================================================= *)

let mg_diff_cjint_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_diamond.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_jintegral.ml";;
type_invention_error := false;;
needs "FLT/mf_eisint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_thetaj.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_thetajint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_thetajinvint.ml";;
type_invention_error := true;;

let mg_diff_cjint_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A form on a set of matrices that contains the translation has period 1.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_MULT_PERIODIC_T = prove
 (`!k G m f z.
        modular_form_mult k G m f /\ sl2_t IN G /\ m sl2_t = Cx(&1) /\
        z IN upper_halfplane
        ==> f(z + Cx(&1)) = f z`,
  REWRITE_TAC[modular_form_mult] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
  ASM_REWRITE_TAC[SLASH_T; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* For a cusp form f of weight 2 on a set G of matrices that contains        *)
(* Gamma(n), the function f^6 / Delta is holomorphic, invariant under        *)
(* Gamma(n), and its translates times Delta are bounded at infinity.         *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_GAMMAN_POW_DIV_DELTA_BOUNDED = prove
 (`!n G (f:complex->complex).
     cusp_form 2 G f /\ principal_congruence_subgroup n SUBSET G
     ==> (\z. f z pow 6 / modular_discriminant z) holomorphic_on
         upper_halfplane /\
         (!C z. C IN principal_congruence_subgroup n /\ z IN upper_halfplane
                ==> f(fractional_linear C z) pow 6 /
                    modular_discriminant(fractional_linear C z) =
                    f z pow 6 / modular_discriminant z) /\
         (!B. B IN group_carrier modular_group
              ==> bounded_at_infinity
                    (\z. f(fractional_linear B z) pow 6 /
                     modular_discriminant(fractional_linear B z) *
                         modular_discriminant z pow 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "van"))) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_discriminant(fractional_linear A z) =
              automorphy_factor A z pow 12 * modular_discriminant z`
  (LABEL_TAC "dl") THENL
   [REPEAT STRIP_TAC THEN MP_TAC MODULAR_FORM_DELTA THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; MODULAR_SLASH_NUM] THEN
    DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `z:complex`] o
               CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`A:mat2`; `z:complex`] JFAC_NONZERO_UHP) THEN
    ASM_SIMP_TAC[SL2Z_DET_POS] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT((MATCH_MP_TAC HOLOMORPHIC_ON_DIV ORELSE
            MATCH_MP_TAC HOLOMORPHIC_ON_POW) THEN REPEAT CONJ_TAC) THEN
    ASM_REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
                    MODULAR_DISCRIMINANT_NONZERO];
    MAP_EVERY X_GEN_TAC [`C:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(C:mat2) IN group_carrier modular_group /\
        C IN G` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMAN_SUBSET_SL2Z; SUBSET];
      ALL_TAC] THEN
    USE_THEN "inv" (MP_TAC o REWRITE_RULE[MODULAR_SLASH_NUM] o C MATCH_MP
      (CONJ (ASSUME `(C:mat2) IN G`)
       (ASSUME `(z:complex) IN upper_halfplane`))) THEN
    USE_THEN "dl" (MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(C:mat2) IN group_carrier modular_group`)
       (ASSUME `(z:complex) IN upper_halfplane`))) THEN
    MP_TAC(SPECL [`C:mat2`; `z:complex`] JFAC_NONZERO_UHP) THEN
    ASM_SIMP_TAC[SL2Z_DET_POS] THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `bounded_at_infinity
        (\z. modular_slash (&2) B (f:complex->complex) z
                                           pow 6)`
    MP_TAC THENL
     [MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN
      MATCH_MP_TAC VANISHING_IMP_BOUNDED_AT_INFINITY THEN
      REWRITE_TAC[ETA_AX] THEN
      USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[MODULAR_SLASH_NUM] THEN
    USE_THEN "dl" (MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(B:mat2) IN group_carrier modular_group`)
       (ASSUME `(z:complex) IN upper_halfplane`))) THEN
    MP_TAC(SPECL [`B:mat2`; `z:complex`] JFAC_NONZERO_UHP) THEN
    ASM_SIMP_TAC[SL2Z_DET_POS] THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* For a cusp form f of weight 2 on G (G contains Gamma(n) and T) and a      *)
(* complex Laurent series Y with Y * theta(J) the q-expansion of f, the      *)
(* series Y^6 * J^4 * (J - 1728)^3 is integral over C[J]: theta(J)^6 =       *)
(* J^4 (J - 1728)^3 Delta, so the series is F^6 / Delta, F the q-expansion   *)
(* of f, and f^6 / Delta has a monic relation over C[j]                      *)
(* (GAMMAN_MODFUN_INTEGRAL_J) that transfers to the q-expansions. Here G     *)
(* contains a principal congruence subgroup.                                 *)
(* ------------------------------------------------------------------------- *)

let ISINTEGRAL_ADJOIN_JQ_OF_MUL_THETAL_EQ_QEXP_OF_FINITE_INDEX =
  let alg = INTEGRAL_DOMAIN_RULE
   `!(r:B ring) y t j c d u.
      integral_domain r /\ y IN ring_carrier r /\ t IN ring_carrier r /\
      j IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
      u IN ring_carrier r /\ ring_mul r d u = ring_1 r /\
      ring_pow r t 6 =
      ring_mul r (ring_mul r (ring_pow r j 4)
                   (ring_pow r (ring_sub r j c) 3)) d
      ==> ring_mul r (ring_mul r (ring_pow r y 6) (ring_pow r j 4))
            (ring_pow r (ring_sub r j c) 3) =
          ring_mul r (ring_pow r (ring_mul r y t) 6) u` in
  prove
   (`!n G (f:complex->complex) Y.
       ~(n = 0) /\ cusp_form 2 G f /\
           principal_congruence_subgroup n SUBSET G /\ sl2_t IN G /\
       Y IN ring_carrier
           (laurent_field complex_ring) /\
       (!i:int. laurent_coeff complex_ring i (ring_mul (laurent_field
           complex_ring) Y (laurent_theta complex_ring (modular_jq
           complex_ring))) =
                if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0))
       ==> integral_element
            (subring_generated (laurent_field complex_ring)
              ((modular_jq complex_ring) INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             (laurent_field complex_ring)) I
            (ring_mul (laurent_field complex_ring) (ring_mul (laurent_field
                complex_ring) (ring_pow (laurent_field complex_ring) Y 6)
                (ring_pow (laurent_field complex_ring) (modular_jq
                complex_ring) 4))
              (ring_pow (laurent_field complex_ring)
                (ring_sub (laurent_field complex_ring) (modular_jq
                    complex_ring) (laurent_const complex_ring (Cx(&1728))))
                    3))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `modular_form_mult 2 G (\A. Cx(&1)) (f:complex->complex)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULAR_FORM_ALT; CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC]
     THEN
    MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(modular_jq complex_ring) IN ring_carrier (laurent_field complex_ring)
         /\ (laurent_theta complex_ring (modular_jq complex_ring)) IN
         ring_carrier (laurent_field complex_ring) /\
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))) IN
          ring_carrier (laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[MODULAR_JQ; LAURENT_THETA; FIELD_COMPLEX_RING] THEN
      MATCH_MP_TAC(CONJUNCT1(MATCH_MP LRF_EMBED FIELD_COMPLEX_RING)) THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
               COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
               FINITE_MONOMIAL_VARS_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field complex_ring) Y (laurent_theta
        complex_ring (modular_jq complex_ring)) = (laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) f (m one)))` (LABEL_TAC "YF") THENL
     [MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_COMPLEX_RING; LAURENT_COEFF_EMBED; COEFF;
               POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
               COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
               FINITE_MONOMIAL_VARS_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m (laurent_embed
                   complex_ring (\m:1->num. qcoefficient (&1) f (m one))) *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
               (:int)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_LAURENT_USUMS THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC; CUSP_FORM_IMP_MODULAR_FORM];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_T THEN
        MAP_EVERY EXISTS_TAC [`2`; `G:mat2->bool`; `\A:mat2. Cx(&1)`] THEN
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[MODULAR_FORM_MULT_BOUNDED]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const complex_ring (Cx(&1728)) = ring_of_num (laurent_field
         complex_ring) 1728`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `1728` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)))) THEN
      REWRITE_TAC[COMPLEX_RING_OF_NUM] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC LAURENT_THETA_JQ_POW6_COMPLEX THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `~((laurent_coeffmap (rational_field,complex_ring) Cx
        delta_series) = ring_0 (laurent_field complex_ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPEC `ii` HASSUM_DELTA_SERIES_COMPLEX_QPARAM) THEN
      ASM_SIMP_TAC[II_IN_UPPER_HALFPLANE; LRF_COEFF_0; FIELD_COMPLEX_RING;
                   COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO] THEN
      DISCH_TAC THEN MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_NONZERO) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`(:int)`; `\m:int. Cx(&0)`] FAMILY_SUMS_UNIQUE) THEN
      ASM_REWRITE_TAC[USUMS_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field complex_ring) (ring_mul (laurent_field
         complex_ring) (ring_pow (laurent_field complex_ring) Y 6) (ring_pow
         (laurent_field complex_ring) (modular_jq complex_ring) 4))
        (ring_pow (laurent_field complex_ring) (ring_sub (laurent_field
            complex_ring) (modular_jq complex_ring) (ring_of_num
            (laurent_field complex_ring) 1728)) 3) =
      ring_mul (laurent_field complex_ring) (ring_pow (laurent_field
          complex_ring)
              (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f
          (m one))) 6) (ring_inv (laurent_field complex_ring)
          (laurent_coeffmap (rational_field,complex_ring) Cx delta_series))`
    SUBST1_TAC THENL
     [USE_THEN "YF" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC alg THEN EXISTS_TAC `(laurent_coeffmap
          (rational_field,complex_ring) Cx delta_series)` THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_INV; RING_OF_NUM;
                   FIELD_MUL_RINV];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `G:mat2->bool`; `f:complex->complex`]
      CUSP_FORM_GAMMAN_POW_DIV_DELTA_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `1`; `\z. (f:complex->complex) z pow 6 /
      modular_discriminant z`]
      GAMMAN_MODFUN_INTEGRAL_J) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `nn:num`
      (X_CHOOSE_THEN `c:num->num->complex` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC HASSUM_QPARAM_INTEGRAL_ADJOIN_JQ_OF_MONIC_JINV THEN
    MAP_EVERY EXISTS_TAC
     [`\z. (f:complex->complex) z pow 6`; `modular_discriminant`;
      `\z. (f:complex->complex) z pow 6 /
          modular_discriminant z`; `d:num`; `nn:num`;
      `c:num->num->complex`] THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[RING_POW; HASSUM_DELTA_SERIES_COMPLEX_QPARAM;
                 COMPLEX_DIV_RMUL; MODULAR_DISCRIMINANT_NONZERO] THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_REWRITE_TAC[REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* For a cusp form f of weight 2 on G containing Gamma(N) and A in SL2(Z),   *)
(* (f|A)^(2N) / Delta is bounded at infinity (f|A has period N).             *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_GAMMAN_SLASH_POW_DIV_DELTA_BOUNDED = prove
 (`!N G (f:complex->complex) A.
        ~(N = 0) /\ cusp_form 2 G f /\
            principal_congruence_subgroup N SUBSET G /\
                A IN group_carrier modular_group
        ==> bounded_at_infinity
            (\z. modular_slash (&2) A f z pow (2 * N) /
             modular_discriminant z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `cusp_form 2 G f`) THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&N:real`; `modular_slash (&2) A f`]
    QPERIODIC_VANISHING_DIV_QNOME_BOUNDED)
  THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ];
      MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[INT_LT_01];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\z. modular_slash (&2) A f z pow (2 * N) / modular_discriminant z) =
    (\z. (modular_slash (&2) A f z / nome (&N) z) pow (2 * N) *
         (nome (&1) z * (nome (&1) z / modular_discriminant z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    MP_TAC(SPECL [`N:num`; `z:complex`] QNOME_1_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_POW_MUL; COMPLEX_POW_DIV] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    ASM_CASES_TAC `modular_discriminant z = Cx(&0)` THEN
    ASM_REWRITE_TAC[complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO] THEN
    MP_TAC(SPECL [`&N:real`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN
    REWRITE_TAC[ETA_AX; BOUNDED_AT_INFINITY_QNOME_1;
                BOUNDED_AT_INFINITY_QNOME_DIV_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* With the same f and Y, the series Y^(2n) J^(n+1) (J - 1728)^n is integral *)
(* over C[1/J]: its sixth power x satisfies x J^(2n) = F^(12n) J^6 /         *)
(* Delta^(2n), the q-expansion of the Gamma(n)-invariant function Z =        *)
(* (f^6 / Delta)^(2n) j^6 with (Z o A) Delta^(2n) bounded; the relation of   *)
(* Z over C[j] with bounded degrees divides by J^(2nd) into a monic          *)
(* relation of x over C[1/J].                                                *)
(* ------------------------------------------------------------------------- *)

let ISINTEGRAL_ADJOIN_JQ_INV_OF_MUL_THETAL_EQ_QEXP_OF_GAMMA_LE =
  let alg = INTEGRAL_DOMAIN_RULE
   `!(r:B ring) p q rr u dn tn fn j.
      integral_domain r /\ p IN ring_carrier r /\ q IN ring_carrier r /\
      rr IN ring_carrier r /\ u IN ring_carrier r /\ dn IN ring_carrier r /\
      tn IN ring_carrier r /\ fn IN ring_carrier r /\ j IN ring_carrier r /\
      ring_mul r dn u = ring_1 r /\ fn = ring_mul r p tn /\
      ring_pow r tn 6 =
      ring_mul r (ring_mul r (ring_pow r q 4) (ring_pow r rr 3)) dn
      ==> ring_mul r (ring_mul r (ring_pow r fn 12) (ring_pow r j 6))
                     (ring_pow r u 2) =
          ring_mul r (ring_pow r (ring_mul r (ring_mul r (ring_pow r p 2)
                                    (ring_mul r q j)) rr) 6)
                     (ring_pow r q 2)` in
  prove
   (`!n G (f:complex->complex) Y.
       ~(n = 0) /\ cusp_form 2 G f /\
           principal_congruence_subgroup n SUBSET G /\ sl2_t IN G /\
       Y IN ring_carrier
           (laurent_field complex_ring) /\
       (!i:int. laurent_coeff complex_ring i (ring_mul (laurent_field
           complex_ring) Y (laurent_theta complex_ring (modular_jq
           complex_ring))) =
                if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0))
       ==> integral_element
            (subring_generated (laurent_field complex_ring)
              (ring_inv (laurent_field complex_ring) (modular_jq complex_ring)
               INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             laurent_field complex_ring) I
            (ring_mul (laurent_field complex_ring) (ring_mul (laurent_field
                complex_ring) (ring_pow (laurent_field complex_ring) Y (2 * n))
                (ring_pow (laurent_field complex_ring) (modular_jq
                complex_ring) (n + 1)))
              (ring_pow (laurent_field complex_ring)
                (ring_sub (laurent_field complex_ring) (modular_jq
                    complex_ring) (laurent_const complex_ring (Cx(&1728))))
                    n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `modular_form_mult 2 G (\A. Cx(&1)) (f:complex->complex)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULAR_FORM_ALT; CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC]
     THEN
    MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(modular_jq complex_ring) IN ring_carrier (laurent_field complex_ring)
         /\ (laurent_theta complex_ring (modular_jq complex_ring)) IN
         ring_carrier (laurent_field complex_ring) /\
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))) IN
          ring_carrier (laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[MODULAR_JQ; LAURENT_THETA; FIELD_COMPLEX_RING] THEN
      MATCH_MP_TAC(CONJUNCT1(MATCH_MP LRF_EMBED FIELD_COMPLEX_RING)) THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
               COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
               FINITE_MONOMIAL_VARS_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field complex_ring) Y (laurent_theta
        complex_ring (modular_jq complex_ring)) = (laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) f (m one)))` (LABEL_TAC "YF") THENL
     [MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_COMPLEX_RING; LAURENT_COEFF_EMBED; COEFF;
               POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
               COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
               FINITE_MONOMIAL_VARS_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m (laurent_embed
                   complex_ring (\m:1->num. qcoefficient (&1) f (m one))) *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
               (:int)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_LAURENT_USUMS THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC; CUSP_FORM_IMP_MODULAR_FORM];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_T THEN
        MAP_EVERY EXISTS_TAC [`2`; `G:mat2->bool`; `\A:mat2. Cx(&1)`] THEN
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[MODULAR_FORM_MULT_BOUNDED]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const complex_ring (Cx(&1728)) = ring_of_num (laurent_field
         complex_ring) 1728`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `1728` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)))) THEN
      REWRITE_TAC[COMPLEX_RING_OF_NUM] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC LAURENT_THETA_JQ_POW6_COMPLEX THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `~((laurent_coeffmap (rational_field,complex_ring) Cx
        delta_series) = ring_0 (laurent_field complex_ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPEC `ii` HASSUM_DELTA_SERIES_COMPLEX_QPARAM) THEN
      ASM_SIMP_TAC[II_IN_UPPER_HALFPLANE; LRF_COEFF_0; FIELD_COMPLEX_RING;
                   COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO] THEN
      DISCH_TAC THEN MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_NONZERO) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`(:int)`; `\m:int. Cx(&0)`] FAMILY_SUMS_UNIQUE) THEN
      ASM_REWRITE_TAC[USUMS_ZERO];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `G:mat2->bool`; `f:complex->complex`]
      CUSP_FORM_GAMMAN_POW_DIV_DELTA_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
            ==> modular_discriminant(fractional_linear A z) =
                automorphy_factor A z pow 12 * modular_discriminant z`
    (LABEL_TAC "dl") THENL
     [REPEAT STRIP_TAC THEN MP_TAC MODULAR_FORM_DELTA THEN
      REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; MODULAR_SLASH_NUM] THEN
      DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `z:complex`] o
                 CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`A:mat2`; `z:complex`] JFAC_NONZERO_UHP) THEN
      ASM_SIMP_TAC[SL2Z_DET_POS] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `2 * n`;
      `\z. ((f:complex->complex) z pow 6 / modular_discriminant z) pow
          (2 * n) *
           klein_j z pow 6`] GAMMAN_MODFUN_INTEGRAL_J_GRADED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
        ASM_REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
        MAP_EVERY X_GEN_TAC [`C:mat2`; `z:complex`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(C:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
         [ASM_SMT_TAC[GAMMAN_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR];
        X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`n:num`; `G:mat2->bool`; `f:complex->complex`;
                      `A:mat2`]
          CUSP_FORM_GAMMAN_SLASH_POW_DIV_DELTA_BOUNDED) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `bounded_at_infinity
            (\z.
             (modular_slash (&2) A f z pow (2 * n) / modular_discriminant z)
                 pow 6 *
                 (eisenstein_e 4 z pow 3) pow 6)`
        MP_TAC THENL
         [MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN CONJ_TAC THEN
          MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN REWRITE_TAC[ETA_AX] THEN
          MATCH_MP_TAC MODULAR_FORM_MULT_BOUNDED THEN
          MAP_EVERY EXISTS_TAC
          [`4`; `group_carrier modular_group`; `\A:mat2. Cx(&1)`] THEN
          REWRITE_TAC[GSYM MODULAR_FORM_ALT] THEN
          MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
          ALL_TAC] THEN
        MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
        MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[MODULAR_SLASH_NUM] THEN
        ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR] THEN
        USE_THEN "dl" (fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `(A:mat2) IN group_carrier modular_group`)
           (ASSUME `(z:complex) IN upper_halfplane`))])
            THEN
        REWRITE_TAC[klein_j] THEN
        MP_TAC(SPECL [`A:mat2`; `z:complex`] JFAC_NONZERO_UHP) THEN
        ASM_SIMP_TAC[SL2Z_DET_POS] THEN
        MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
        SPEC_TAC(`2 * n`,`k:num`) THEN GEN_TAC THEN
        SUBGOAL_THEN
         `(inv(automorphy_factor A z pow 2) *
           (f:complex->complex)(fractional_linear A z)) pow k =
          inv((automorphy_factor A z pow k) pow 2) *
              f(fractional_linear A z) pow k /\
          (f(fractional_linear A z) pow 6 /
           (automorphy_factor A z pow 12 * modular_discriminant z)) pow k =
          (f(fractional_linear A z) pow k) pow 6 /
          ((automorphy_factor A z pow k) pow 12 *
           modular_discriminant z pow k)`
        (fun th -> REWRITE_TAC[th]) THENL
         [REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_INV; COMPLEX_POW_DIV;
                      COMPLEX_POW_POW] THEN
          REWRITE_TAC[ARITH_RULE `2 * k = k * 2 /\ 6 * k = k * 6 /\
                                  12 * k = k * 12`];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(modular_discriminant z pow k = Cx(&0))` MP_TAC THENL
         [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
         THEN
        REPEAT DISCH_TAC THEN
        SUBGOAL_THEN `~(automorphy_factor A z pow k = Cx(&0))` MP_TAC THENL
         [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
        UNDISCH_TAC `~(modular_discriminant z pow k = Cx(&0))` THEN
        UNDISCH_TAC `~(modular_discriminant z = Cx(&0))` THEN
        SPEC_TAC(`automorphy_factor A z pow k`,`b:complex`) THEN
        SPEC_TAC(`modular_discriminant z pow k`,`dk:complex`) THEN
        SPEC_TAC(`(f:complex->complex)(fractional_linear A z) pow
                 k`,`a:complex`) THEN
        SPEC_TAC(`eisenstein_e 4 z`,`e:complex`) THEN
        SPEC_TAC(`modular_discriminant z`,`dd:complex`) THEN
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `c:num->num->complex`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `~(modular_jq complex_ring = ring_0 (laurent_field complex_ring))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 LEVELONE_HAUPTMODUL_PACKAGE))) THEN
      DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC o
                 SPEC `Cx(&1)`) THEN
      MP_TAC(SPEC `z0:complex` HASSUM_JQ_COMPLEX_QPARAM) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                   COMPLEX_MUL_LZERO] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `Cx(&1) = Cx(&0)` MP_TAC THENL
       [MATCH_MP_TAC(ISPECL [`(:int)`; `\m:int. Cx(&0)`] FAMILY_SUMS_UNIQUE)
        THEN
        ASM_REWRITE_TAC[USUMS_ZERO];
        REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) f (m one)))
            6) (2 * n))
        (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) 6)`;
      `ring_pow (laurent_field complex_ring)
        (laurent_coeffmap (rational_field,complex_ring) Cx delta_series)
        (2 * n)`;
      `\z. ((f:complex->complex) z pow 6) pow (2 * n) * klein_j z pow 6`;
      `\z. modular_discriminant z pow (2 * n)`;
      `\z. ((f:complex->complex) z pow 6 / modular_discriminant z) pow
          (2 * n) *
           klein_j z pow 6`;
      `d:num`; `\i. (2 * n) * (d - i)`; `c:num->num->complex`]
     HASSUM_QPARAM_MONIC_JINV_LAURENT_RELATION) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_POW_EQ_0] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
        ASM_SIMP_TAC[RING_POW; REAL_LT_01] THEN CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
                 ASM_SIMP_TAC[RING_POW; REAL_LT_01]);
          MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
          ASM_REWRITE_TAC[REAL_LT_01; HASSUM_JQ_COMPLEX_QPARAM]];
        MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
        ASM_REWRITE_TAC[REAL_LT_01; HASSUM_DELTA_SERIES_COMPLEX_QPARAM];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_POW_DIV] THEN
        SUBGOAL_THEN `~(modular_discriminant z pow (2 * n) = Cx(&0))` MP_TAC
        THENL
         [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; CONV_TAC
          COMPLEX_FIELD]];
      DISCH_TAC] THEN
    SUBGOAL_THEN `ring_sub (laurent_field complex_ring) (modular_jq
      complex_ring)
                    (ring_of_num (laurent_field complex_ring) 1728) IN
                  ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mul (laurent_field complex_ring) (ring_mul
      (laurent_field complex_ring) (ring_pow (laurent_field complex_ring) Y (2
        * n)) (ring_pow (laurent_field complex_ring) (modular_jq complex_ring)
          (n + 1))) (ring_pow (laurent_field complex_ring) (ring_sub
            (laurent_field complex_ring) (modular_jq complex_ring)
              (ring_of_num (laurent_field complex_ring) 1728)) n)) IN
                ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring) SUBSET ring_carrier (laurent_field complex_ring) /\
                  (!i k. laurent_const complex_ring ((c:num->num->complex) i k)
                         IN IMAGE (laurent_const complex_ring) (ring_carrier
                           complex_ring))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
        SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; RING_HOMOMORPHISM_IN_CARRIER];
        REPEAT GEN_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_inv (laurent_field complex_ring) (laurent_coeffmap
      (rational_field,complex_ring) Cx delta_series)) IN ring_carrier
        (laurent_field complex_ring) /\
                  ring_mul (laurent_field complex_ring) (laurent_coeffmap
                    (rational_field,complex_ring) Cx delta_series) (ring_inv
                      (laurent_field complex_ring) (laurent_coeffmap
                        (rational_field,complex_ring) Cx delta_series)) =
                          ring_1 (laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field complex_ring) (ring_mul
      (laurent_field complex_ring) (ring_pow (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) (laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) f (m one))) 6) (2 * n)) (ring_pow
            (laurent_field complex_ring) (modular_jq complex_ring) 6))
              (ring_inv (laurent_field complex_ring) (ring_pow (laurent_field
                complex_ring) (laurent_coeffmap (rational_field,complex_ring)
                  Cx delta_series) (2 * n))) =
                  ring_mul (laurent_field complex_ring) (ring_pow
                    (laurent_field complex_ring) (ring_mul (laurent_field
                      complex_ring) (ring_mul (laurent_field complex_ring)
                        (ring_pow (laurent_field complex_ring) Y (2 * n))
                          (ring_pow (laurent_field complex_ring) (modular_jq
                            complex_ring) (n + 1))) (ring_pow (laurent_field
                              complex_ring) (ring_sub (laurent_field
                                complex_ring) (modular_jq complex_ring)
                                  (ring_of_num (laurent_field complex_ring)
                                    1728)) n)) 6) (ring_pow (laurent_field
                                      complex_ring) (modular_jq complex_ring)
                                        (2 * n))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV_POW] THEN
      SUBGOAL_THEN
       `(ring_pow (laurent_field complex_ring) (ring_pow (laurent_field
         complex_ring)
             (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f
           (m one))) 6) (2 * n)) = (ring_pow (laurent_field complex_ring)
             (ring_pow (laurent_field complex_ring) (laurent_embed
               complex_ring (\m:1->num. qcoefficient (&1) f (m one))) n) 12) /\
                 (ring_pow (laurent_field complex_ring) (ring_inv
                   (laurent_field complex_ring) (laurent_coeffmap
                     (rational_field,complex_ring) Cx delta_series)) (2 * n))
                       = (ring_pow (laurent_field complex_ring) (ring_pow
                         (laurent_field complex_ring) (ring_inv (laurent_field
                           complex_ring) (laurent_coeffmap
                             (rational_field,complex_ring) Cx delta_series))
                               n) 2) /\ ring_pow (laurent_field complex_ring)
                                 Y (2 * n) =
        ring_pow (laurent_field complex_ring) (ring_pow (laurent_field
          complex_ring) Y n) 2 /\
        ring_pow (laurent_field complex_ring) (modular_jq complex_ring) (n +
          1) = ring_mul (laurent_field complex_ring) (ring_pow (laurent_field
            complex_ring) (modular_jq complex_ring) n) (modular_jq
              complex_ring) /\
        ring_pow (laurent_field complex_ring) (modular_jq complex_ring) (2 *
          n) = ring_pow (laurent_field complex_ring) (ring_pow (laurent_field
            complex_ring) (modular_jq complex_ring) n) 2`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[RING_POW_POW; RING_POW_ADD; RING_POW_1] THEN
        REPEAT CONJ_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC alg THEN
      MAP_EVERY EXISTS_TAC [`ring_pow (laurent_field complex_ring)
        (laurent_coeffmap (rational_field,complex_ring) Cx delta_series) n`;
          `ring_pow (laurent_field complex_ring) (laurent_theta complex_ring
            (modular_jq complex_ring)) n`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_SUB; RING_OF_NUM;
                   RING_INV] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE];
        USE_THEN "YF" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_MUL_POW];
        TRANS_TAC EQ_TRANS `ring_pow (laurent_field complex_ring) (ring_pow
          (laurent_field complex_ring) (laurent_theta complex_ring (modular_jq
            complex_ring)) 6) n` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_POW; RING_MUL; RING_POW; RING_SUB; RING_OF_NUM]
        THEN ASM_SIMP_TAC[RING_POW_POW; RING_SUB; RING_OF_NUM] THEN
        REWRITE_TAC[MULT_SYM]];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_OF_POW THEN EXISTS_TAC `6` THEN
    ASM_REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION;
                    ARITH_EQ] THEN
    MP_TAC(ISPECL [`(laurent_field complex_ring)`; `IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring)`; `(modular_jq complex_ring)`;
        `ring_pow (laurent_field complex_ring) (ring_mul (laurent_field
          complex_ring) (ring_mul (laurent_field complex_ring) (ring_pow
            (laurent_field complex_ring) Y (2 * n)) (ring_pow (laurent_field
              complex_ring) (modular_jq complex_ring) (n + 1))) (ring_pow
                (laurent_field complex_ring) (ring_sub (laurent_field
                  complex_ring) (modular_jq complex_ring) (ring_of_num
                    (laurent_field complex_ring) 1728)) n)) 6`;
      `ring_mul (laurent_field complex_ring) (ring_mul (laurent_field
        complex_ring) (ring_pow (laurent_field complex_ring) (ring_pow
          (laurent_field complex_ring) (laurent_embed complex_ring (\m:1->num.
            qcoefficient (&1) f (m one))) 6) (2 * n)) (ring_pow (laurent_field
              complex_ring) (modular_jq complex_ring) 6)) (ring_inv
                (laurent_field complex_ring) (ring_pow (laurent_field
                  complex_ring) (laurent_coeffmap
                    (rational_field,complex_ring) Cx delta_series) (2 * n)))`;
                      `d:num`; `2 * n`;
      `\i k. laurent_const complex_ring ((c:num->num->complex) i k)`]
      INTEGRAL_ELEMENT_INV_OF_GRADED_MONIC) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW]);;

the_interface := mg_diff_cjint_saved_interface;;
type_invention_error := mg_diff_cjint_saved_tie;;
