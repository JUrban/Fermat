(* ========================================================================= *)
(* Ratios of modular forms and the field of level N: the q-expansion         *)
(* function field of a group G between Gamma(M) and SL2(Z) that contains T   *)
(* consists of ratios of modular forms for G, and it embeds in the field of  *)
(* modular functions of level M over the complex numbers.                    *)
(*                                                                           *)
(* The series of a modular form fm for a group that contains T is            *)
(* modular_form_series fm, the Laurent series of its q-expansion at width 1; *)
(* it represents fm (MODULAR_FORM_SERIES_QSUMS, with laurent_qsums of        *)
(* FLT/mg_cpx_qexp.ml), so products, sums, negatives and constants go to     *)
(* products, sums, negatives and constants (MODULAR_FORM_SERIES_MUL, _ADD,   *)
(* _NEG, _CONST), and the series is 0 only for the zero form                 *)
(* (MODULAR_FORM_SERIES_EQ_0). The Laurent series x with x * series(f2) =    *)
(* series(f1) for two forms of one weight for G, f2 not 0, form a subfield   *)
(* (modular_form_ratio, MODULAR_FORM_RATIO_SUBFIELD; the case of Gamma0(N)   *)
(* is GAMMA0_FORM_RATIO_SUBFIELD of FLT/modcurve_formratio.ml).              *)
(* ========================================================================= *)

let mg_cpx_forms_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cpx_qexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_heckeintegral.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_wptorspkg.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_frickeorbit.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_gamma0funfield.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_levelfracstable.ml";;

let mg_cpx_forms_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The series of a modular form for a group that contains T.                 *)
(* ------------------------------------------------------------------------- *)

let modular_form_series = new_definition
 `modular_form_series (fm:complex->complex) =
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) fm (m one))`;;

let MODULAR_FORM_T_PERIODIC = prove
 (`!w G fm z. modular_form w G fm /\ sl2_t IN G /\ z IN upper_halfplane
              ==> fm (z + Cx(&1)) = fm z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `fm:complex->complex`; `1`;
                `z:complex`] MODULAR_FORM_TPOW_PERIODIC) THEN
  ASM_REWRITE_TAC[MAT2_TPOW_1]);;

let MODULAR_FORM_SERIES_QSUMS = prove
 (`!w G fm. modular_form w G fm /\ sl2_t IN G
            ==> laurent_qsums (&1) (modular_form_series fm) fm`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_form_series] THEN
  MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN REWRITE_TAC[REAL_LT_01] THEN
  ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC; MODULAR_FORM_T_PERIODIC;
                MODULAR_FORM_BOUNDED_AT_INFINITY]);;

let MODULAR_FORM_SERIES_IN_CARRIER = prove
 (`!fm. modular_form_series fm IN ring_carrier(laurent_field complex_ring)`,
  REWRITE_TAC[modular_form_series; LAURENT_EMBED_COMPLEX_IN_CARRIER]);;

let MODULAR_FORM_SERIES_MUL = prove
 (`!w v G f1 f2.
        modular_form w G f1 /\ modular_form v G f2 /\ sl2_t IN G
        ==> modular_form_series (\z. f1 z * f2 z) =
            ring_mul (laurent_field complex_ring)
              (modular_form_series f1) (modular_form_series f2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`&1:real`; `\z:complex. (f1:complex->complex) z * f2 z`] THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_SERIES_QSUMS THEN
    MAP_EVERY EXISTS_TAC [`w + v:num`; `G:mat2->bool`] THEN
    ASM_SIMP_TAC[MODULAR_FORM_PRODUCT];
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN REWRITE_TAC[REAL_LT_01] THEN
    ASM_MESON_TAC[MODULAR_FORM_SERIES_QSUMS]]);;

let MODULAR_FORM_SERIES_ADD = prove
 (`!w G f1 f2.
        modular_form w G f1 /\ modular_form w G f2 /\ sl2_t IN G
        ==> modular_form_series (\z. f1 z + f2 z) =
            ring_add (laurent_field complex_ring)
              (modular_form_series f1) (modular_form_series f2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`&1:real`; `\z:complex. (f1:complex->complex) z + f2 z`] THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_SERIES_QSUMS THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
    ASM_SIMP_TAC[MODULAR_FORM_ADD];
    MATCH_MP_TAC LAURENT_QSUMS_ADD THEN
    ASM_MESON_TAC[MODULAR_FORM_SERIES_QSUMS]]);;

let MODULAR_FORM_SERIES_NEG = prove
 (`!w G f1. modular_form w G f1 /\ sl2_t IN G
            ==> modular_form w G (\z. --(f1 z)) /\
                modular_form_series (\z. --(f1 z)) =
                ring_neg (laurent_field complex_ring)
                         (modular_form_series f1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `--Cx(&1)`;
                  `f1:complex->complex`] MODULAR_FORM_CMUL) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
    DISCH_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`&1:real`; `\z:complex. --((f1:complex->complex) z)`] THEN
    REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MODULAR_FORM_SERIES_QSUMS];
      MATCH_MP_TAC LAURENT_QSUMS_NEG THEN
      ASM_MESON_TAC[MODULAR_FORM_SERIES_QSUMS]]]);;

let MODULAR_FORM_SERIES_CONST = prove
 (`!c. modular_form_series (\z. c) = laurent_const complex_ring c`,
  GEN_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`&1:real`; `\z:complex. (c:complex)`] THEN
  REWRITE_TAC[REAL_LT_01; LAURENT_QSUMS_CONST] THEN
  MATCH_MP_TAC MODULAR_FORM_SERIES_QSUMS THEN
  MAP_EVERY EXISTS_TAC [`0`; `(:mat2)`] THEN
  REWRITE_TAC[MODULAR_FORM_CONST; IN_UNIV]);;

let LAURENT_CONST_COMPLEX_0 = prove
 (`laurent_const complex_ring (Cx(&0)) =
   ring_0(laurent_field complex_ring)`,
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
   (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING))) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES]);;

let MODULAR_FORM_SERIES_EQ_0 = prove
 (`!w G fm. modular_form w G fm /\ sl2_t IN G
            ==> (modular_form_series fm =
                 ring_0(laurent_field complex_ring) <=>
                 !z. z IN upper_halfplane ==> fm z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `fm:complex->complex`]
    MODULAR_FORM_SERIES_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[LAURENT_QSUMS_ZERO];
    DISCH_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `fm:complex->complex`] THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC LAURENT_QSUMS_EQ THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM LAURENT_CONST_COMPLEX_0; LAURENT_QSUMS_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Ratios of modular forms of one weight for G form a subfield.              *)
(* ------------------------------------------------------------------------- *)

let modular_form_ratio = new_definition
 `modular_form_ratio (G:mat2->bool) x <=>
        x IN ring_carrier(laurent_field complex_ring) /\
        ?w f1 f2. modular_form w G f1 /\ modular_form w G f2 /\
                  ~(!z. z IN upper_halfplane ==> f2 z = Cx(&0)) /\
                  ring_mul (laurent_field complex_ring) x
                           (modular_form_series f2) =
                  modular_form_series f1`;;

let MODULAR_FORM_RATIO_CONST = prove
 (`!G c. modular_form_ratio G (laurent_const complex_ring c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_form_ratio] THEN
  SUBGOAL_THEN
   `laurent_const complex_ring c IN ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`0`; `\z:complex. (c:complex)`; `\z:complex. Cx(&1)`] THEN
  REWRITE_TAC[MODULAR_FORM_CONST; MODULAR_FORM_SERIES_CONST] THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01; CX_INJ] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]]);;

let FIELD_LAURENT_COMPLEX = prove
 (`field(laurent_field complex_ring) /\
   integral_domain(laurent_field complex_ring)`,
  SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN]);;

let MODULAR_FORM_RATIO_NEG = prove
 (`!G x. sl2_t IN G /\ modular_form_ratio G x
         ==> modular_form_ratio G
              (ring_neg (laurent_field complex_ring) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_form_ratio] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
     (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `\z:complex. --((f1:complex->complex) z)`;
    `f2:complex->complex`] THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `f1:complex->complex`]
    MODULAR_FORM_SERIES_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; MODULAR_FORM_SERIES_IN_CARRIER]);;

let MODULAR_FORM_RATIO_ADD = prove
 (`!G x y. sl2_t IN G /\ modular_form_ratio G x /\ modular_form_ratio G y
           ==> modular_form_ratio G
                (ring_add (laurent_field complex_ring) x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_form_ratio] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
       (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `g1:complex->complex`
       (X_CHOOSE_THEN `g2:complex->complex` STRIP_ASSUME_TAC)))))) THEN
  ASM_SIMP_TAC[RING_ADD] THEN STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  SUBGOAL_THEN
   `modular_form (w + v) G (\z. f1 z * g2 z) /\
    modular_form (w + v) G (\z. g1 z * f2 z) /\
    modular_form (w + v) G (\z. f2 z * g2 z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_form_series f2 = ring_0(laurent_field complex_ring)) /\
    ~(modular_form_series g2 = ring_0(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORM_SERIES_EQ_0]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w + v:num`;
    `\z:complex. (f1:complex->complex) z * (g2:complex->complex) z +
                 (g1:complex->complex) z * (f2:complex->complex) z`;
    `\z:complex. (f2:complex->complex) z * (g2:complex->complex) z`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`w + v:num`; `G:mat2->bool`;
      `\z:complex. (f1:complex->complex) z * (g2:complex->complex) z`;
      `\z:complex. (g1:complex->complex) z * (f2:complex->complex) z`]
     MODULAR_FORM_ADD) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`w + v:num`; `G:mat2->bool`;
      `\z:complex. (f2:complex->complex) z * (g2:complex->complex) z`]
     MODULAR_FORM_SERIES_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`w:num`; `v:num`; `G:mat2->bool`; `f2:complex->complex`;
                  `g2:complex->complex`] MODULAR_FORM_SERIES_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; MODULAR_FORM_SERIES_IN_CARRIER];
    MP_TAC(SPECL [`w:num`; `v:num`; `G:mat2->bool`; `f2:complex->complex`;
                  `g2:complex->complex`] MODULAR_FORM_SERIES_MUL) THEN
    MP_TAC(SPECL [`w:num`; `v:num`; `G:mat2->bool`; `f1:complex->complex`;
                  `g2:complex->complex`] MODULAR_FORM_SERIES_MUL) THEN
    MP_TAC(SPECL [`v:num`; `w:num`; `G:mat2->bool`; `g1:complex->complex`;
                  `f2:complex->complex`] MODULAR_FORM_SERIES_MUL) THEN
    MP_TAC(SPECL
     [`w + v:num`; `G:mat2->bool`;
      `\z:complex. (f1:complex->complex) z * (g2:complex->complex) z`;
      `\z:complex. (g1:complex->complex) z * (f2:complex->complex) z`]
     MODULAR_FORM_SERIES_ADD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    MATCH_MP_TAC(RING_RULE
     `!r x1 x2 a b:A.
        ring_mul r (ring_add r x1 x2) (ring_mul r a b) =
        ring_add r (ring_mul r (ring_mul r x1 a) b)
                   (ring_mul r (ring_mul r x2 b) a)`) THEN
    ASM_REWRITE_TAC[MODULAR_FORM_SERIES_IN_CARRIER]]);;

let MODULAR_FORM_RATIO_MUL = prove
 (`!G x y. sl2_t IN G /\ modular_form_ratio G x /\ modular_form_ratio G y
           ==> modular_form_ratio G
                (ring_mul (laurent_field complex_ring) x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_form_ratio] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
       (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `g1:complex->complex`
       (X_CHOOSE_THEN `g2:complex->complex` STRIP_ASSUME_TAC)))))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  SUBGOAL_THEN
   `modular_form (w + v) G (\z. f1 z * g1 z) /\
    modular_form (w + v) G (\z. f2 z * g2 z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_form_series f2 = ring_0(laurent_field complex_ring)) /\
    ~(modular_form_series g2 = ring_0(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORM_SERIES_EQ_0]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w + v:num`;
    `\z:complex. (f1:complex->complex) z * (g1:complex->complex) z`;
    `\z:complex. (f2:complex->complex) z * (g2:complex->complex) z`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL
     [`w + v:num`; `G:mat2->bool`;
      `\z:complex. (f2:complex->complex) z * (g2:complex->complex) z`]
     MODULAR_FORM_SERIES_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`w:num`; `v:num`; `G:mat2->bool`; `f2:complex->complex`;
                  `g2:complex->complex`] MODULAR_FORM_SERIES_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; MODULAR_FORM_SERIES_IN_CARRIER];
    MP_TAC(SPECL [`w:num`; `v:num`; `G:mat2->bool`; `f2:complex->complex`;
                  `g2:complex->complex`] MODULAR_FORM_SERIES_MUL) THEN
    MP_TAC(SPECL [`w:num`; `v:num`; `G:mat2->bool`; `f1:complex->complex`;
                  `g1:complex->complex`] MODULAR_FORM_SERIES_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    MATCH_MP_TAC(RING_RULE
     `!r x1 x2 a b:A.
        ring_mul r (ring_mul r x1 x2) (ring_mul r a b) =
        ring_mul r (ring_mul r x1 a) (ring_mul r x2 b)`) THEN
    ASM_REWRITE_TAC[MODULAR_FORM_SERIES_IN_CARRIER]]);;

let MODULAR_FORM_RATIO_INV = prove
 (`!G x. sl2_t IN G /\ modular_form_ratio G x
         ==> modular_form_ratio G
              (ring_inv (laurent_field complex_ring) x)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x = ring_0(laurent_field complex_ring)` THENL
   [ASM_REWRITE_TAC[RING_INV_0] THEN
    REWRITE_TAC[GSYM LAURENT_CONST_COMPLEX_0; MODULAR_FORM_RATIO_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[modular_form_ratio] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
     (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[RING_INV] THEN STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  SUBGOAL_THEN
   `~(modular_form_series f2 = ring_0(laurent_field complex_ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[MODULAR_FORM_SERIES_EQ_0]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `f2:complex->complex`; `f1:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `f1:complex->complex`]
      MODULAR_FORM_SERIES_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; MODULAR_FORM_SERIES_IN_CARRIER];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; MODULAR_FORM_SERIES_IN_CARRIER;
                 FIELD_MUL_LINV; RING_MUL_LID]]);;

let MODULAR_FORM_RATIO_SUBFIELD = prove
 (`!G. sl2_t IN G
       ==> {x | modular_form_ratio G x} subfield_of
           laurent_field complex_ring`,
  REPEAT STRIP_TAC THEN STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[modular_form_ratio];
    REWRITE_TAC[GSYM LAURENT_CONST_COMPLEX_0; MODULAR_FORM_RATIO_CONST];
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MODULAR_FORM_RATIO_CONST];
    ASM_MESON_TAC[MODULAR_FORM_RATIO_NEG];
    ASM_MESON_TAC[MODULAR_FORM_RATIO_ADD];
    ASM_MESON_TAC[MODULAR_FORM_RATIO_MUL];
    ASM_MESON_TAC[MODULAR_FORM_RATIO_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field of G over the complex numbers.             *)
(* ------------------------------------------------------------------------- *)

let INT_SERIES_C_COMPLEX = prove
 (`!fm p. is_integral_qexp fm p
          ==> int_series_c complex_ring p = modular_form_series fm`,
  REWRITE_TAC[IS_INTEGRAL_QEXP; INT_SERIES_C; modular_form_series;
              COMPLEX_RING_OF_INT] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `m:1->num` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]);;

let INT_FORM_RATIOS_C_COMPLEX = prove
 (`!G x. sl2_t IN G /\ x IN int_form_ratios_c complex_ring G
         ==> modular_form_ratio G x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
     (X_CHOOSE_THEN `f2:complex->complex`
       (X_CHOOSE_THEN `pf:(1->num)->int`
         (X_CHOOSE_THEN `pg:(1->num)->int` MP_TAC)))))) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `int_series_c complex_ring pf = modular_form_series f1 /\
    int_series_c complex_ring pg = modular_form_series f2`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INT_SERIES_C_COMPLEX]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  REWRITE_TAC[modular_form_ratio] THEN
  SIMP_TAC[RING_DIV; MODULAR_FORM_SERIES_IN_CARRIER] THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `f1:complex->complex`; `f2:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORM_SERIES_EQ_0];
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID; MODULAR_FORM_SERIES_IN_CARRIER]]);;

let QEXP_FUNCTION_FIELD_C_COMPLEX_RATIO = prove
 (`!G x. sl2_t IN G /\
         x IN ring_carrier(qexp_function_field_c complex_ring G)
         ==> modular_form_ratio G x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`; `{x | modular_form_ratio G x}`;
    `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
     int_form_ratios_c complex_ring G`]
   SUBFIELD_GENERATED_MINIMAL) THEN
  ASM_SIMP_TAC[MODULAR_FORM_RATIO_SUBFIELD; GSYM QEXP_FUNCTION_FIELD_C] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                MODULAR_FORM_RATIO_CONST] THEN
    ASM_MESON_TAC[INT_FORM_RATIOS_C_COMPLEX];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let EXISTS_MODULAR_FORM_MUL_QEXPANSION_EQ_OF_MEM_LBC_QEXP_FIELD = prove
 (`!G x. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
  sl2_t IN G /\
      x IN ring_carrier
            (laurent_base_change (rational_field,complex_ring) Cx
               (qexp_function_field_c rational_field G))
      ==> ?w f1 f2.
            modular_form w G f1 /\ modular_form w G f2 /\
            ~(!z. z IN upper_halfplane ==> f2 z = Cx(&0)) /\
            ring_mul (laurent_field complex_ring) x
              (laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) f2 (m one))) =
            laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) f1 (m one))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`G:mat2->bool`;
                `x:((1->num)->complex)#((1->num)->complex)->bool`]
    QEXP_FUNCTION_FIELD_C_COMPLEX_RATIO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `x IN ring_carrier
            (laurent_base_change (rational_field,complex_ring) Cx
               (qexp_function_field_c rational_field G))` THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FIELD_COMPLEX_RING];
    REWRITE_TAC[modular_form_ratio; modular_form_series] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For two forms f1, f2 of weight w for a group G between Gamma(M) and       *)
(* SL2(Z), the function f1 * f2^11 / Delta^w is holomorphic, invariant under *)
(* Gamma(M), and has poles of finite order at the cusps: it is a quotient of *)
(* two modular functions of level M (LEVEL_N_FORM_FRACTION, with             *)
(* LEVEL_FRACTION_OF_STABLE_FAMILY of FLT/mf_levelfracstable.ml).            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_TRANSFORM = prove
 (`!w G fm gm z. modular_form w G fm /\ gm IN G /\
  gm IN group_carrier modular_group /\ z IN upper_halfplane
                 ==> fm (fractional_linear gm z) =
                     automorphy_factor gm z pow w * fm z`,
  REWRITE_TAC[MODULAR_FORM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`gm:mat2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[SLASH_APPLY] THEN
  SUBGOAL_THEN `~(automorphy_factor gm z pow w = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    CONV_TAC COMPLEX_FIELD]);;

let MODULAR_FORM_QUOTIENT_HOLOMORPHIC = prove
 (`!w G f1 f2.
        modular_form w G f1 /\ modular_form w G f2
        ==> (\z. f1 z * f2 z pow 11 * inv(modular_discriminant z pow w))
            holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(f1:complex->complex) holomorphic_on upper_halfplane /\
    (f2:complex->complex) holomorphic_on upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT]]);;

let MODULAR_FORM_QUOTIENT_INVARIANT = prove
 (`!w G f1 f2 gm z.
        modular_form w G f1 /\ modular_form w G f2 /\
        gm IN G /\ gm IN group_carrier modular_group /\ z IN upper_halfplane
        ==> f1 (fractional_linear gm z) * f2 (fractional_linear gm z) pow 11 *
            inv(modular_discriminant (fractional_linear gm z) pow w) =
            f1 z * f2 z pow 11 * inv(modular_discriminant z pow w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `f1:complex->complex`; `gm:mat2`;
                `z:complex`] MODULAR_FORM_TRANSFORM) THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `f2:complex->complex`; `gm:mat2`;
                `z:complex`] MODULAR_FORM_TRANSFORM) THEN
  MP_TAC(SPECL [`gm:mat2`; `z:complex`] MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR)
  THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
  SUBGOAL_THEN
   `automorphy_factor gm z pow (12 * w) =
       automorphy_factor gm z pow w * automorphy_factor gm z pow (w * 11)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(automorphy_factor gm z pow w = Cx(&0)) /\
       ~(automorphy_factor gm z pow (w * 11) = Cx(&0)) /\
    ~(modular_discriminant z pow w = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR;
                 MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  SPEC_TAC(`automorphy_factor gm z pow (w * 11)`,`j11:complex`) THEN
  SPEC_TAC(`automorphy_factor gm z pow w`,`j1:complex`) THEN
  SPEC_TAC(`modular_discriminant z pow w`,`dw:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_FORM_QUOTIENT_CUSP_BOUNDED = prove
 (`!w G f1 f2 gm.
        modular_form w G f1 /\ modular_form w G f2 /\
            gm IN group_carrier modular_group
        ==> bounded_at_infinity
             (\z.
              (f1 (fractional_linear gm z) *
               f2 (fractional_linear gm z) pow 11 *
                   inv(modular_discriminant (fractional_linear gm z) pow w)) *
                  modular_discriminant z pow w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `bounded_at_infinity (modular_slash (&w) gm f1) /\
    bounded_at_infinity (modular_slash (&w) gm f2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MODULAR_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `bounded_at_infinity
       (\z. modular_slash (&w) gm f1 z * modular_slash (&w) gm f2 z pow 11)`
  MP_TAC THENL
   [MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
  MP_TAC(SPECL [`gm:mat2`; `z:complex`] MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR)
  THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
  SUBGOAL_THEN `automorphy_factor gm z pow (12 * w) =
      (automorphy_factor gm z pow w) pow 12`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(automorphy_factor gm z pow w = Cx(&0)) /\
       ~(modular_discriminant z pow w = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR;
                 MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  SPEC_TAC(`automorphy_factor gm z pow w`,`j1:complex`) THEN
  SPEC_TAC(`modular_discriminant z pow w`,`dw:complex`) THEN
  SPEC_TAC(`(f1:complex->complex) (fractional_linear gm z)`,`az:complex`) THEN
  SPEC_TAC(`(f2:complex->complex) (fractional_linear gm z)`,`bz:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let LEVEL_N_FORM_FRACTION = prove
 (`!M G w f1 f2.
        ~(M = 0) /\ G subgroup_of modular_group /\
            principal_congruence_subgroup M SUBSET G /\
        modular_form w G f1 /\ modular_form w G f2
        ==> ?a b. a IN ring_carrier(level_n_ring M) /\
                  b IN ring_carrier(level_n_ring M) /\
                  ~(b = ring_0 (level_n_ring M)) /\
                  !z. z IN upper_halfplane
                      ==> f1 z * f2 z pow 11 * b z =
                          a z * modular_discriminant z pow w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`;
    `\z. (f1:complex->complex) z * f2 z pow 11 *
        inv(modular_discriminant z pow w)`]
   LEVEL_FRACTION_OF_STABLE_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_QUOTIENT_HOLOMORPHIC THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_QUOTIENT_INVARIANT THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      REPEAT STRIP_TAC THEN EXISTS_TAC `w:num` THEN
      MATCH_MP_TAC MODULAR_FORM_QUOTIENT_CUSP_BOUNDED THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex->complex`
   (X_CHOOSE_THEN `b:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `RESTRICTION upper_halfplane (a:complex->complex) IN
       ring_carrier(level_n_ring M) /\
    RESTRICTION upper_halfplane (b:complex->complex) IN
        ring_carrier(level_n_ring M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LEVEL_N_RING_OF_CLASS THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`RESTRICTION upper_halfplane (a:complex->complex)`;
    `RESTRICTION upper_halfplane (b:complex->complex)`] THEN
  ASM_SIMP_TAC[LEVEL_N_RING_EQ_0] THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(modular_discriminant z pow w = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
     THEN
    SPEC_TAC(`modular_discriminant z pow w`,`dw:complex`) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Identities of functions on the upper half plane as identities of series   *)
(* at width M.                                                               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_UNIQUE_EQ = prove
 (`!h s s' fn fn'.
        &0 < h /\ laurent_qsums h s fn /\ laurent_qsums h s' fn' /\
        (!z. z IN upper_halfplane ==> fn z = fn' z)
        ==> s = s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `fn':complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
  EXISTS_TAC `fn:complex->complex` THEN ASM_REWRITE_TAC[]);;

let LAURENT_QSUMS_FUN_UNIQUE = prove
 (`!h s fn fn'.
        laurent_qsums h s fn /\ laurent_qsums h s fn'
        ==> !z. z IN upper_halfplane ==> fn z = fn' z`,
  REWRITE_TAC[laurent_qsums] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`(:int)`;
    `\m:int. laurent_coeff complex_ring m s *
             nome h (Cx(real_of_int m) * z)`] FAMILY_SUMS_UNIQUE) THEN
  ASM_SIMP_TAC[]);;

let MF_DELTA_QSUMS = prove
 (`!N. ~(N = 0)
       ==> ?s. laurent_qsums (&N) s modular_discriminant /\
               ~(s = ring_0(laurent_field complex_ring))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `laurent_embed complex_ring
     (\m:1->num. qcoefficient (&N) modular_discriminant (m one))` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
                    MF_DELTA_ADD_NUM] THEN
    MP_TAC(SPEC `1` BOUNDED_AT_INFINITY_DELTA_POW) THEN
    REWRITE_TAC[COMPLEX_POW_1; ETA_AX];
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LAURENT_QSUMS_ZERO) THEN
    DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO; IN_UPPER_HALFPLANE; IM_II;
                REAL_LT_01]]);;

let MODULAR_FORM_SERIES_QEXPAND_QSUMS = prove
 (`!M w G fm. ~(M = 0) /\ modular_form w G fm /\ sl2_t IN G
              ==> laurent_qsums (&M)
                   (laurent_qexpand complex_ring M (modular_form_series fm))
                   fm`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_QEXPAND THEN
  ASM_MESON_TAC[MODULAR_FORM_SERIES_QSUMS]);;

let LEVEL_N_FRACTION_SERIES = prove
 (`!M w f1 f2 a b sf1 sf2 sd.
        ~(M = 0) /\
        laurent_qsums (&M) sf1 f1 /\ laurent_qsums (&M) sf2 f2 /\
        laurent_qsums (&M) sd modular_discriminant /\
        a IN ring_carrier(level_n_ring M) /\
        b IN ring_carrier(level_n_ring M) /\
        (!z. z IN upper_halfplane
         ==> f1 z * f2 z pow 11 * b z = a z * modular_discriminant z pow w)
        ==> ring_mul (laurent_field complex_ring)
             (ring_mul (laurent_field complex_ring) sf1
               (ring_pow (laurent_field complex_ring) sf2 11))
             (level_n_qexp M b) =
            ring_mul (laurent_field complex_ring) (level_n_qexp M a)
             (ring_pow (laurent_field complex_ring) sd w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `a:complex->complex`] LEVEL_N_QEXP) THEN
  MP_TAC(SPECL [`M:num`; `b:complex->complex`] LEVEL_N_QEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qsums (&M) (ring_pow (laurent_field complex_ring) sf2 11)
                       (\z. f2 z pow 11) /\
    laurent_qsums (&M) (ring_pow (laurent_field complex_ring) sd w)
                       (\z. modular_discriminant z pow w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_POW THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qsums (&M)
     (ring_mul (laurent_field complex_ring) sf1
       (ring_pow (laurent_field complex_ring) sf2 11))
     (\z. f1 z * f2 z pow 11)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_QSUMS_UNIQUE_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`&M:real`;
    `\z:complex. (f1 z * f2 z pow 11) * (b:complex->complex) z`;
    `\z:complex. (a:complex->complex) z * modular_discriminant z pow w`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* A ratio f1 / f2 of two forms of one weight for G is a ratio p / q of two  *)
(* modular functions of level M, as an identity of series at width M.        *)
(* ------------------------------------------------------------------------- *)

let LEVEL_FRACTION_CROSS = INTEGRAL_DOMAIN_RULE
 `!(r:B ring) p q q11 d a1 b1 a2 b2.
      integral_domain r /\ p IN ring_carrier r /\ q IN ring_carrier r /\
      q11 IN ring_carrier r /\ d IN ring_carrier r /\
      a1 IN ring_carrier r /\ b1 IN ring_carrier r /\
      a2 IN ring_carrier r /\ b2 IN ring_carrier r /\
      ~(q11 = ring_0 r) /\ ~(d = ring_0 r) /\
      ring_mul r (ring_mul r p q11) b1 = ring_mul r a1 d /\
      ring_mul r (ring_mul r q q11) b2 = ring_mul r a2 d
      ==> ring_mul r (ring_mul r a1 b2) q = ring_mul r (ring_mul r a2 b1) p`;;

let LEVEL_FRACTION_NUMERATOR_NONZERO = prove
 (`!(r:B ring) q q11 d a2 b2.
      integral_domain r /\ q IN ring_carrier r /\
      q11 IN ring_carrier r /\ d IN ring_carrier r /\
      a2 IN ring_carrier r /\ b2 IN ring_carrier r /\
      ~(q = ring_0 r) /\ ~(q11 = ring_0 r) /\ ~(b2 = ring_0 r) /\
      ring_mul r (ring_mul r q q11) b2 = ring_mul r a2 d
      ==> ~(a2 = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `ring_mul r (ring_mul r q q11) (b2:B) = ring_mul r a2 d` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL]);;

let LEVEL_N_FORM_RATIO_FRACTION = prove
 (`!M G w f1 f2 sf1 sf2.
        ~(M = 0) /\ G subgroup_of modular_group /\
            principal_congruence_subgroup M SUBSET G /\
        modular_form w G f1 /\ modular_form w G f2 /\
        ~(!z. z IN upper_halfplane ==> f2 z = Cx(&0)) /\
        laurent_qsums (&M) sf1 f1 /\ laurent_qsums (&M) sf2 f2
        ==> ?p q. p IN ring_carrier(level_n_ring M) /\
                  q IN ring_carrier(level_n_ring M) /\
                  ~(q = ring_0 (level_n_ring M)) /\
                  ring_mul (laurent_field complex_ring)
                    (level_n_qexp M p) sf2 =
                  ring_mul (laurent_field complex_ring)
                    (level_n_qexp M q) sf1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `G:mat2->bool`; `w:num`; `f1:complex->complex`;
                `f2:complex->complex`] LEVEL_N_FORM_FRACTION) THEN
  MP_TAC(SPECL [`M:num`; `G:mat2->bool`; `w:num`; `f2:complex->complex`;
                `f2:complex->complex`] LEVEL_N_FORM_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:complex->complex`
   (X_CHOOSE_THEN `b2:complex->complex` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:complex->complex`
   (X_CHOOSE_THEN `b1:complex->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `M:num` MF_DELTA_QSUMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `sd:((1->num)->complex)#((1->num)->complex)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`M:num`; `w:num`; `f1:complex->complex`; `f2:complex->complex`;
    `a1:complex->complex`; `b1:complex->complex`;
    `sf1:((1->num)->complex)#((1->num)->complex)->bool`;
    `sf2:((1->num)->complex)#((1->num)->complex)->bool`;
    `sd:((1->num)->complex)#((1->num)->complex)->bool`]
   LEVEL_N_FRACTION_SERIES) THEN
  MP_TAC(SPECL
   [`M:num`; `w:num`; `f2:complex->complex`; `f2:complex->complex`;
    `a2:complex->complex`; `b2:complex->complex`;
    `sf2:((1->num)->complex)#((1->num)->complex)->bool`;
    `sf2:((1->num)->complex)#((1->num)->complex)->bool`;
    `sd:((1->num)->complex)#((1->num)->complex)->bool`]
   LEVEL_N_FRACTION_SERIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MP_TAC(SPEC `M:num` LEVEL_N_QEXP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sf1 IN ring_carrier(laurent_field complex_ring) /\
    sf2 IN ring_carrier(laurent_field complex_ring) /\
    sd IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[laurent_qsums]; ALL_TAC] THEN
  SUBGOAL_THEN `~(sf2 = ring_0(laurent_field complex_ring))` ASSUME_TAC
  THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[LAURENT_QSUMS_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(level_n_ring M)
        ==> level_n_qexp M x IN ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (level_n_ring M) a1 b2`; `ring_mul (level_n_ring M) a2 b1`] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               LEVEL_N_RING_INTEGRAL_DOMAIN] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field complex_ring) sf2 11 IN
    ring_carrier(laurent_field complex_ring) /\
    ~(ring_pow (laurent_field complex_ring) sf2 11 =
      ring_0(laurent_field complex_ring)) /\
    ring_pow (laurent_field complex_ring) sd w IN
    ring_carrier(laurent_field complex_ring) /\
    ~(ring_pow (laurent_field complex_ring) sd w =
      ring_0(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field complex_ring`;
      `sf2:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_pow (laurent_field complex_ring) sf2 11`;
      `ring_pow (laurent_field complex_ring) sd w`;
      `level_n_qexp M a2`; `level_n_qexp M b2`]
     LEVEL_FRACTION_NUMERATOR_NONZERO) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC LEVEL_FRACTION_CROSS THEN
    MAP_EVERY EXISTS_TAC
     [`ring_pow (laurent_field complex_ring) sf2 11`;
      `ring_pow (laurent_field complex_ring) sd w`] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The ratio p / q is kept by the elements of G.                             *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_FORM_RATIO_TRANSLATE = prove
 (`!M G w f1 f2 p q gm.
        ~(M = 0) /\ G subgroup_of modular_group /\ sl2_t IN G /\
        modular_form w G f1 /\ modular_form w G f2 /\
        ~(!z. z IN upper_halfplane ==> f2 z = Cx(&0)) /\
        p IN ring_carrier(level_n_ring M) /\
        q IN ring_carrier(level_n_ring M) /\
        (!z. z IN upper_halfplane ==> p z * f2 z = q z * f1 z) /\
        gm IN G /\
        level_n_translate gm p IN ring_carrier(level_n_ring M) /\
        level_n_translate gm q IN ring_carrier(level_n_ring M)
        ==> ring_mul (level_n_ring M) (level_n_translate gm p) q =
            ring_mul (level_n_ring M) (level_n_translate gm q) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SL2Z_GROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> p (fractional_linear gm z) * f2 z =
           q (fractional_linear gm z) * f1 z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `fractional_linear gm z` o check
                (is_forall o concl)) THEN
    ANTS_TAC THENL
    [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `f1:complex->complex`; `gm:mat2`;
                  `z:complex`] MODULAR_FORM_TRANSFORM) THEN
    MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `f2:complex->complex`; `gm:mat2`;
                  `z:complex`] MODULAR_FORM_TRANSFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor gm z pow w = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
      ALL_TAC] THEN
    SPEC_TAC(`automorphy_factor gm z pow w`,`j1:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ring_mul (level_n_ring M) (level_n_translate gm p) q z * f2 z =
            ring_mul (level_n_ring M) (level_n_translate gm q) p z * f2 z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LEVEL_N_RING_CLAUSES; RESTRICTION;
                 LEVEL_N_TRANSLATE_APPLY] THEN
    SUBGOAL_THEN
     `p z * f2 z = q z * f1 z /\
      p (fractional_linear gm z) * f2 z = q (fractional_linear gm z) * f1 z`
    MP_TAC THENL [ASM_SIMP_TAC[]; CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (level_n_ring M) (level_n_translate gm p) q IN
    ring_carrier(level_n_ring M) /\
    ring_mul (level_n_ring M) (level_n_translate gm q) p IN
    ring_carrier(level_n_ring M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul (level_n_ring M) (level_n_translate gm p) q` THEN
  ABBREV_TAC `u' = ring_mul (level_n_ring M) (level_n_translate gm q) p` THEN
  SUBGOAL_THEN `&0 < &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `w:num`; `G:mat2->bool`; `f2:complex->complex`]
    MODULAR_FORM_SERIES_QEXPAND_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`laurent_qexpand complex_ring M (modular_form_series f2)`,
           `sf2:((1->num)->complex)#((1->num)->complex)->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `sf2 IN ring_carrier(laurent_field complex_ring) /\
    ~(sf2 = ring_0(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[laurent_qsums]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[LAURENT_QSUMS_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `u:complex->complex`] LEVEL_N_QEXP) THEN
  MP_TAC(SPECL [`M:num`; `u':complex->complex`] LEVEL_N_QEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MP_TAC(SPEC `M:num` LEVEL_N_QEXP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `level_n_qexp M u = level_n_qexp M u'` MP_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field complex_ring`;
      `sf2:((1->num)->complex)#((1->num)->complex)->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[laurent_qsums];
      ASM_SMT_TAC[laurent_qsums];
      MATCH_MP_TAC LAURENT_QSUMS_UNIQUE_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`&M:real`; `\z:complex. (u:complex->complex) z * f2 z`;
        `\z:complex. (u':complex->complex) z * f2 z`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[ETA_AX]];
    ASM_SMT_TAC[RING_MONOMORPHISM_INJECTIVE_EQ]]);;

let LEVEL_FRACTION_CANCEL = INTEGRAL_DOMAIN_RULE
 `!(r:B ring) ey sp sq s1 s2.
      integral_domain r /\ ey IN ring_carrier r /\ sp IN ring_carrier r /\
      sq IN ring_carrier r /\ s1 IN ring_carrier r /\ s2 IN ring_carrier r /\
      ~(sq = ring_0 r) /\
      ring_mul r ey sq = sp /\ ring_mul r sp s2 = ring_mul r sq s1
      ==> ring_mul r ey s2 = s1`;;

let LEVEL_FRACTION_FIXED = INTEGRAL_DOMAIN_RULE
 `!(r:B ring) y1 y pn qn tp tq.
      integral_domain r /\ y1 IN ring_carrier r /\ y IN ring_carrier r /\
      pn IN ring_carrier r /\ qn IN ring_carrier r /\
      tp IN ring_carrier r /\ tq IN ring_carrier r /\
      ~(tq = ring_0 r) /\ ~(qn = ring_0 r) /\
      ring_mul r y1 tq = tp /\ ring_mul r y qn = pn /\
      ring_mul r tp qn = ring_mul r tq pn
      ==> y1 = y`;;

let LEVEL_N_FORM_RATIO_FIXED = prove
 (`!M G w f1 f2 (kn:B ring) f p q y gm ph.
        ~(M = 0) /\ G subgroup_of modular_group /\ sl2_t IN G /\
        field_of_fractions (level_n_ring M,kn) f /\
        modular_form w G f1 /\ modular_form w G f2 /\
        ~(!z. z IN upper_halfplane ==> f2 z = Cx(&0)) /\
        p IN ring_carrier(level_n_ring M) /\
        q IN ring_carrier(level_n_ring M) /\
        ~(q = ring_0 (level_n_ring M)) /\
        (!z. z IN upper_halfplane ==> p z * f2 z = q z * f1 z) /\
        y IN ring_carrier kn /\ ring_mul kn y (f q) = f p /\
        gm IN G /\
        (!fn. fn IN ring_carrier(level_n_ring M)
              ==> level_n_translate (mat2_adj gm) fn IN
                  ring_carrier(level_n_ring M)) /\
        ph IN group_carrier
               (galois_group (complex_ring,kn) (f o level_n_const)) /\
        (!fn. fn IN ring_carrier(level_n_ring M)
              ==> ph (f fn) = f (level_n_translate (mat2_adj gm) fn))
        ==> ph y = y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  SUBGOAL_THEN `mat2_adj gm IN G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SL2Z_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `G:mat2->bool`; `w:num`; `f1:complex->complex`;
    `f2:complex->complex`; `p:complex->complex`; `q:complex->complex`;
    `mat2_adj gm`] LEVEL_N_FORM_RATIO_TRANSLATE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field kn /\
    ring_homomorphism (level_n_ring M,kn) (f:(complex->complex)->B) /\
    (!x. x IN ring_carrier(level_n_ring M)
         ==> (f x = ring_0 kn <=> x = ring_0 (level_n_ring M)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_ALT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (kn,kn) (ph:B->B) /\
    (!x. x IN ring_carrier kn ==> (ph x = ring_0 kn <=> x = ring_0 kn))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_ALT_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `tp = level_n_translate (mat2_adj gm) p` THEN
  ABBREV_TAC `tq = level_n_translate (mat2_adj gm) q` THEN
  SUBGOAL_THEN
   `tp IN ring_carrier(level_n_ring M) /\ tq IN ring_carrier(level_n_ring M)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) tp IN ring_carrier kn /\
    f tq IN ring_carrier kn /\ f p IN ring_carrier kn /\
    f q IN ring_carrier kn`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:B->B) (f p) = f (tp:complex->complex) /\
    ph (f q) = f (tq:complex->complex)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((f:(complex->complex)->B) q = ring_0 kn) /\
    ~(f (tq:complex->complex) = ring_0 kn)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kn ((ph:B->B) y) (f (tq:complex->complex)) =
    f (tp:complex->complex)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kn ((f:(complex->complex)->B) tp) (f q) =
    ring_mul kn (f tq) (f p)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC LEVEL_FRACTION_FIXED THEN
  MAP_EVERY EXISTS_TAC
   [`kn:B ring`; `(f:(complex->complex)->B) p`;
    `(f:(complex->complex)->B) q`; `(f:(complex->complex)->B) tp`;
    `(f:(complex->complex)->B) tq`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The element of the field of level M with the series of f1 / f2.           *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_FORM_RATIO_ELEMENT = prove
 (`!M G w f1 f2 (kn:B ring) f.
        ~(M = 0) /\ G subgroup_of modular_group /\
            principal_congruence_subgroup M SUBSET G /\
        sl2_t IN G /\ field_of_fractions (level_n_ring M,kn) f /\
        modular_form w G f1 /\ modular_form w G f2 /\
        ~(!z. z IN upper_halfplane ==> f2 z = Cx(&0))
        ==> ?y. y IN ring_carrier kn /\
                ring_mul (laurent_field complex_ring)
                  (level_n_qemb M kn f y)
                  (laurent_qexpand complex_ring M (modular_form_series f2)) =
                laurent_qexpand complex_ring M (modular_form_series f1) /\
                !gm ph.
                   gm IN G /\
                   (!fn. fn IN ring_carrier(level_n_ring M)
                         ==> level_n_translate (mat2_adj gm) fn IN
                             ring_carrier(level_n_ring M)) /\
                   ph IN group_carrier
                          (galois_group (complex_ring,kn)
                                        (f o level_n_const)) /\
                   (!fn. fn IN ring_carrier(level_n_ring M)
                         ==> ph (f fn) =
                             f (level_n_translate (mat2_adj gm) fn))
                   ==> ph y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `w:num`; `G:mat2->bool`; `f1:complex->complex`]
    MODULAR_FORM_SERIES_QEXPAND_QSUMS) THEN
  MP_TAC(SPECL [`M:num`; `w:num`; `G:mat2->bool`; `f2:complex->complex`]
    MODULAR_FORM_SERIES_QEXPAND_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`laurent_qexpand complex_ring M (modular_form_series f2)`,
           `sf2:((1->num)->complex)#((1->num)->complex)->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`laurent_qexpand complex_ring M (modular_form_series f1)`,
           `sf1:((1->num)->complex)#((1->num)->complex)->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`M:num`; `G:mat2->bool`; `w:num`; `f1:complex->complex`;
    `f2:complex->complex`;
    `sf1:((1->num)->complex)#((1->num)->complex)->bool`;
    `sf2:((1->num)->complex)#((1->num)->complex)->bool`]
   LEVEL_N_FORM_RATIO_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:complex->complex`
   (X_CHOOSE_THEN `q:complex->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> p z * f2 z = q z * f1 z` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&M:real`;
      `ring_mul (laurent_field complex_ring) (level_n_qexp M p) sf2`;
      `\z:complex. (p:complex->complex) z * f2 z`;
      `\z:complex. (q:complex->complex) z * f1 z`]
     LAURENT_QSUMS_FUN_UNIQUE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LAURENT_QSUMS_MUL THEN
        ASM_SIMP_TAC[LEVEL_N_QEXP; ETA_AX];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_QSUMS_MUL THEN
        ASM_SIMP_TAC[LEVEL_N_QEXP; ETA_AX]];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field kn /\
    ring_homomorphism (level_n_ring M,kn) (f:(complex->complex)->B) /\
    (!x. x IN ring_carrier(level_n_ring M)
         ==> (f x = ring_0 kn <=> x = ring_0 (level_n_ring M)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_ALT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) p IN ring_carrier kn /\
    f q IN ring_carrier kn /\ ~(f q = ring_0 kn)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div kn ((f:(complex->complex)->B) p) (f q) IN ring_carrier kn /\
    ring_mul kn (ring_div kn (f p) (f q)) (f q) = f p`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  SPEC_TAC(`ring_div kn ((f:(complex->complex)->B) p) (f q)`,`y:B`) THEN
  GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `G:mat2->bool`; `w:num`; `f1:complex->complex`;
      `f2:complex->complex`; `kn:B ring`; `f:(complex->complex)->B`;
      `p:complex->complex`; `q:complex->complex`; `y:B`; `gm:mat2`;
      `ph:B->B`] LEVEL_N_FORM_RATIO_FIXED) THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MP_TAC(SPEC `M:num` LEVEL_N_QEXP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) (level_n_qemb M kn f (y:B))
                                          (level_n_qexp M q) =
    level_n_qexp M p`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC LEVEL_FRACTION_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`level_n_qexp M p`; `level_n_qexp M q`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; laurent_qsums]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of the q-expansion function field of G over a field k with  *)
(* a homomorphism io into the complex numbers: a series u in q over k goes   *)
(* to the series in q^(1/M) with coefficients mapped by io                   *)
(* (qexp_field_series_map), and for u in the function field that series is   *)
(* the q-expansion of one element of the field of level M, which the         *)
(* elements of G keep fixed (level_n_group_fixed).                           *)
(* ------------------------------------------------------------------------- *)

let qexp_field_series_map = new_definition
 `qexp_field_series_map (M:num) (k:A ring) (io:A->complex) u =
        laurent_qexpand complex_ring M
          (laurent_coeffmap (k,complex_ring) io u)`;;

let QEXP_FIELD_SERIES_MAP_MONOMORPHISM = prove
 (`!M (k:A ring) io.
        ~(M = 0) /\ field k /\ ring_homomorphism (k,complex_ring) io
        ==> ring_monomorphism (laurent_field k,laurent_field complex_ring)
                              (qexp_field_series_map M k io)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING;
               FIELD_IMP_NONTRIVIAL_RING] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field complex_ring`;
    `laurent_field complex_ring`;
    `laurent_coeffmap (k:A ring,complex_ring) io`;
    `laurent_qexpand complex_ring M`] RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP;
               RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_COMPLEX_RING] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; qexp_field_series_map]);;

let level_n_group_fixed = new_definition
 `level_n_group_fixed (M:num) (G:mat2->bool) (kn:B ring)
                      (f:(complex->complex)->B) y <=>
        y IN ring_carrier kn /\
        !gm ph. gm IN G /\
                (!fn. fn IN ring_carrier(level_n_ring M)
                      ==> level_n_translate (mat2_adj gm) fn IN
                          ring_carrier(level_n_ring M)) /\
                ph IN group_carrier
                       (galois_group (complex_ring,kn) (f o level_n_const)) /\
                (!fn. fn IN ring_carrier(level_n_ring M)
                      ==> ph (f fn) = f (level_n_translate (mat2_adj gm) fn))
                ==> ph y = y`;;

let LEVEL_N_GROUP_FIXED_SUBFIELD = prove
 (`!M G (kn:B ring) f.
        field kn ==> {y | level_n_group_fixed M G kn f y} subfield_of kn`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kn:B ring`;
    `{ph:B->B |
      ?gm. gm IN G /\
           (!fn. fn IN ring_carrier(level_n_ring M)
                 ==> level_n_translate (mat2_adj gm) fn IN
                     ring_carrier(level_n_ring M)) /\
           ph IN group_carrier
                  (galois_group (complex_ring,kn)
                     ((f:(complex->complex)->B) o level_n_const)) /\
           (!fn. fn IN ring_carrier(level_n_ring M)
                 ==> ph (f fn) = f (level_n_translate (mat2_adj gm) fn))}`]
   SUBFIELD_OF_COMMON_FIXPOINTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; IN_GALOIS_GROUP] THEN
    MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; level_n_group_fixed;
                LEFT_IMP_EXISTS_THM] THEN
    ((GEN_TAC THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [SWAP_FORALL_THM] THEN REFL_TAC) ORELSE
     MESON_TAC[])]);;

let LEVEL_N_GROUP_FIXED_CONST = prove
 (`!M G (kn:B ring) f c.
        G subgroup_of modular_group /\ field_of_fractions (level_n_ring M,kn) f
        ==> level_n_group_fixed M G kn f (f (level_n_const c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[level_n_group_fixed] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; LEVEL_N_CONST_IN_RING];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEVEL_N_CONST_IN_RING] THEN
    AP_TERM_TAC THEN
    MP_TAC(SPEC `mat2_adj gm` LEVEL_N_TRANSLATE_CLAUSES) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SL2Z_GROUP] THEN ASM SET_TAC[];
      SIMP_TAC[]]]);;

let LEVEL_N_FIXED_SERIES_CONST = prove
 (`!M G (k:A ring) io (kn:B ring) f c.
        ~(M = 0) /\ G subgroup_of modular_group /\ field k /\
        ring_homomorphism (k,complex_ring) io /\
        field_of_fractions (level_n_ring M,kn) f /\ c IN ring_carrier k
        ==> level_n_group_fixed M G kn f (f (level_n_const (io c))) /\
            level_n_qemb M kn f (f (level_n_const (io c))) =
            qexp_field_series_map M k io (laurent_const k c)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LEVEL_N_GROUP_FIXED_CONST THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
      LEVEL_N_QEMB) THEN
    ASM_REWRITE_TAC[qexp_field_series_map] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LEVEL_N_CONST_IN_RING; LEVEL_N_QEXP_CONST;
                 LAURENT_COEFFMAP_CONST; FIELD_COMPLEX_RING;
                 LAURENT_QEXPAND_CONST; COMPLEX_RING_CLAUSES; IN_UNIV]]);;

let INT_SERIES_C_CARRIER = prove
 (`!(k:A ring) p.
        field k ==> int_series_c k p IN ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (k:A ring) ((p:(1->num)->int) m)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; RING_OF_INT;
                SUBSET_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ASM_SIMP_TAC[LRF_EMBED; LAURENT_FIELD]]);;

let LEVEL_N_FIXED_SERIES_RATIO = prove
 (`!M G (k:A ring) io (kn:B ring) f x.
        ~(M = 0) /\ G subgroup_of modular_group /\
            principal_congruence_subgroup M SUBSET G /\
        sl2_t IN G /\ field k /\ ring_homomorphism (k,complex_ring) io /\
        field_of_fractions (level_n_ring M,kn) f /\
        x IN int_form_ratios_c k G
        ==> x IN ring_carrier(laurent_field k) /\
            ?y. level_n_group_fixed M G kn f y /\
                level_n_qemb M kn f y = qexp_field_series_map M k io x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `f2:complex->complex`
     (X_CHOOSE_THEN `pf:(1->num)->int`
       (X_CHOOSE_THEN `pg:(1->num)->int` MP_TAC))))) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN SUBST1_TAC THEN
  ASSUME_TAC FIELD_COMPLEX_RING THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  SUBGOAL_THEN
   `int_series_c (k:A ring) pf IN ring_carrier(laurent_field k) /\
    int_series_c k pg IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[INT_SERIES_C_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  MP_TAC(ISPECL [`M:num`; `k:A ring`; `io:A->complex`]
    QEXP_FIELD_SERIES_MAP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qexp_field_series_map M (k:A ring) io (int_series_c k pf) =
    laurent_qexpand complex_ring M (modular_form_series f1) /\
    qexp_field_series_map M k io (int_series_c k pg) =
    laurent_qexpand complex_ring M (modular_form_series f2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[qexp_field_series_map] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_INT_SERIES_C] THEN
    ASM_SMT_TAC[INT_SERIES_C_COMPLEX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand complex_ring M (modular_form_series f2) =
      ring_0(laurent_field complex_ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(!z. z IN upper_halfplane ==> f2 z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `f2:complex->complex`]
      MODULAR_FORM_SERIES_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(laurent_qexpand complex_ring M (modular_form_series f2) =
        ring_0(laurent_field complex_ring))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `w:num`; `f1:complex->complex`;
    `f2:complex->complex`; `kn:B ring`; `f:(complex->complex)->B`]
   LEVEL_N_FORM_RATIO_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[level_n_group_fixed] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field complex_ring`;
    `qexp_field_series_map M (k:A ring) io`] FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `laurent_qexpand complex_ring M (modular_form_series f1) IN
    ring_carrier(laurent_field complex_ring) /\
    laurent_qexpand complex_ring M (modular_form_series f2) IN
    ring_carrier(laurent_field complex_ring) /\
    level_n_qemb M kn f (y:B) IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_FORM_SERIES_IN_CARRIER] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN
   `ring_mul (laurent_field complex_ring) (level_n_qemb M kn f (y:B))
      (laurent_qexpand complex_ring M (modular_form_series f2)) =
    laurent_qexpand complex_ring M (modular_form_series f1)`
   (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]);;

let LEVEL_N_QEXP_FIELD_FIXED_SERIES = prove
 (`!M G (k:A ring) io (kn:B ring) f u.
        ~(M = 0) /\ G subgroup_of modular_group /\
            principal_congruence_subgroup M SUBSET G /\
        sl2_t IN G /\ field k /\ ring_homomorphism (k,complex_ring) io /\
        field_of_fractions (level_n_ring M,kn) f /\
        u IN ring_carrier(qexp_function_field_c k G)
        ==> u IN ring_carrier(laurent_field k) /\
            ?y. level_n_group_fixed M G kn f y /\
                level_n_qemb M kn f y = qexp_field_series_map M k io u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (kn:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `k:A ring`; `io:A->complex`]
    QEXP_FIELD_SERIES_MAP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ws = IMAGE (level_n_qemb M (kn:B ring) f)
               {y | level_n_group_fixed M G kn f y} INTER
         IMAGE (qexp_field_series_map M (k:A ring) io)
               (ring_carrier(laurent_field k))` THEN
  SUBGOAL_THEN `ws subfield_of laurent_field complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "ws" THEN MATCH_MP_TAC SUBFIELD_OF_INTER THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THENL
     [EXISTS_TAC `kn:B ring` THEN
      ASM_SIMP_TAC[LEVEL_N_GROUP_FIXED_SUBFIELD];
      EXISTS_TAC `laurent_field (k:A ring)` THEN
      ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field complex_ring`;
    `qexp_field_series_map M (k:A ring) io`;
    `ws:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   SUBFIELD_OF_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "ws" THEN REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] SUBFIELD_GENERATED_MINIMAL)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
    int_form_ratios_c k G`) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    EXPAND_TAC "ws" THEN REWRITE_TAC[IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`M:num`; `G:mat2->bool`; `k:A ring`; `io:A->complex`; `kn:B ring`;
        `f:(complex->complex)->B`; `c:A`] LEVEL_N_FIXED_SERIES_CONST) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[LAURENT_CONST];
      X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`M:num`; `G:mat2->bool`; `k:A ring`; `io:A->complex`; `kn:B ring`;
        `f:(complex->complex)->B`;
        `x:((1->num)->A)#((1->num)->A)->bool`]
       LEVEL_N_FIXED_SERIES_RATIO) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `u:((1->num)->A)#((1->num)->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ws" THEN
    REWRITE_TAC[IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* A map into the source of a monomorphism whose composite is a              *)
(* homomorphism is one.                                                      *)

let RING_HOMOMORPHISM_LIFT_MONOMORPHISM = prove
 (`!(r:A ring) (r1:B ring) (r2:C ring) th em ph.
        ring_homomorphism (r,r2) th /\ ring_monomorphism (r1,r2) em /\
        (!x. x IN ring_carrier r
             ==> ph x IN ring_carrier r1 /\ em (ph x) = th x)
        ==> ring_homomorphism (r,r1) ph`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r1:B ring`; `r2:C ring`; `em:B->C`]
    RING_MONOMORPHISM_INJECTIVE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1];
    ASM_SMT_TAC[RING_ADD; RING_HOMOMORPHISM_ADD];
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_MUL]]);;

let LEVEL_N_QEXP_FIELD_EMBEDDING = prove
 (`!M G (k:A ring) (io:A->complex) (kn:B ring) (f:(complex->complex)->B).
     ~(M = 0) /\ G subgroup_of modular_group /\
         principal_congruence_subgroup M SUBSET G /\
     sl2_t IN G /\ field k /\ ring_homomorphism (k,complex_ring) io /\
     field_of_fractions (level_n_ring M,kn) f
     ==> ?Ph. ring_homomorphism (qexp_function_field_c k G,kn) Ph /\
              (!u. u IN ring_carrier(qexp_function_field_c k G)
                   ==> level_n_group_fixed M G kn f (Ph u) /\
                       level_n_qemb M kn f (Ph u) =
                       qexp_field_series_map M k io u) /\
              (!c. c IN ring_carrier k
                   ==> Ph (laurent_const k c) = f (level_n_const (io c))) /\
              Ph (modular_jq k) = f level_n_jgen`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `k:A ring`; `io:A->complex`; `kn:B ring`;
    `f:(complex->complex)->B`] LEVEL_N_QEXP_FIELD_FIXED_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
   [RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `Ph:(((1->num)->A)#((1->num)->A)->bool)->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `k:A ring`; `io:A->complex`]
    QEXP_FIELD_SERIES_MAP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(qexp_function_field_c (k:A ring) G)
        ==> (Ph:(((1->num)->A)#((1->num)->A)->bool)->B) u IN
            ring_carrier kn`
  ASSUME_TAC THENL [ASM_SMT_TAC[level_n_group_fixed]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(qexp_function_field_c k G) /\
    !c. c IN ring_carrier k
        ==> laurent_const k c IN ring_carrier(qexp_function_field_c k G)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; MODULAR_JQ_IN_INT_FORM_RATIOS_C;
                 LAURENT_CONST] THEN
    DISJ1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`qexp_function_field_c (k:A ring) G`; `kn:B ring`;
      `laurent_field complex_ring`;
      `qexp_field_series_map M (k:A ring) io`;
      `level_n_qemb M (kn:B ring) f`;
      `Ph:(((1->num)->A)#((1->num)->A)->bool)->B`]
     RING_HOMOMORPHISM_LIFT_MONOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `G:mat2->bool`; `k:A ring`; `io:A->complex`; `kn:B ring`;
      `f:(complex->complex)->B`; `c:A`] LEVEL_N_FIXED_SERIES_CONST) THEN
    ASM_REWRITE_TAC[level_n_group_fixed] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kn:B ring`; `laurent_field complex_ring`;
      `level_n_qemb M (kn:B ring) f`;
      `(Ph:(((1->num)->A)#((1->num)->A)->bool)->B) (laurent_const k c)`;
      `(f:(complex->complex)->B) (level_n_const (io (c:A)))`]
     RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(f:(complex->complex)->B) level_n_jgen IN ring_carrier kn`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER; LEVEL_N_JGEN_IN_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kn:B ring`; `laurent_field complex_ring`;
      `level_n_qemb M (kn:B ring) f`;
      `(Ph:(((1->num)->A)#((1->num)->A)->bool)->B) (modular_jq k)`;
      `(f:(complex->complex)->B) level_n_jgen`]
     RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[LEVEL_N_JGEN_IN_RING; LEVEL_N_QEXP_JGEN;
                 qexp_field_series_map; MODULAR_JQ_COEFFMAP;
                 FIELD_COMPLEX_RING]]);;

let EXISTS_RINGHOM_LBC_QEXP_FIELD_LEVEL_N = prove
 (`!M G (k:A ring) (h:real->A) (io:A->complex) (kn:B ring)
  (f:(complex->complex)->B).
     ~(M = 0) /\ G subgroup_of modular_group /\
         principal_congruence_subgroup M SUBSET G /\
     sl2_t IN G /\
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) io /\
     field_of_fractions (level_n_ring M,kn) f
     ==> ?Ph. ring_homomorphism
               (laurent_base_change (rational_field,k) h
                  (qexp_function_field_c rational_field G),kn) Ph /\
              (!c. c IN ring_carrier k
                   ==> Ph (laurent_const k c) = f (level_n_const (io c))) /\
              (modular_jq k IN
               ring_carrier(laurent_base_change (rational_field,k) h
                              (qexp_function_field_c rational_field G))
               ==> Ph (modular_jq k) = f level_n_jgen) /\
              (!gm ph.
                 gm IN G /\
                 (!fn. fn IN ring_carrier(level_n_ring M)
                      ==> level_n_translate (mat2_adj gm) fn IN
                          ring_carrier(level_n_ring M)) /\
                 ph IN group_carrier
                        (galois_group (complex_ring,kn) (f o level_n_const)) /\
                 (!fn. fn IN ring_carrier(level_n_ring M)
                      ==> ph (f fn) = f (level_n_translate (mat2_adj gm) fn))
                 ==> !u. u IN ring_carrier
                               (laurent_base_change (rational_field,k) h
                                  (qexp_function_field_c rational_field G))
                         ==> ph (Ph u) = Ph u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ ring_homomorphism (rational_field,k) (h:real->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field; algebraic_extension;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `k:A ring`; `io:A->complex`; `kn:B ring`;
    `f:(complex->complex)->B`] LEVEL_N_QEXP_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `Ph:(((1->num)->A)#((1->num)->A)->bool)->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `level_n_group_fixed M G (kn:B ring) f
     ((Ph:(((1->num)->A)#((1->num)->A)->bool)->B) u)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[level_n_group_fixed] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN EXISTS_TAC `gm:mat2` THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_cpx_forms_saved_interface;;
type_invention_error := mg_cpx_forms_saved_tie;;
