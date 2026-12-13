(* ========================================================================= *)
(* Square roots of modular forms, and a form of weight one on Gamma_1(M)     *)
(* whose square is a function times theta(j).                                *)
(*                                                                           *)
(* Let G be a subgroup of finite index in SL_2(Z) that contains T, and write *)
(* E(f) for the q-expansion of f as a Laurent series over C.                 *)
(*                                                                           *)
(*   EXISTS_MODULAR_FORM_QEXP_EQ_MUL_POW_OF_QEXP_EQ_SQ                       *)
(*       if xs lies in the field of q-expansions of G over C, wf is a form   *)
(*       of weight one on G, and (xs E(wf)^k)^2 is the q-expansion of a form *)
(*       f2 of weight 2 k on G, then xs E(wf)^k is the q-expansion of a form *)
(*       of weight k on G (and the same for Gamma_1(M)).                     *)
(*   EXISTS_GAMMA1_WEIGHT_ONE_NE_ZERO_AND_MUL_THETAL_EQ_QEXP_SQ              *)
(*       for M >= 5 there are a form wf of weight one on Gamma_1(M), not     *)
(*       zero, and vf in the field of q-expansions of Gamma_1(M) over C      *)
(*       with vf theta(j) = E(wf)^2 (theta = q d/dq).                        *)
(*                                                                           *)
(* The square root: xs = E(g1) / E(h1) for forms g1, h1 of one weight a.     *)
(* Then f2 h1^2 = (g1 wf^k)^2 as functions, since the q-expansions agree.    *)
(* So g1 wf^k vanishes at every point of the upper half plane to at least    *)
(* the order of h1 (the square of the quotient is bounded near the point by  *)
(* a bound for f2), and at every cusp the slash of g1 wf^k is bounded by a   *)
(* constant times the slash of h1 (the square root of a bound for f2 there). *)
(* The quotient g1 wf^k / h1 is therefore a modular form of weight k.        *)
(*                                                                           *)
(* The form of weight one: wf has an integral q-expansion, and               *)
(* theta(j) Delta = -E4^2 E6, so vf = -(E(wf)^2 E(Delta)) / (E(E4)^2 E(E6))  *)
(* is a quotient of two forms of weight 14 on Gamma_1(M) with integral       *)
(* q-expansions.                                                             *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* ========================================================================= *)

let mg_ig_w1sq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_alslash.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curveconstlspace.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_thetapow.ml";;

let mg_ig_w1sq_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("ig1c_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* x^2 = t y^2 with t <= b gives x <= (|b| + 1) y for x, y >= 0. *)
let REAL_LE_OF_POW2_EQ_MUL_LE = prove
 (`!(x:real) (y:real) (t:real) (b:real).
     &0 <= x /\ &0 <= y /\ t <= b /\ x pow 2 = t * y pow 2
     ==> x <= (abs b + &1) * y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `2` THEN REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs b + &1` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REAL_ARITH_TAC);;

(* In a field: if th * d = -den and den is not 0 then                        *)
(* -(w * d / den) * th = w.                                                  *)
let FIELD_NEG_DIV_MUL_EQ = prove
 (`!(f:A ring) w d den th.
     field f /\ w IN ring_carrier f /\ d IN ring_carrier f /\
     den IN ring_carrier f /\ th IN ring_carrier f /\
     ~(den = ring_0 f) /\ ring_mul f th d = ring_neg f den
     ==> ring_mul f (ring_neg f (ring_div f (ring_mul f w d) den)) th = w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv f (den:A) IN ring_carrier f /\
    ring_mul f den (ring_inv f den) = ring_1 f`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  SPEC_TAC(`ring_inv f (den:A)`,`e:A`) THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(RING_RULE
   `ring_mul (f:A ring) th d = ring_neg f den /\
    ring_mul f den e = ring_1 f
    ==> ring_mul f (ring_neg f (ring_mul f (ring_mul f w d) e)) th = w`))
  THEN
  ASM_REWRITE_TAC[]);;

(* The field of q-expansions of G over C as a base change from Q.            *)
let LBC_QEXP_FIELD_COMPLEX = prove
 (`!G. laurent_base_change (rational_field,complex_ring) Cx
         (qexp_function_field_c rational_field G) =
       qexp_function_field_c complex_ring G /\
       ring_carrier (qexp_function_field_c complex_ring G) SUBSET
       ring_carrier (laurent_field complex_ring)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               FIELD_COMPLEX_RING] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The square root of a form: if xs lies in the field of q-expansions of G   *)
(* over C, wf has weight one, and (xs E(wf)^k)^2 is the q-expansion of a     *)
(* form of weight 2 k on G, then xs E(wf)^k is the q-expansion of a form of  *)
(* weight k on G.                                                            *)
(* ------------------------------------------------------------------------- *)

let EXISTS_MODULAR_FORM_QEXP_EQ_MUL_POW_OF_QEXP_EQ_SQ = prove
 (`!G k wf (xs:ig1c_lc) f2.
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     modular_form 1 G wf /\
     xs IN ring_carrier
            (laurent_base_change (rational_field,complex_ring) Cx
               (qexp_function_field_c rational_field G)) /\
     modular_form (2 * k) G f2 /\
     laurent_embed complex_ring (\i:1->num. qcoefficient (&1) f2 (i one)) =
     ring_pow (laurent_field complex_ring)
       (ring_mul (laurent_field complex_ring) xs
          (ring_pow (laurent_field complex_ring)
             (laurent_embed complex_ring
                (\i:1->num. qcoefficient (&1) wf (i one))) k)) 2
     ==> ?f. modular_form k G f /\
             laurent_embed complex_ring
                 (\i:1->num. qcoefficient (&1) f (i one)) =
             ring_mul (laurent_field complex_ring) xs
               (ring_pow (laurent_field complex_ring)
                  (laurent_embed complex_ring
                     (\i:1->num. qcoefficient (&1) wf (i one))) k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:mat2->bool`; `xs:ig1c_lc`]
    EXISTS_MODULAR_FORM_MUL_QEXPANSION_EQ_OF_MEM_LBC_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `g1:complex->complex`
   (X_CHOOSE_THEN `h1:complex->complex` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xs IN ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `xs IN ring_carrier
           (laurent_base_change (rational_field,complex_ring) Cx
              (qexp_function_field_c rational_field G))` THEN
    REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX] THEN
    MP_TAC(CONJUNCT2(SPEC `G:mat2->bool` LBC_QEXP_FIELD_COMPLEX)) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `G SUBSET group_carrier modular_group` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`] SUBGROUP_OF_IMP_SUBSET)
    THEN
    ASM_REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (wf:complex->complex) /\ qexp1 (f2:complex->complex) /\
    qexp1 (g1:complex->complex) /\ qexp1 (h1:complex->complex)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`1`; `G:mat2->bool`];
      MAP_EVERY EXISTS_TAC [`2 * k`; `G:mat2->bool`];
      MAP_EVERY EXISTS_TAC [`a:num`; `G:mat2->bool`];
      MAP_EVERY EXISTS_TAC [`a:num`; `G:mat2->bool`]] THEN
    ASM_REWRITE_TAC[MAT2_TPOW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\u. (wf:complex->complex) u pow k) /\
    qexp1 (\u. (h1:complex->complex) u * h1 u)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_POW THEN ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPECL [`h1:complex->complex`; `h1:complex->complex`]
        QEXP1_MUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\u. (g1:complex->complex) u * wf u pow k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`g1:complex->complex`; `\u. (wf:complex->complex) u pow k`]
     QEXP1_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\u. (f2:complex->complex) u * (h1 u * h1 u)) /\
    qexp1 (\u. ((g1:complex->complex) u * wf u pow k) *
               (g1 u * wf u pow k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`f2:complex->complex`; `\u. (h1:complex->complex) u * h1 u`]
       QEXP1_MUL);
      MP_TAC(ISPECL
       [`\u. (g1:complex->complex) u * wf u pow k`;
        `\u. (g1:complex->complex) u * wf u pow k`]
       QEXP1_MUL)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed complex_ring
      (\i:1->num. qcoefficient (&1)
         (\u. (g1:complex->complex) u * wf u pow k) (i one)) =
    ring_mul (laurent_field complex_ring)
      (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) g1 (i one)))
      (ring_pow (laurent_field complex_ring)
         (laurent_embed complex_ring
            (\i:1->num. qcoefficient (&1) wf (i one))) k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`g1:complex->complex`; `\u. (wf:complex->complex) u pow k`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC LAURENT_EMBED_QCOEFF_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (f2:complex->complex) z * (h1 z * h1 z) =
            ((g1:complex->complex) z * wf z pow k) * (g1 z * wf z pow k)`
  (LABEL_TAC "sq") THENL
   [MP_TAC(ISPECL
     [`\u. (f2:complex->complex) u * (h1 u * h1 u)`;
      `\u. ((g1:complex->complex) u * wf u pow k) * (g1 u * wf u pow k)`]
     LAURENT_EMBED_QCOEFF_EQ_IMP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`f2:complex->complex`; `\u. (h1:complex->complex) u * h1 u`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL [`h1:complex->complex`; `h1:complex->complex`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL
     [`\u. (g1:complex->complex) u * wf u pow k`;
      `\u. (g1:complex->complex) u * wf u pow k`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_2; RING_MUL; RING_POW; LAURENT_EMBED_QCOEFF_IN] THEN
    UNDISCH_THEN
     `ring_mul (laurent_field complex_ring) xs
       (laurent_embed complex_ring
         (\i:1->num. qcoefficient (&1) (h1:complex->complex) (i one))) =
      laurent_embed complex_ring
       (\i:1->num. qcoefficient (&1) (g1:complex->complex) (i one))`
     (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `!(l:A ring) x w h.
        ring_mul l (ring_mul l (ring_mul l x w) (ring_mul l x w))
                   (ring_mul l h h) =
        ring_mul l (ring_mul l (ring_mul l x h) w)
                   (ring_mul l (ring_mul l x h) w)`) THEN
    ASM_SIMP_TAC[RING_POW; LAURENT_EMBED_QCOEFF_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!am z. am IN G /\ z IN upper_halfplane
     ==> modular_slash (&a) am g1 z = g1 z) /\
    (!am z. am IN G /\ z IN upper_halfplane
     ==> modular_slash (&a) am h1 z = h1 z) /\
    (!am z. am IN G /\ z IN upper_halfplane
     ==> modular_slash (&1) am wf z = wf z) /\
    g1 holomorphic_on upper_halfplane /\ h1 holomorphic_on upper_halfplane /\
    wf holomorphic_on upper_halfplane /\ f2 holomorphic_on upper_halfplane /\
    (!am. am IN group_carrier modular_group
     ==> bounded_at_infinity (modular_slash (&(2 * k)) am f2))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`modular_form a G (g1:complex->complex)`;
      `modular_form a G (h1:complex->complex)`;
      `modular_form 1 G (wf:complex->complex)`;
      `modular_form (2 * k) G (f2:complex->complex)`] THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `a + k:num`; `a:num`; `k:num`;
    `\u. (g1:complex->complex) u * wf u pow k`; `h1:complex->complex`]
   EXISTS_MODULAR_FORM_MUL_EQ_OF_ANALYTIC_ORDER_LE_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`am:mat2`; `z:complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`a:num`; `1`; `k:num`; `am:mat2`; `g1:complex->complex`;
        `wf:complex->complex`; `z:complex`]
       SLASH_MUL_INVARIANT_POW) THEN
      ASM_SIMP_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`upper_halfplane`; `f2:complex->complex`; `z:complex`]
        HOLOMORPHIC_NORM_LOCALLY_BOUNDED) THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `bd:real`
        STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       [`\u. (g1:complex->complex) u * wf u pow k`; `h1:complex->complex`;
        `z:complex`; `2`; `bd:real`; `d:real`]
       ANALYTIC_ORDER_LE_OF_NORM_POW_LE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
        ASM_REWRITE_TAC[SING_SUBSET] THEN
        SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
        ASM_REWRITE_TAC[SING_SUBSET] THEN
        ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE];
        ALL_TAC] THEN
      X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:complex) IN upper_halfplane` ASSUME_TAC THENL
       [UNDISCH_TAC `ball(z:complex,d) SUBSET upper_halfplane` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM COMPLEX_NORM_POW; COMPLEX_POW_2] THEN
      USE_THEN "sq" (MP_TAC o SPEC `u:complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
      ALL_TAC] THEN
    X_GEN_TAC `am:mat2` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!am. am IN group_carrier modular_group
         ==> bounded_at_infinity (modular_slash (&(2 * k)) am f2)` THEN
    DISCH_THEN(MP_TAC o SPEC `am:mat2`) THEN
    ASM_REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:real` (X_CHOOSE_THEN `c0:real`
      (LABEL_TAC "bd"))) THEN
    MAP_EVERY EXISTS_TAC [`abs b0 + &1`; `c0:real`] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_OF_POW2_EQ_MUL_LE THEN
    EXISTS_TAC `norm(modular_slash (&(2 * k)) am f2 z)` THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_POW; GSYM COMPLEX_NORM_MUL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
    USE_THEN "sq" (MP_TAC o SPEC `fractional_linear am z`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_ADD; MULT_2; COMPLEX_INV_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fq"))) THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `qexp1 (f:complex->complex) /\ qexp1 (\z. (f:complex->complex) z * h1 z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MAT2_TPOW_1];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`f:complex->complex`; `h1:complex->complex`]
        QEXP1_MUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain(laurent_field complex_ring) /\
    ~(laurent_embed complex_ring
        (\i:1->num. qcoefficient (&1) (h1:complex->complex) (i one)) =
      ring_0 (laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD;
             FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC LAURENT_EMBED_QCOEFF_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field complex_ring`;
    `laurent_embed complex_ring
      (\i:1->num. qcoefficient (&1) (h1:complex->complex) (i one))`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; LAURENT_EMBED_QCOEFF_IN] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `h1:complex->complex`]
    QEXP1_LAURENT_SERIES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z * h1 z`;
    `\u. (g1:complex->complex) u * wf u pow k`]
   LAURENT_EMBED_QCOEFF_UHP_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    can (find_term ((=) `(g1:complex->complex) u * wf u pow k`))
        (lhand(concl th)))) THEN
  UNDISCH_THEN
   `ring_mul (laurent_field complex_ring) xs
     (laurent_embed complex_ring
       (\i:1->num. qcoefficient (&1) (h1:complex->complex) (i one))) =
    laurent_embed complex_ring
     (\i:1->num. qcoefficient (&1) (g1:complex->complex) (i one))`
   (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(RING_RULE
   `!(l:A ring) x h w.
      ring_mul l (ring_mul l x h) w = ring_mul l (ring_mul l x w) h`) THEN
  ASM_SIMP_TAC[RING_POW; LAURENT_EMBED_QCOEFF_IN]);;

let EXISTS_MODULAR_FORM_GAMMA1_QEXP_EQ_MUL_POW_OF_QEXP_EQ_SQ = prove
 (`!M k wf (xs:ig1c_lc) f2.
     ~(M = 0) /\ modular_form 1 (congruence_subgroup_1 M) wf /\
     xs IN ring_carrier
            (laurent_base_change (rational_field,complex_ring) Cx
               (qexp_function_field_c rational_field
                (congruence_subgroup_1 M))) /\
     modular_form (2 * k) (congruence_subgroup_1 M) f2 /\
     laurent_embed complex_ring (\i:1->num. qcoefficient (&1) f2 (i one)) =
     ring_pow (laurent_field complex_ring)
       (ring_mul (laurent_field complex_ring) xs
          (ring_pow (laurent_field complex_ring)
             (laurent_embed complex_ring
                (\i:1->num. qcoefficient (&1) wf (i one))) k)) 2
     ==> ?f. modular_form k (congruence_subgroup_1 M) f /\
             laurent_embed complex_ring
                 (\i:1->num. qcoefficient (&1) f (i one)) =
             ring_mul (laurent_field complex_ring) xs
               (ring_pow (laurent_field complex_ring)
                  (laurent_embed complex_ring
                     (\i:1->num. qcoefficient (&1) wf (i one))) k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EXISTS_MODULAR_FORM_QEXP_EQ_MUL_POW_OF_QEXP_EQ_SQ THEN
  EXISTS_TAC `f2:complex->complex` THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
    EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1];
    REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* A form of weight one whose square is a function times theta(j).           *)
(* ------------------------------------------------------------------------- *)

(* The q-expansions of E4 and E6 are integral. *)
let IS_INTEGRAL_QEXP_EISNORM_4_6 = prove
 (`is_integral_qexp (eisenstein_e 4)
     (\m:1->num. if m one = 0 then &1 else &240 * &(divisor_sum 3 (m one))) /\
   is_integral_qexp (eisenstein_e 6)
     (\m:1->num. if m one =
      0 then &1 else --(&504 * &(divisor_sum 5 (m one))))`,
  REWRITE_TAC[IS_INTEGRAL_QEXP; QCOEFF_E4_SIGMA; QCOEFF_E6_SIGMA] THEN
  CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[int_of_num_th; int_mul_th; int_neg_th]);;

(* The series of E4^2 E6 is E(E4)^2 E(E6), and it is not 0. *)
let LAURENT_EMBED_QCOEFF_EISNORM_4_SQ_6 = prove
 (`qexp1 (\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u) /\
   laurent_embed complex_ring
     (\i:1->num. qcoefficient (&1)
        (\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u) (i one)) =
   ring_mul (laurent_field complex_ring)
     (ring_pow (laurent_field complex_ring)
        (laurent_embed complex_ring
           (\i:1->num. qcoefficient (&1) (eisenstein_e 4) (i one))) 2)
     (laurent_embed complex_ring
        (\i:1->num. qcoefficient (&1) (eisenstein_e 6) (i one))) /\
   ~(ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring)
          (laurent_embed complex_ring
             (\i:1->num. qcoefficient (&1) (eisenstein_e 4) (i one))) 2)
       (laurent_embed complex_ring
          (\i:1->num. qcoefficient (&1) (eisenstein_e 6) (i one))) =
     ring_0 (laurent_field complex_ring))`,
  SUBGOAL_THEN `qexp1 (eisenstein_e 4) /\ qexp1 (eisenstein_e 6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`4`; `group_carrier modular_group`];
      MAP_EVERY EXISTS_TAC [`6`; `group_carrier modular_group`]] THEN
    REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (\u. eisenstein_e 4 u pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_POW THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. eisenstein_e 4 u pow 2`; `eisenstein_e 6`] QEXP1_MUL)
  THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\u. eisenstein_e 4 u pow 2`; `eisenstein_e 6`]
    QEXP1_LAURENT_SERIES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`eisenstein_e 4`; `2`] LAURENT_EMBED_QCOEFF_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `integral_domain(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2; INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL;
               LAURENT_EMBED_QCOEFF_IN] THEN
  REWRITE_TAC[LAURENT_EMBED_QCOEFF_EQ_0; QCOEFF_E4_SIGMA;
              QCOEFF_E6_SIGMA; DE_MORGAN_THM; NOT_FORALL_THM] THEN
  REPEAT CONJ_TAC THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

let EXISTS_GAMMA1_WEIGHT_ONE_NE_ZERO_AND_MUL_THETAL_EQ_QEXP_SQ = prove
 (`!M. ~(M = 0) /\ 5 <= M
       ==> ?wf (vf:ig1c_lc).
             modular_form 1 (congruence_subgroup_1 M) wf /\
             ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
             vf IN ring_carrier
                    (laurent_base_change (rational_field,complex_ring) Cx
                       (qexp_function_field_c rational_field
                        (congruence_subgroup_1 M))) /\
             ring_mul (laurent_field complex_ring) vf
               (laurent_theta complex_ring (modular_jq complex_ring)) =
             ring_pow (laurent_field complex_ring)
               (laurent_embed complex_ring
                  (\i:1->num. qcoefficient (&1) wf (i one))) 2`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`]
    NONEMPTY_INTEGRAL_WEIGHT_ONE_FORM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`wf:complex->complex`; `pw:(1->num)->int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `M:num`; `wf:complex->complex`; `pw:(1->num)->int`]
   INTEGRAL_WEIGHT_ONE_FORM_NONZERO) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [integral_weight_one_form]) THEN
  MP_TAC(ISPEC `complex_ring` FFK_JQ_E4CUBE_DELTA) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `pa:(1->num)->int`
   (X_CHOOSE_THEN `pb:(1->num)->int`
     (ASSUME_TAC o CONJUNCT1 o CONJUNCT2))) THEN
  MP_TAC(MESON[IS_INTEGRAL_QEXP_EISNORM_4_6]
   `?p4 p6. is_integral_qexp (eisenstein_e 4) p4 /\
            is_integral_qexp (eisenstein_e 6) p6`) THEN
  DISCH_THEN(X_CHOOSE_THEN `p4:(1->num)->int`
   (X_CHOOSE_THEN `p6:(1->num)->int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `qexp1 (wf:complex->complex) /\ qexp1 modular_discriminant /\
    qexp1 (eisenstein_e 4) /\ qexp1 (eisenstein_e 6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_GAMMA1 THEN
      MAP_EVERY EXISTS_TAC [`1`; `M:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`12`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MODULAR_FORM_DELTA];
      MAP_EVERY EXISTS_TAC [`4`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
      MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
      MAP_EVERY EXISTS_TAC [`6`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
      MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`wf:complex->complex`; `wf:complex->complex`;
    `pw:(1->num)->int`; `pw:(1->num)->int`]
   IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. (wf:complex->complex) z * wf z`; `modular_discriminant`;
    `ring_mul (powser_ring integer_ring (:1)) (pw:(1->num)->int) pw`;
    `pb:(1->num)->int`]
   IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`eisenstein_e 4`; `eisenstein_e 4`; `p4:(1->num)->int`; `p4:(1->num)->int`]
   IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. eisenstein_e 4 z * eisenstein_e 4 z`; `eisenstein_e 6`;
    `ring_mul (powser_ring integer_ring (:1)) (p4:(1->num)->int) p4`;
    `p6:(1->num)->int`]
   IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM COMPLEX_POW_2]) THEN
  ABBREV_TAC
   `pn = ring_mul (powser_ring integer_ring (:1))
          (ring_mul (powser_ring integer_ring (:1)) (pw:(1->num)->int) pw)
          pb` THEN
  ABBREV_TAC
   `pd = ring_mul (powser_ring integer_ring (:1))
          (ring_mul (powser_ring integer_ring (:1)) (p4:(1->num)->int) p4)
          p6` THEN
  SUBGOAL_THEN
   `ring_neg (laurent_field complex_ring)
      (ring_div (laurent_field complex_ring)
         (int_series_c complex_ring pn) (int_series_c complex_ring pd)) IN
    ring_carrier
     (laurent_base_change (rational_field,complex_ring) Cx
        (qexp_function_field_c rational_field (congruence_subgroup_1 M))) /\
    int_series_c complex_ring pn =
    ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring)
         (laurent_embed complex_ring
            (\i:1->num. qcoefficient (&1) (wf:complex->complex) (i one))) 2)
      (laurent_embed complex_ring
       (\i:1->num. qcoefficient (&1) modular_discriminant (i one))) /\
    int_series_c complex_ring pd =
    ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring)
         (laurent_embed complex_ring
            (\i:1->num. qcoefficient (&1) (eisenstein_e 4) (i one))) 2)
      (laurent_embed complex_ring
         (\i:1->num. qcoefficient (&1) (eisenstein_e 6) (i one)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(b /\ c) /\ (c ==> a) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\z. (wf:complex->complex) z pow 2 * modular_discriminant z`;
          `pn:(1->num)->int`] INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL
               [`\z. (wf:complex->complex) z pow 2`; `modular_discriminant`]
          QEXP1_LAURENT_SERIES_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC LAURENT_EMBED_QCOEFF_POW THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`\z. eisenstein_e 4 z pow 2 * eisenstein_e 6 z`; `pd:(1->num)->int`]
         INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[LAURENT_EMBED_QCOEFF_EISNORM_4_SQ_6]];
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX] THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_SUBSET_QEXP_FIELD THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `congruence_subgroup_1 M`;
      `ring_div (laurent_field complex_ring)
         (int_series_c complex_ring pn) (int_series_c complex_ring pd)`;
      `ring_div (laurent_field complex_ring)
         (int_series_c complex_ring pn) (int_series_c complex_ring pd)`]
     INT_FORM_RATIOS_C_CLOSED) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC
     [`14`; `\z. (wf:complex->complex) z pow 2 * modular_discriminant z`;
      `\z. eisenstein_e 4 z pow 2 * eisenstein_e 6 z`] THEN
    ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_EISNORM_4_SQ_6] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`2`; `12`; `congruence_subgroup_1 M`; `\z. (wf:complex->complex) z pow
        2`;
        `modular_discriminant`] MODULAR_FORM_PRODUCT) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
               [`1`; `congruence_subgroup_1 M`; `wf:complex->complex`; `2`]
          MODULAR_FORM_POW) THEN
        ASM_REWRITE_TAC[MULT_CLAUSES];
        REWRITE_TAC[MODULAR_FORM_ALT] THEN
        MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
        EXISTS_TAC `group_carrier modular_group` THEN
        REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GSYM MODULAR_FORM_ALT;
                    MODULAR_FORM_DELTA]];
      REWRITE_TAC[MODULAR_FORM_ALT] THEN
      MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
      EXISTS_TAC `group_carrier modular_group` THEN
      REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GSYM MODULAR_FORM_ALT;
                  EISNORM_4_SQ_6_MODULAR_FORM]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`wf:complex->complex`;
    `ring_neg (laurent_field complex_ring)
      (ring_div (laurent_field complex_ring)
         (int_series_c complex_ring pn) (int_series_c complex_ring pd))`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_NEG_DIV_MUL_EQ THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; RING_POW; RING_MUL;
           LAURENT_EMBED_QCOEFF_IN; LAURENT_THETA; MODULAR_JQ;
           LAURENT_EMBED_QCOEFF_EISNORM_4_SQ_6; OMEGA_ROW_T2]);;

remove_type_abbrev "ig1c_lc";;
the_interface := mg_ig_w1sq_saved_interface;;
type_invention_error := mg_ig_w1sq_saved_tie;;
