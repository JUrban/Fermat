(* ========================================================================= *)
(* Riemann-Roch on the modular curve X_1(M) over C and modular forms: the    *)
(* dimension formula from half the divisor of a form of weight one.          *)
(*                                                                           *)
(* Let M >= 5, let F be the field of q-expansions of Gamma_1(M) over C (the  *)
(* function field of X_1(M)) and E(f) the q-expansion of f as a Laurent      *)
(* series. F is a curve over C on which j is transcendental; its degree over *)
(* C(j) is the index of +-Gamma_1(M), the zeros of j and of j - 1728 have    *)
(* the orders 3 and 2, and 12 g + 6 c = index + 12, with g the genus and c   *)
(* the number of cusps (X1_COMPLEX_FUNCTION_FIELD_FACTS). The weight floor   *)
(* divisor of weight m has degree m index / 6                                *)
(* (X1_COMPLEX_WEIGHT_FLOOR_DIVISOR), and by the theorem of Riemann-Roch a   *)
(* divisor dv with 12 deg dv = k index, k >= 2, has                          *)
(* 12 l(dv) >= (k - 1) index + 6 c (X1_COMPLEX_DIM_BOUND).                   *)
(*                                                                           *)
(* FORMS_OF_LSPACE_BASIS: if every xs in L(dv) gives a form of weight wt     *)
(* with q-expansion xs * sv, for a fixed series sv that is not 0, then a     *)
(* basis of L(dv) gives l(dv) linearly independent forms of weight wt: a     *)
(* relation among the forms is a relation among their q-expansions           *)
(* (LAURENT_EMBED_QCOEFF_VSUM), hence, after division by sv, among the       *)
(* basis elements.                                                           *)
(*                                                                           *)
(* GAMMA1_DIM_FORMULA_OF_HALF_DIVISOR: let wf be a form of weight one on     *)
(* Gamma_1(M), not zero, vf in F with vf theta(j) = E(wf)^2, and dw a        *)
(* divisor with 2 dw = div(vf) + (the weight floor divisor of weight 1).     *)
(* Then for every wt >= 2 there are d linearly independent forms of weight   *)
(* wt on Gamma_1(M) with (wt - 1) index + 6 c <= 12 d. For xs in L(wt dw)    *)
(* the function xs^2 vf^wt lies in L of the weight floor divisor of weight   *)
(* wt (the floors are linear in the weight where the orders are 3 and 2:     *)
(* HALF_DIVISOR_ORD_ARITH), so xs^2 vf^wt theta(j)^wt = (xs E(wf)^wt)^2 is   *)
(* the q-expansion of a form of weight 2 wt, and its square root             *)
(* xs E(wf)^wt is the q-expansion of a form of weight wt                     *)
(* (X1_COMPLEX_HALF_DIVISOR_FORMS); and 12 deg(wt dw) = wt index             *)
(* (X1_COMPLEX_HALF_DIVISOR_DEGREE).                                         *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* ========================================================================= *)

let mg_ig_dimrr_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_floor.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_w1sq.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_floor.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_genus.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_dimint.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweightfloor.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_index.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_ord32.ml";;

let mg_ig_dimrr_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("ig1c_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The q-expansion of a finite linear combination of functions. *)
let LAURENT_EMBED_QCOEFF_VSUM = prove
 (`!(ff:A->complex->complex) a b.
     FINITE b /\ (!x. x IN b ==> qexp1 (ff x))
     ==> laurent_embed complex_ring
           (\i:1->num. qcoefficient (&1) (\z. vsum b (\x. a x * ff x z))
            (i one)) =
         ring_sum (laurent_field complex_ring) b
           (\x. ring_mul (laurent_field complex_ring)
                  (laurent_const complex_ring (a x))
                  (laurent_embed complex_ring
                     (\i:1->num. qcoefficient (&1) (ff x) (i one))))`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!c. laurent_const complex_ring c IN
        ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; RING_SUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0;
                CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
     (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING))) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `b:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `qexp1 (\z:complex. (a:A->complex) x) /\
    qexp1 (\z. (a:A->complex) x * (ff:A->complex->complex) x z) /\
    qexp1 (\z. vsum b
                (\y. (a:A->complex) y * (ff:A->complex->complex) y z))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`0`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MODULAR_FORM_CONST];
      MP_TAC(ISPECL [`(a:A->complex) x`; `(ff:A->complex->complex) x`]
        QEXP1_CMUL) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC QEXP1_VSUM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; RING_SUM_CLAUSES; RING_MUL;
               LAURENT_EMBED_QCOEFF_IN] THEN
  MP_TAC(ISPECL
   [`\z. (a:A->complex) x * (ff:A->complex->complex) x z`;
    `\z. vsum b (\y. (a:A->complex) y * (ff:A->complex->complex) y z)`]
   (CONJUNCT1 LAURENT_EMBED_QCOEFF_ADD_CONST)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. (a:A->complex) x`; `(ff:A->complex->complex) x`]
   QEXP1_LAURENT_SERIES_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Forms from a Riemann-Roch space: if every xs in L(dv) of the field of     *)
(* q-expansions of G over C gives a form of weight wt on G with q-expansion  *)
(* xs * sv, for a fixed series sv that is not 0, then there are dim L(dv)    *)
(* linearly independent forms of weight wt on G.                             *)
(* ------------------------------------------------------------------------- *)

let FORMS_OF_LSPACE_BASIS = prove
 (`!G wt (dv:(ig1c_lc->bool)frag) (sv:ig1c_lc).
     sl2_t IN G /\
     field_extension (complex_ring,qexp_function_field_c complex_ring G)
                     (laurent_const complex_ring) /\
     finitely_generated_module complex_ring
       (submodule_generated complex_ring
          (algebra_module (complex_ring,qexp_function_field_c complex_ring G)
                          (laurent_const complex_ring))
          (curve_lspace (complex_ring,qexp_function_field_c complex_ring G)
                        (laurent_const complex_ring) dv)) /\
     sv IN ring_carrier(laurent_field complex_ring) /\
     ~(sv = ring_0 (laurent_field complex_ring)) /\
     (!xs. xs IN curve_lspace
                  (complex_ring,qexp_function_field_c complex_ring G)
                  (laurent_const complex_ring) dv
           ==> ?f. modular_form wt G f /\
                   laurent_embed complex_ring
                     (\i:1->num. qcoefficient (&1) f (i one)) =
                   ring_mul (laurent_field complex_ring) xs sv)
     ==> ?d f. (!i. i < d ==> modular_form wt G (f i)) /\
               (!a. (!z. z IN upper_halfplane
                         ==> vsum {i | i < d} (\i. a i * f i z) = Cx(&0))
                    ==> (!i. i < d ==> a i = Cx(&0))) /\
               module_dimension complex_ring
                (submodule_generated complex_ring
                   (algebra_module
                      (complex_ring,qexp_function_field_c complex_ring G)
                      (laurent_const complex_ring))
                   (curve_lspace
                      (complex_ring,qexp_function_field_c complex_ring G)
                      (laurent_const complex_ring) dv)) = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `integral_domain(laurent_field complex_ring) /\
    (!c. laurent_const complex_ring c IN
         ring_carrier(qexp_function_field_c complex_ring G)) /\
    (!c. laurent_const complex_ring c IN
         ring_carrier(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD;
             FIELD_COMPLEX_RING] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism
         (complex_ring,qexp_function_field_c complex_ring G)
         (laurent_const complex_ring)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      SIMP_TAC[];
      MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
      SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. x IN ring_carrier(qexp_function_field_c complex_ring G)
          ==> ring_mul (laurent_field complex_ring)
                (laurent_const complex_ring c) x IN
              ring_carrier(qexp_function_field_c complex_ring G)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c complex_ring G`;
      `laurent_const complex_ring c`; `x:ig1c_lc`] RING_MUL) THEN
    ASM_REWRITE_TAC[QEXP_FIELD_OPS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `qexp_function_field_c complex_ring G`;
    `laurent_const complex_ring`;
    `curve_lspace (complex_ring,qexp_function_field_c complex_ring G)
                  (laurent_const complex_ring) (dv:(ig1c_lc->bool)frag)`]
   SUBMODULE_GENERATED_FINITE_BASIS) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; CURVE_LSPACE_SUBMODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:ig1c_lc->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:ig1c_lc.
        x IN b
        ==> x IN ring_carrier(qexp_function_field_c complex_ring G) /\
            x IN ring_carrier(laurent_field complex_ring) /\
            x IN curve_lspace
                  (complex_ring,qexp_function_field_c complex_ring G)
                  (laurent_const complex_ring) dv`
  (LABEL_TAC "bin") THENL
   [X_GEN_TAC `x:ig1c_lc` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(b:ig1c_lc->bool) SUBSET
      ring_carrier(qexp_function_field_c complex_ring G)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:ig1c_lc) IN ring_carrier(qexp_function_field_c complex_ring G)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(b:ig1c_lc->bool) SUBSET
        ring_carrier(qexp_function_field_c complex_ring G)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC QEXP_FIELD_CARRIER_SUBSET THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`laurent_const complex_ring`; `complex_ring`;
      `qexp_function_field_c complex_ring G`; `b:ig1c_lc->bool`]
     RING_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ff:ig1c_lc->complex->complex.
        !x. x IN b
            ==> modular_form wt G (ff x) /\
                laurent_embed complex_ring
                  (\i:1->num. qcoefficient (&1) (ff x) (i one)) =
                ring_mul (laurent_field complex_ring) x sv`
  (X_CHOOSE_THEN `ff:ig1c_lc->complex->complex` (LABEL_TAC "ff")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:ig1c_lc` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "bin" (fun th ->
      SIMP_TAC[MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:ig1c_lc. x IN b ==> qexp1 ((ff:ig1c_lc->complex->complex) x)`
  (LABEL_TAC "q1") THENL
   [X_GEN_TAC `x:ig1c_lc` THEN DISCH_TAC THEN
    MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`wt:num`; `G:mat2->bool`] THEN
    ASM_REWRITE_TAC[MAT2_TPOW_1] THEN
    USE_THEN "ff" (fun th ->
      SIMP_TAC[MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:ig1c_lc.
        x IN b /\ y IN b /\ (ff:ig1c_lc->complex->complex) x = ff y
        ==> x = y`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`laurent_field complex_ring`; `sv:ig1c_lc`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "bin" (fun th ->
      SIMP_TAC[MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`);
               MATCH_MP th (ASSUME `(y:ig1c_lc) IN b`)]) THEN
    USE_THEN "ff" (fun th ->
      REWRITE_TAC
       [GSYM(CONJUNCT2(MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`)));
        GSYM(CONJUNCT2(MATCH_MP th (ASSUME `(y:ig1c_lc) IN b`)))]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `findep (IMAGE (ff:ig1c_lc->complex->complex) b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[findep; FINITE_IMAGE] THEN
    X_GEN_TAC `c:(complex->complex)->complex` THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_THEN(LABEL_TAC "van") THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> vsum b (\x:ig1c_lc.
                 (c:(complex->complex)->complex) (ff x) * ff x z) = Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "van" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`ff:ig1c_lc->complex->complex`;
        `\g:complex->complex.
            (c:(complex->complex)->complex) g * g (z:complex)`;
        `b:ig1c_lc->bool`] VSUM_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ff:ig1c_lc->complex->complex`;
      `\x:ig1c_lc. (c:(complex->complex)->complex) (ff x)`;
      `b:ig1c_lc->bool`]
     LAURENT_EMBED_QCOEFF_VSUM) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_embed complex_ring
        (\i:1->num. qcoefficient (&1)
           (\z. vsum b (\x:ig1c_lc.
                  (c:(complex->complex)->complex) (ff x) * ff x z))
           (i one)) =
      ring_0 (laurent_field complex_ring)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`\z:complex. Cx(&0)`;
        `\z. vsum b (\x:ig1c_lc.
               (c:(complex->complex)->complex) (ff x) * ff x z)`]
       LAURENT_EMBED_QCOEFF_UHP_EQ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
          MAP_EVERY EXISTS_TAC [`0`; `group_carrier modular_group`] THEN
          REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MODULAR_FORM_CONST];
          ASM_SIMP_TAC[]];
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
         (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING))) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum (laurent_field complex_ring) b
        (\x:ig1c_lc.
           ring_mul (laurent_field complex_ring)
             (laurent_const complex_ring
                ((c:(complex->complex)->complex) (ff x)))
             (laurent_embed complex_ring
                (\i:1->num. qcoefficient (&1) (ff x) (i one)))) =
      ring_mul (laurent_field complex_ring)
        (ring_sum (laurent_field complex_ring) b
           (\x. ring_mul (laurent_field complex_ring)
                  (laurent_const complex_ring (c (ff x))) x))
        sv`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`laurent_field complex_ring`;
        `\x:ig1c_lc.
           ring_mul (laurent_field complex_ring)
             (laurent_const complex_ring
                ((c:(complex->complex)->complex) (ff x))) x`;
        `sv:ig1c_lc`; `b:ig1c_lc->bool`] RING_SUM_RMUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:ig1c_lc` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "bin" (fun th ->
          SIMP_TAC[MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`)]);
        ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:ig1c_lc` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "ff" (fun th ->
        REWRITE_TAC[CONJUNCT2(MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`))]) THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "bin" (fun th ->
        SIMP_TAC[MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`)]);
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`laurent_const complex_ring`; `complex_ring`;
      `qexp_function_field_c complex_ring G`; `b:ig1c_lc->bool`]
     RING_INDEPENDENT_FINITE) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o
      SPEC `\x:ig1c_lc. (c:(complex->complex)->complex) (ff x)` o
      CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[QEXP_FIELD_OPS] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `G:mat2->bool`; `b:ig1c_lc->bool`;
      `\x:ig1c_lc.
         ring_mul (laurent_field complex_ring)
           (laurent_const complex_ring
              ((c:(complex->complex)->complex) (ff x))) x`]
     QEXP_FIELD_RING_SUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:ig1c_lc` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "bin" (fun th ->
        SIMP_TAC[MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`)]);
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`IMAGE (ff:ig1c_lc->complex->complex) b`; `CARD(b:ig1c_lc->bool)`]
   HAS_SIZE_INDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[HAS_SIZE] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))) THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(b:ig1c_lc->bool)`; `e:num->complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "e1" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:ig1c_lc`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "ff" (fun th ->
      SIMP_TAC[MATCH_MP th (ASSUME `(x:ig1c_lc) IN b`)]);
    MATCH_MP_TAC FINDEP_INDEXED_FAMILY_INDEPENDENT THEN
    EXISTS_TAC `IMAGE (ff:ig1c_lc->complex->complex) b` THEN
    ASM_REWRITE_TAC[]]);;

(* The number of double cosets of a subgroup of finite index is positive. *)
let SL2Z_DOUBLE_COSETS_CARD_POS = prove
 (`!G (tg:mat2->bool).
     FINITE(group_cosets modular_group G)
     ==> 1 <= CARD {group_setmul modular_group
                      (right_coset modular_group G x) tg | x IN
                          group_carrier modular_group}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  SUBGOAL_THEN
   `FINITE {group_setmul modular_group
              (right_coset modular_group G x) (tg:mat2->bool) | x IN
                  group_carrier modular_group}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\c:mat2->bool. group_setmul modular_group c (tg:mat2->bool))
            (group_cosets modular_group G)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; group_cosets] THEN
    X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    EXISTS_TAC `right_coset modular_group G (x:mat2)` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:mat2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC
   `group_setmul modular_group
      (right_coset modular_group G (ring_mat2 (&1) (&0) (&0) (&1):mat2))
          (tg:mat2->bool)` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `(ring_mat2 (&1) (&0) (&0) (&1):mat2)` THEN
  REWRITE_TAC[MODULAR_GROUP_TRANSLATION]);;

(* The arithmetic of the dimension formula: 12 g + 6 c = idx + 12, a         *)
(* divisor of degree dg with 12 dg = xk >= 2 idx, and Riemann-Roch.          *)
let DIM_FORMULA_ARITH = prove
 (`!g c idx xk (dg:int) d.
     12 * g + 6 * c = idx + 12 /\ 1 <= c /\ 2 * idx <= xk /\
     &12 * dg = &xk /\
     (&2 * &g - &1 <= dg ==> &d = dg + &1 - &g)
     ==> xk + 6 * c <= idx + 12 * d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

let DIM_FORMULA_ARITH_SUB = prove
 (`!k x c d. 1 <= k /\ k * x + 6 * c <= x + 12 * d
             ==> (k - 1) * x + 6 * c <= 12 * d`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN
  SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL [REWRITE_TAC[ARITH]; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN REWRITE_TAC[SUC_SUB1; MULT_CLAUSES] THEN
  SPEC_TAC(`k * x:num`,`y:num`) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The field of q-expansions of Gamma_1(M) over C as the function field of a *)
(* curve, with the function j: the degree over C(j) is the index of          *)
(* +-Gamma_1(M), j has triple zeros, j - 1728 has double zeros, and          *)
(* 12 g + 6 c = index + 12 with c the number of cusps.                       *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_FUNCTION_FIELD_FACTS = prove
 (`!M. ~(M = 0) /\ 5 <= M
       ==> field_extension
             (complex_ring,qexp_function_field_c complex_ring
              (congruence_subgroup_1 M))
             (laurent_const complex_ring) /\
           modular_jq complex_ring IN
           ring_carrier(qexp_function_field_c complex_ring
                        (congruence_subgroup_1 M)) /\
           transcendental_over
             (complex_ring,qexp_function_field_c complex_ring
              (congruence_subgroup_1 M))
             (laurent_const complex_ring) (modular_jq complex_ring) /\
           finite_extension
            (subfield_generated
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
               (modular_jq complex_ring INSERT
                IMAGE (laurent_const complex_ring)
                      (ring_carrier complex_ring)),
             qexp_function_field_c complex_ring (congruence_subgroup_1 M)) I /\
           separable_extension
            (subfield_generated
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
               (modular_jq complex_ring INSERT
                IMAGE (laurent_const complex_ring)
                      (ring_carrier complex_ring)),
             qexp_function_field_c complex_ring (congruence_subgroup_1 M)) I /\
           curve_over
             (complex_ring,qexp_function_field_c complex_ring
              (congruence_subgroup_1 M))
             (laurent_const complex_ring) /\
           extension_degree
            (subfield_generated
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
               (modular_jq complex_ring INSERT
                IMAGE (laurent_const complex_ring)
                      (ring_carrier complex_ring)),
             qexp_function_field_c complex_ring (congruence_subgroup_1 M)) I =
           CARD
               (group_cosets modular_group
                {x | x IN congruence_subgroup_1 M \/
                 mat2_neg x IN congruence_subgroup_1 M}) /\
           (!w. curve_place
                 (complex_ring,qexp_function_field_c complex_ring
                  (congruence_subgroup_1 M))
                 (laurent_const complex_ring) w /\
                &0 <
                    curve_ord
                        (qexp_function_field_c complex_ring
                         (congruence_subgroup_1 M))
                       w (modular_jq complex_ring)
                ==> curve_ord
                    (qexp_function_field_c complex_ring
                     (congruence_subgroup_1 M))
                      w (modular_jq complex_ring) = &3) /\
           (!w. curve_place
                 (complex_ring,qexp_function_field_c complex_ring
                  (congruence_subgroup_1 M))
                 (laurent_const complex_ring) w /\
                &0 <
                    curve_ord
                        (qexp_function_field_c complex_ring
                         (congruence_subgroup_1 M))
                       w (ring_sub (laurent_field complex_ring)
                            (modular_jq complex_ring)
                            (ring_of_num (laurent_field complex_ring) 1728))
                ==> curve_ord
                    (qexp_function_field_c complex_ring
                     (congruence_subgroup_1 M))
                      w (ring_sub (laurent_field complex_ring)
                           (modular_jq complex_ring)
                           (ring_of_num (laurent_field complex_ring) 1728)) =
                    &2) /\
           12 * curve_genus
                 (complex_ring,qexp_function_field_c complex_ring
                  (congruence_subgroup_1 M))
                 (laurent_const complex_ring) +
           6 * CARD {group_setmul modular_group
                       (right_coset modular_group (congruence_subgroup_1 M) x)
                       {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                                y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                     x IN group_carrier modular_group} =
           CARD
               (group_cosets modular_group
                {x | x IN congruence_subgroup_1 M \/
                 mat2_neg x IN congruence_subgroup_1 M}) + 12 /\
           1 <= CARD {group_setmul modular_group
                        (right_coset modular_group (congruence_subgroup_1 M) x)
                        {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                                 y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                      x IN group_carrier modular_group}`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `4 <= M` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group (congruence_subgroup_1 M)) /\
      sl2_t IN congruence_subgroup_1 M`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
      EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1];
      REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  RING_CHAR_COMPLEX_RING; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]
                  THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    FINRANK_ADJOIN_JQ_LBC_GAMMA1_EQ_INDEX) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    ORD_EQ_THREE_TWO_LBC_GAMMA1) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    TWELVE_MUL_GENUS_LBC_GAMMA1_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SL2Z_DOUBLE_COSETS_CARD_POS THEN ASM_REWRITE_TAC[]);;

(* The weight floor divisor of weight m on X_1(M) over C and its degree. *)
let X1_COMPLEX_WEIGHT_FLOOR_DIVISOR = prove
 (`!M m. ~(M = 0) /\ 5 <= M
         ==> ?d. d IN group_carrier
                   (free_abelian_group
                     {w | curve_place
                           (complex_ring,
                            qexp_function_field_c complex_ring
                                (congruence_subgroup_1 M))
                           (laurent_const complex_ring) w}) /\
                 (!w. curve_place
                       (complex_ring,
                        qexp_function_field_c complex_ring
                            (congruence_subgroup_1 M))
                       (laurent_const complex_ring) w
                      ==> dest_frag d w =
                          (if &0 < curve_ord
                                    (qexp_function_field_c complex_ring
                                       (congruence_subgroup_1 M)) w
                                           (modular_jq complex_ring)
                           then (&2 * &m *
                                 curve_ord
                                  (qexp_function_field_c complex_ring
                                     (congruence_subgroup_1 M)) w
                                         (modular_jq complex_ring))
                                div &3
                           else &0) +
                          (if &0 < curve_ord
                                    (qexp_function_field_c complex_ring
                                       (congruence_subgroup_1 M)) w
                                    (ring_sub (laurent_field complex_ring)
                                       (modular_jq complex_ring)
                                       (ring_of_num
                                          (laurent_field complex_ring) 1728))
                           then (&m *
                                 curve_ord
                                  (qexp_function_field_c complex_ring
                                     (congruence_subgroup_1 M)) w
                                  (ring_sub (laurent_field complex_ring)
                                     (modular_jq complex_ring)
                                     (ring_of_num
                                        (laurent_field complex_ring) 1728)))
                                div &2
                           else &0) +
                          (if curve_ord
                               (qexp_function_field_c complex_ring
                                (congruence_subgroup_1 M))
                               w (modular_jq complex_ring) < &0
                           then &m *
                                curve_ord
                                 (qexp_function_field_c complex_ring
                                    (congruence_subgroup_1 M)) w
                                        (modular_jq complex_ring)
                           else &0)) /\
                 &6 * curve_divisor_degree
                        (complex_ring,
                         qexp_function_field_c complex_ring
                             (congruence_subgroup_1 M))
                        (laurent_const complex_ring) d =
                 &m *
                     &(CARD
                       (group_cosets modular_group
                        {x | x IN congruence_subgroup_1 M \/
                         mat2_neg x IN congruence_subgroup_1 M}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` X1_COMPLEX_FUNCTION_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `qexp_function_field_c complex_ring
    (congruence_subgroup_1 M)`;
    `laurent_const complex_ring`; `modular_jq complex_ring`;
    `ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
       (ring_of_num (laurent_field complex_ring) 1728)`; `m:num`]
   CURVE_WEIGHT_FLOOR_DIVISOR_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_SUB_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:(ig1c_lc->bool)frag` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `qexp_function_field_c complex_ring
    (congruence_subgroup_1 M)`;
    `laurent_const complex_ring`; `modular_jq complex_ring`;
    `ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
       (ring_of_num (laurent_field complex_ring) 1728)`; `m:num`;
    `d:(ig1c_lc->bool)frag`]
   CURVE_WEIGHT_FLOOR_DIVISOR_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_SUB_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED];
    ASM_REWRITE_TAC[]]);;

(* Riemann-Roch on X_1(M) over C: a divisor dv with 12 deg dv = k index,     *)
(* k >= 2, has 12 l(dv) >= (k - 1) index + 6 c.                              *)
let X1_COMPLEX_DIM_BOUND = prove
 (`!M k (dv:(ig1c_lc->bool)frag).
     ~(M = 0) /\ 5 <= M /\ 2 <= k /\
     dv IN group_carrier
            (free_abelian_group
              {w | curve_place
                    (complex_ring,
                     qexp_function_field_c complex_ring
                         (congruence_subgroup_1 M))
                    (laurent_const complex_ring) w}) /\
     &12 * curve_divisor_degree
             (complex_ring,qexp_function_field_c complex_ring
              (congruence_subgroup_1 M))
             (laurent_const complex_ring) dv =
     &k *
         &(CARD
           (group_cosets modular_group
            {x | x IN congruence_subgroup_1 M \/
             mat2_neg x IN congruence_subgroup_1 M}))
     ==> (k - 1) *
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M}) +
         6 * CARD {group_setmul modular_group
                     (right_coset modular_group (congruence_subgroup_1 M) x)
                     {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                              y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group} <=
         12 * module_dimension complex_ring
               (submodule_generated complex_ring
                 (algebra_module
                   (complex_ring,
                    qexp_function_field_c complex_ring
                        (congruence_subgroup_1 M))
                   (laurent_const complex_ring))
                 (curve_lspace
                   (complex_ring,
                    qexp_function_field_c complex_ring
                        (congruence_subgroup_1 M))
                   (laurent_const complex_ring) dv))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` X1_COMPLEX_FUNCTION_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `qexp_function_field_c complex_ring
    (congruence_subgroup_1 M)`;
    `laurent_const complex_ring`; `modular_jq complex_ring`;
    `dv:(ig1c_lc->bool)frag`]
   CURVE_ELL_LARGE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC DIM_FORMULA_ARITH_SUB THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC DIM_FORMULA_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`curve_genus
      (complex_ring,qexp_function_field_c complex_ring
       (congruence_subgroup_1 M))
      (laurent_const complex_ring)`;
    `curve_divisor_degree
      (complex_ring,qexp_function_field_c complex_ring
       (congruence_subgroup_1 M))
      (laurent_const complex_ring) (dv:(ig1c_lc->bool)frag)`] THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL; GSYM INT_OF_NUM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Half the divisor of a form of weight one. Let wf be a form of weight one  *)
(* on Gamma_1(M), not zero, vf a function with vf theta(j) = E(wf)^2, and dw *)
(* a divisor with 2 dw = div(vf) + (the weight floor divisor of weight 1).   *)
(* Then 12 deg(k dw) = k index, and every xs in L(k dw) gives the form of    *)
(* weight k with q-expansion xs E(wf)^k.                                     *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_HALF_DIVISOR_DEGREE = prove
 (`!M k (vf:ig1c_lc) (dw:(ig1c_lc->bool)frag).
     ~(M = 0) /\ 5 <= M /\
     vf IN
         ring_carrier(qexp_function_field_c complex_ring
                      (congruence_subgroup_1 M)) /\
     ~(vf = ring_0 (laurent_field complex_ring)) /\
     dw IN group_carrier
            (free_abelian_group
              {w | curve_place
                    (complex_ring,
                     qexp_function_field_c complex_ring
                         (congruence_subgroup_1 M))
                    (laurent_const complex_ring) w}) /\
     (!w. curve_place
           (complex_ring,qexp_function_field_c complex_ring
            (congruence_subgroup_1 M))
           (laurent_const complex_ring) w
          ==> &2 * dest_frag dw w =
              curve_ord
                  (qexp_function_field_c complex_ring
                   (congruence_subgroup_1 M)) w vf +
              ((if &0 < curve_ord
                         (qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M)) w
                         (modular_jq complex_ring)
                then (&2 *
                      curve_ord
                       (qexp_function_field_c complex_ring
                        (congruence_subgroup_1 M)) w
                       (modular_jq complex_ring)) div &3
                else &0) +
               (if &0 < curve_ord
                         (qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M)) w
                         (ring_sub (laurent_field complex_ring)
                            (modular_jq complex_ring)
                            (ring_of_num (laurent_field complex_ring) 1728))
                then curve_ord
                      (qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M)) w
                      (ring_sub (laurent_field complex_ring)
                         (modular_jq complex_ring)
                         (ring_of_num (laurent_field complex_ring) 1728))
                     div &2
                else &0) +
               (if curve_ord
                    (qexp_function_field_c complex_ring
                     (congruence_subgroup_1 M)) w
                    (modular_jq complex_ring) < &0
                then curve_ord
                      (qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M)) w
                      (modular_jq complex_ring)
                else &0)))
     ==> frag_cmul (&k) dw IN
         group_carrier
          (free_abelian_group
            {w | curve_place
                  (complex_ring,
                   qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M))
                  (laurent_const complex_ring) w}) /\
         &12 * curve_divisor_degree
                 (complex_ring,qexp_function_field_c complex_ring
                  (congruence_subgroup_1 M))
                 (laurent_const complex_ring) (frag_cmul (&k) dw) =
         &k *
             &(CARD
               (group_cosets modular_group
                {x | x IN congruence_subgroup_1 M \/
                 mat2_neg x IN congruence_subgroup_1 M}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` X1_COMPLEX_FUNCTION_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
  MP_TAC(SPECL [`M:num`; `1`] X1_COMPLEX_WEIGHT_FLOOR_DIVISOR) THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(ig1c_lc->bool)frag` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP CURVE_OVER_IMP) THEN
  REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `vf:ig1c_lc`) THEN
  ASM_REWRITE_TAC[QEXP_FIELD_OPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `pv:(ig1c_lc->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_cmul (&2) (dw:(ig1c_lc->bool)frag) = frag_add pv d1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`complex_ring`; `qexp_function_field_c complex_ring
      (congruence_subgroup_1 M)`;
      `laurent_const complex_ring`] CURVE_DIVISOR_EQ) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
    REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_ADD] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `curve_divisor_degree
     (complex_ring,qexp_function_field_c complex_ring
      (congruence_subgroup_1 M))
     (laurent_const complex_ring)`) THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_ADD] THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN
  UNDISCH_TAC
   `&6 * curve_divisor_degree
           (complex_ring,qexp_function_field_c complex_ring
            (congruence_subgroup_1 M))
           (laurent_const complex_ring) (d1:(ig1c_lc->bool)frag) =
    &(CARD
      (group_cosets modular_group
       {x | x IN congruence_subgroup_1 M \/
        mat2_neg x IN congruence_subgroup_1 M}))` THEN
  MATCH_ACCEPT_TAC(INT_RING
   `!x y i k:int. &6 * y = i ==> &2 * x = y ==> &12 * k * x = k * i`));;

(* Orders: 0 <= ox + k dw and 2 dw = ov + (floor at weight 1) give           *)
(* 0 <= 2 ox + k ov + (floor at weight k), the floors being linear in the    *)
(* weight where the orders of j and j - 1728 are 3 and 2.                    *)
let HALF_DIVISOR_ORD_ARITH = prove
 (`!k ox ov dwv wf1 wfk a b c:int.
     &6 * wf1 = &4 * a + &3 * b + --(&6) * c
     ==> &6 * wfk = (&4 * k) * a + (&3 * k) * b + --(&6 * k) * c
     ==> &0 <= ox + k * dwv
     ==> &2 * dwv = ov + wf1
     ==> &0 <= (&2 * ox + k * ov) + wfk`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `wfk:int = k * wf1` SUBST1_TAC THENL
   [MATCH_MP_TAC(INT_RING
     `!k wf1 wfk a b c:int.
        &6 * wfk = (&4 * k) * a + (&3 * k) * b + --(&6 * k) * c /\
        &6 * wf1 = &4 * a + &3 * b + --(&6) * c
        ==> wfk = k * wf1`) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(INT_ARITH
   `!k ox ov dwv wf1:int.
      &0 <= ox + k * dwv /\ k * ov + k * wf1 = &2 * (k * dwv)
      ==> &0 <= (&2 * ox + k * ov) + k * wf1`) THEN
  EXISTS_TAC `dwv:int` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(INT_RING
   `!k ov wf1 dwv:int.
      &2 * dwv = ov + wf1 ==> k * ov + k * wf1 = &2 * (k * dwv)`) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X1_COMPLEX_HALF_DIVISOR_FORMS = prove
 (`!M k wf (vf:ig1c_lc) (dw:(ig1c_lc->bool)frag) xs.
     ~(M = 0) /\ 5 <= M /\ 1 <= k /\
     modular_form 1 (congruence_subgroup_1 M) wf /\
     vf IN
         ring_carrier(qexp_function_field_c complex_ring
                      (congruence_subgroup_1 M)) /\
     ~(vf = ring_0 (laurent_field complex_ring)) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
           /\
     dw IN group_carrier
            (free_abelian_group
              {w | curve_place
                    (complex_ring,
                     qexp_function_field_c complex_ring
                         (congruence_subgroup_1 M))
                    (laurent_const complex_ring) w}) /\
     (!w. curve_place
           (complex_ring,qexp_function_field_c complex_ring
            (congruence_subgroup_1 M))
           (laurent_const complex_ring) w
          ==> &2 * dest_frag dw w =
              curve_ord
                  (qexp_function_field_c complex_ring
                   (congruence_subgroup_1 M)) w vf +
              ((if &0 < curve_ord
                         (qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M)) w
                         (modular_jq complex_ring)
                then (&2 *
                      curve_ord
                       (qexp_function_field_c complex_ring
                        (congruence_subgroup_1 M)) w
                       (modular_jq complex_ring)) div &3
                else &0) +
               (if &0 < curve_ord
                         (qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M)) w
                         (ring_sub (laurent_field complex_ring)
                            (modular_jq complex_ring)
                            (ring_of_num (laurent_field complex_ring) 1728))
                then curve_ord
                      (qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M)) w
                      (ring_sub (laurent_field complex_ring)
                         (modular_jq complex_ring)
                         (ring_of_num (laurent_field complex_ring) 1728))
                     div &2
                else &0) +
               (if curve_ord
                    (qexp_function_field_c complex_ring
                     (congruence_subgroup_1 M)) w
                    (modular_jq complex_ring) < &0
                then curve_ord
                      (qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M)) w
                      (modular_jq complex_ring)
                else &0))) /\
     xs IN curve_lspace
            (complex_ring,qexp_function_field_c complex_ring
             (congruence_subgroup_1 M))
            (laurent_const complex_ring) (frag_cmul (&k) dw)
     ==> ?f. modular_form k (congruence_subgroup_1 M) f /\
             laurent_embed complex_ring
                 (\i:1->num. qcoefficient (&1) f (i one)) =
             ring_mul (laurent_field complex_ring) xs
               (ring_pow (laurent_field complex_ring)
                  (laurent_embed complex_ring
                     (\i:1->num. qcoefficient (&1) wf (i one))) k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    LABEL_TAC "dwv" (el 8 (CONJUNCTS th)) THEN
    LABEL_TAC "xl" (el 9 (CONJUNCTS th))) THEN
  MP_TAC(SPEC `M:num` X1_COMPLEX_FUNCTION_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `k:num`] X1_COMPLEX_WEIGHT_FLOOR_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dk:(ig1c_lc->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dk") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `field(laurent_field complex_ring) /\
    integral_domain(laurent_field complex_ring) /\
    laurent_theta complex_ring (modular_jq complex_ring) IN
    ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD; FIELD_COMPLEX_RING;
             LAURENT_THETA; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xs:ig1c_lc) IN
    ring_carrier(qexp_function_field_c complex_ring (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [USE_THEN "xl" MP_TAC THEN SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xs:ig1c_lc) IN ring_carrier(laurent_field complex_ring) /\
    (vf:ig1c_lc) IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP_FIELD_CARRIER_SUBSET THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2 IN
    ring_carrier(qexp_function_field_c complex_ring (congruence_subgroup_1 M))
        /\
    ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k IN
    ring_carrier(qexp_function_field_c complex_ring (congruence_subgroup_1 M))
        /\
    ~(ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k =
      ring_0 (laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`qexp_function_field_c complex_ring (congruence_subgroup_1 M)`;
      `xs:ig1c_lc`; `2`]
     RING_POW) THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c complex_ring (congruence_subgroup_1 M)`;
      `vf:ig1c_lc`;
      `k:num`] RING_POW) THEN
    ASM_REWRITE_TAC[QEXP_FIELD_OPS] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2)
      (ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k) IN
    ring_carrier(qexp_function_field_c complex_ring (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`qexp_function_field_c complex_ring (congruence_subgroup_1 M)`;
      `ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2`;
      `ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k`]
     RING_MUL) THEN
    ASM_REWRITE_TAC[QEXP_FIELD_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2)
      (ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k) IN
    curve_lspace
     (complex_ring,qexp_function_field_c complex_ring
      (congruence_subgroup_1 M))
     (laurent_const complex_ring) (dk:(ig1c_lc->bool)frag)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    USE_THEN "xl" (MP_TAC o CONJUNCT2 o
      REWRITE_RULE[curve_lspace; IN_ELIM_THM]) THEN
    REWRITE_TAC[QEXP_FIELD_OPS] THEN
    ASM_CASES_TAC `(xs:ig1c_lc) = ring_0 (laurent_field complex_ring)` THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "xo") THEN DISJ2_TAC THEN
    X_GEN_TAC `w:ig1c_lc->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~(ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2 =
        ring_0 (laurent_field complex_ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `qexp_function_field_c complex_ring
      (congruence_subgroup_1 M)`;
      `laurent_const complex_ring`; `w:ig1c_lc->bool`;
      `ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2`;
      `ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k`]
     CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[QEXP_FIELD_OPS] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `qexp_function_field_c complex_ring
      (congruence_subgroup_1 M)`;
      `laurent_const complex_ring`; `w:ig1c_lc->bool`; `xs:ig1c_lc`; `2`]
     CURVE_ORD_POW) THEN
    MP_TAC(ISPECL
     [`complex_ring`; `qexp_function_field_c complex_ring
      (congruence_subgroup_1 M)`;
      `laurent_const complex_ring`; `w:ig1c_lc->bool`; `vf:ig1c_lc`;
      `k:num`]
     CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[QEXP_FIELD_OPS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "dk" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `curve_place
               (complex_ring,qexp_function_field_c complex_ring
                (congruence_subgroup_1 M))
               (laurent_const complex_ring) (w:ig1c_lc->bool)`)]) THEN
    USE_THEN "dwv" (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `curve_place
               (complex_ring,qexp_function_field_c complex_ring
                (congruence_subgroup_1 M))
               (laurent_const complex_ring) (w:ig1c_lc->bool)`))) THEN
    USE_THEN "xo" (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `curve_place
               (complex_ring,qexp_function_field_c complex_ring
                (congruence_subgroup_1 M))
               (laurent_const complex_ring) (w:ig1c_lc->bool)`))) THEN
    REWRITE_TAC[DEST_FRAG_CMUL] THEN
    SUBGOAL_THEN
     `(&0 <
       curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
              (w:ig1c_lc->bool) (modular_jq complex_ring)
       ==> curve_ord
           (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
              (w:ig1c_lc->bool) (modular_jq complex_ring) = &3) /\
      (&0 <
       curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
              (w:ig1c_lc->bool)
              (ring_sub (laurent_field complex_ring)
                 (modular_jq complex_ring)
                 (ring_of_num (laurent_field complex_ring) 1728))
       ==> curve_ord
           (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
              (w:ig1c_lc->bool)
              (ring_sub (laurent_field complex_ring)
                 (modular_jq complex_ring)
                 (ring_of_num (laurent_field complex_ring) 1728)) = &2)`
    (LABEL_TAC "o32") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "o32" (fun th ->
      MP_TAC(MATCH_MP (ISPEC `k:num` CURVE_WEIGHT_FLOOR_ARITH) th) THEN
      MP_TAC(REWRITE_RULE[INT_MUL_LID; INT_MUL_RID]
       (MATCH_MP (ISPEC `1` CURVE_WEIGHT_FLOOR_ARITH) th))) THEN
    MATCH_ACCEPT_TAC HALF_DIVISOR_ORD_ARITH;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `int_form_ratios_c complex_ring (congruence_subgroup_1 M)`;
    `k:num`;
    `dk:(ig1c_lc->bool)frag`;
    `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2)
      (ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k)`]
   INTEGRAL_OF_MEM_RIEMANN_ROCH_SPACE_WEIGHT_FLOOR) THEN
  SIMP_TAC[FIELD_COMPLEX_RING; INT_FORM_RATIOS_C_SUBSET_LAURENT_FIELD] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `k:num`;
    `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) (xs:ig1c_lc) 2)
      (ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k)`]
   EXISTS_MODULAR_FORM_GAMMA1_QEXP_EQ_MUL_THETAL_POW_OF_INTEGRAL) THEN
  ASM_REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EXISTS_MODULAR_FORM_GAMMA1_QEXP_EQ_MUL_POW_OF_QEXP_EQ_SQ THEN
  EXISTS_TAC `f2:complex->complex` THEN
  ASM_REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) (vf:ig1c_lc) k)
      (ring_pow (laurent_field complex_ring)
         (laurent_theta complex_ring (modular_jq complex_ring)) k) =
    ring_pow (laurent_field complex_ring)
      (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one)))
      (k * 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field complex_ring`; `vf:ig1c_lc`;
      `laurent_theta complex_ring (modular_jq complex_ring)`; `k:num`]
     RING_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[RING_POW_POW; LAURENT_EMBED_QCOEFF_IN] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW_POW; RING_POW;
               LAURENT_EMBED_QCOEFF_IN; GSYM RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The dimension formula from half the divisor of a form of weight one:      *)
(* with wf, vf and dw as above there are d linearly independent forms of     *)
(* weight wt >= 2 on Gamma_1(M) with (wt - 1) index + 6 c <= 12 d.           *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_DIM_FORMULA_OF_HALF_DIVISOR = prove
 (`!M wt wf (vf:ig1c_lc) (dw:(ig1c_lc->bool)frag).
     ~(M = 0) /\ 5 <= M /\ 2 <= wt /\
     modular_form 1 (congruence_subgroup_1 M) wf /\
     ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
     vf IN
         ring_carrier(qexp_function_field_c complex_ring
                      (congruence_subgroup_1 M)) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
           /\
     dw IN group_carrier
            (free_abelian_group
              {w | curve_place
                    (complex_ring,
                     qexp_function_field_c complex_ring
                         (congruence_subgroup_1 M))
                    (laurent_const complex_ring) w}) /\
     (!w. curve_place
           (complex_ring,qexp_function_field_c complex_ring
            (congruence_subgroup_1 M))
           (laurent_const complex_ring) w
          ==> &2 * dest_frag dw w =
              curve_ord
                  (qexp_function_field_c complex_ring
                   (congruence_subgroup_1 M)) w vf +
              ((if &0 < curve_ord
                         (qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M)) w
                         (modular_jq complex_ring)
                then (&2 *
                      curve_ord
                       (qexp_function_field_c complex_ring
                        (congruence_subgroup_1 M)) w
                       (modular_jq complex_ring)) div &3
                else &0) +
               (if &0 < curve_ord
                         (qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M)) w
                         (ring_sub (laurent_field complex_ring)
                            (modular_jq complex_ring)
                            (ring_of_num (laurent_field complex_ring) 1728))
                then curve_ord
                      (qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M)) w
                      (ring_sub (laurent_field complex_ring)
                         (modular_jq complex_ring)
                         (ring_of_num (laurent_field complex_ring) 1728))
                     div &2
                else &0) +
               (if curve_ord
                    (qexp_function_field_c complex_ring
                     (congruence_subgroup_1 M)) w
                    (modular_jq complex_ring) < &0
                then curve_ord
                      (qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M)) w
                      (modular_jq complex_ring)
                else &0)))
     ==> ?d f. (!i. i < d ==> modular_form wt (congruence_subgroup_1 M) (f i))
         /\
               (!a. (!z. z IN upper_halfplane
                         ==> vsum {i | i < d} (\i. a i * f i z) = Cx(&0))
                    ==> (!i. i < d ==> a i = Cx(&0))) /\
               (wt - 1) *
               CARD
                   (group_cosets modular_group
                    {x | x IN congruence_subgroup_1 M \/
                     mat2_neg x IN congruence_subgroup_1 M}) +
               6 * CARD {group_setmul modular_group
                           (right_coset modular_group (congruence_subgroup_1 M)
                            x)
                           {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                                    y = mat2_neg (ring_mat2 (&1) n (&0) (&1))}
                                        |
                         x IN group_carrier modular_group} <=
               12 * d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` X1_COMPLEX_FUNCTION_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain(laurent_field complex_ring) /\
    laurent_theta complex_ring (modular_jq complex_ring) IN
    ring_carrier(laurent_field complex_ring) /\
    (vf:ig1c_lc) IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD; FIELD_COMPLEX_RING;
             LAURENT_THETA; MODULAR_JQ] THEN
    MATCH_MP_TAC QEXP_FIELD_CARRIER_SUBSET THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one)) =
      ring_0 (laurent_field complex_ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_EMBED_QCOEFF_NONZERO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QEXP1_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`1`; `M:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((vf:ig1c_lc) = ring_0 (laurent_field complex_ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul (laurent_field complex_ring) vf
        (laurent_theta complex_ring (modular_jq complex_ring)) =
      ring_pow (laurent_field complex_ring)
        (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one)))
        2` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; LAURENT_EMBED_QCOEFF_IN;
                 ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `wt:num`; `vf:ig1c_lc`; `dw:(ig1c_lc->bool)frag`]
   X1_COMPLEX_HALF_DIVISOR_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `wt:num`; `frag_cmul (&wt) (dw:(ig1c_lc->bool)frag)`]
   X1_COMPLEX_DIM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 M`; `wt:num`; `frag_cmul (&wt)
    (dw:(ig1c_lc->bool)frag)`;
    `ring_pow (laurent_field complex_ring)
      (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one)))
      wt`]
   FORMS_OF_LSPACE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE;
      MP_TAC(ISPECL
       [`complex_ring`; `Cx`; `M:num`;
        `frag_cmul (&wt) (dw:(ig1c_lc->bool)frag)`]
       FINITE_DIMENSIONAL_RIEMANN_ROCH_SPACE_LBC_GAMMA1) THEN
      ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[LBC_QEXP_FIELD_COMPLEX];
      SIMP_TAC[RING_POW; LAURENT_EMBED_QCOEFF_IN];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; LAURENT_EMBED_QCOEFF_IN];
      X_GEN_TAC `xs:ig1c_lc` THEN DISCH_TAC THEN
      MATCH_MP_TAC X1_COMPLEX_HALF_DIVISOR_FORMS THEN
      MAP_EVERY EXISTS_TAC [`vf:ig1c_lc`; `dw:(ig1c_lc->bool)frag`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:num->complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

remove_type_abbrev "ig1c_lc";;
the_interface := mg_ig_dimrr_saved_interface;;
type_invention_error := mg_ig_dimrr_saved_tie;;
