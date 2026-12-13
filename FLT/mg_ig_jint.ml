(* ========================================================================= *)
(* Forms of level one as polynomials in j, and the norm of a form on         *)
(* Gamma_1(M) to level one, with the arithmetic of the coefficients.         *)
(*                                                                           *)
(* 1. The power series over a subring R of a field k as a subring of k((t))  *)
(*    (laurent_powser_over). The numbers that are algebraic integers up to   *)
(*    a power of M form a subring of the complex numbers                     *)
(*    (LEVEL_POW_INTEGERS_SUBRING).                                          *)
(* 2. For a form g of weight k on Gamma_1(M) with an integral q-expansion    *)
(*    and a matrix r of SL2(Z), the slash g | r is represented at width M by *)
(*    a power series (SLASH_GAMMA1_QSUMS) whose coefficients are algebraic   *)
(*    integers up to a power of M (SLASH_GAMMA1_SERIES_INTEGRAL).            *)
(* 3. For a form A of level one and weight 12 k the norm of A - g^12 from    *)
(*    Gamma_1(M) to level one is a form of level one, the product of the     *)
(*    A - (g | r)^12 over the coset representatives r (SL2Z_NORM_SUB_POW12), *)
(*    and its q-expansion has coefficients that are algebraic integers up    *)
(*    to a power of M when the series of A at width M has                    *)
(*    (SL2Z_NORM_SUB_POW12_SERIES).                                          *)
(* 4. The q-expansion of a form of level one and weight 12 m with            *)
(*    coefficients in a subring R of the complex numbers is P(j) Delta^m     *)
(*    with a polynomial P of degree at most m over R                         *)
(*    (LEVEL_ONE_FORM_SERIES_POLY_JQ; over R = C this is the theorem         *)
(*    EXISTS_POLYNOMIAL_QEXPANSION_EQ_JQ_MUL_OF_LEVEL_ONE): the function is  *)
(*    a polynomial in j times Delta^m, the series are equal by uniqueness,   *)
(*    and P(j) = S j^m / E4^(3m) has its coefficients in R.                  *)
(*                                                                           *)
(* Differences, finite products and finite sums of series                    *)
(* that represent functions (LAURENT_QSUMS_SUB, _RING_PRODUCT,               *)
(* _RING_SUM_NUMSEG); coefficients of a product vanish below twice the       *)
(* bound (LAURENT_COEFF_MUL_VANISH); images of integer series are power      *)
(* series over every subring (INT_SERIES_C_IN_POWSER_OVER).                  *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

let mg_ig_jint_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_x1div.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_cpx_qexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
type_invention_error := false;;
needs "FLT/mg_qexp_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_cpx_forms.ml";;
type_invention_error := false;;
needs "FLT/mg_red_span.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_intalg.ml";;
type_invention_error := mg_ig_jint_saved_tie;;

let mg_ig_jint_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The power series over a subring R of a field k, as a subring of           *)
(* k((t)).                                                                   *)
(* ------------------------------------------------------------------------- *)

let laurent_powser_over = new_definition
 `laurent_powser_over (k:A ring) (R:A->bool) =
        IMAGE (laurent_embed k)
              (ring_carrier (powser_ring k (:1)) INTER {p | !m. p m IN R})`;;

let LAURENT_POWSER_OVER_SUBRING = prove
 (`!(k:A ring) R.
        field k /\ R subring_of k
        ==> laurent_powser_over k R subring_of laurent_field k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_powser_over] THEN
  MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
  ASM_SIMP_TAC[SUBRING_POWSER_INTO_SUBRING] THEN
  ASM_MESON_TAC[LAURENT_FIELD; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* Its elements have their coefficients in R and none of negative index.     *)
let LAURENT_POWSER_OVER_COEFF = prove
 (`!(k:A ring) R s.
        field k /\ R subring_of k /\ s IN laurent_powser_over k R
        ==> s IN ring_carrier (laurent_field k) /\
            (!i. laurent_coeff k i s IN R) /\
            (!i. i < &0 ==> laurent_coeff k i s = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[laurent_powser_over; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p:(1->num)->A` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)))) THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT2) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COEFF] THEN ASM_MESON_TAC[IN_SUBRING_0];
    SIMP_TAC[INT_ARITH `i:int < &0 ==> ~(&0 <= i)`]]);;

(* A series with coefficients in R is such an element.                       *)
let IN_LAURENT_POWSER_OVER_EMBED = prove
 (`!(k:A ring) R (a:num->A).
        R subring_of k /\ (!n. a n IN R)
        ==> laurent_embed k (\m:1->num. a (m one)) IN laurent_powser_over k R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_powser_over] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; LRW_POWSER1_CARRIER; COEFF] THEN
  ASM_MESON_TAC[subring_of; SUBSET]);;

(* The numbers that are algebraic integers up to a power of N form a         *)
(* subring of the complex numbers.                                           *)
let LEVEL_POW_INTEGERS_SUBRING = prove
 (`!N. level_pow_integers N subring_of complex_ring`,
  GEN_TAC THEN
  REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
  MP_TAC(SPEC `N:num` LEVEL_POW_INTEGERS_RING) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBST1_TAC(COMPLEX_RING `Cx(&0) = Cx(&1) + --Cx(&1)`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The slashes of a form on Gamma_1(M) and their series at width M.          *)
(* ------------------------------------------------------------------------- *)

let SLASH_GAMMA1_QSUMS = prove
 (`!M k g gm.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) g /\
            gm IN group_carrier modular_group
        ==> laurent_qsums (&M)
              (laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&M) (modular_slash (&k) gm g)
                  (m one)))
              (modular_slash (&k) gm g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULAR_FORM]) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; HOLOMORPHIC_ON_SLASH; SL2Z_DET;
               INT_LT_01] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[GAMMAN_SUBSET_GAMMA1; SUBSET]);;

(* The coefficients of that series are algebraic integers up to a power of   *)
(* M when the q-expansion of the form is integral.                           *)
let SLASH_GAMMA1_SERIES_INTEGRAL = prove
 (`!M k g (pg:(1->num)->int) gm.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) g /\
            is_integral_qexp g pg /\
        gm IN group_carrier modular_group
        ==> laurent_embed complex_ring
              (\m:1->num. qcoefficient (&M) (modular_slash (&k) gm g) (m one))
                  IN
            laurent_powser_over complex_ring (level_pow_integers M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `level_pow_integers M`;
    `\n:num. qcoefficient (&M) (modular_slash (&k) gm g) n`]
    IN_LAURENT_POWSER_OVER_EMBED) THEN
  REWRITE_TAC[LEVEL_POW_INTEGERS_SUBRING] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `k:num`; `g:complex->complex`; `pg:(1->num)->int`; `gm:mat2`]
   EXISTS_INTEGRAL_LEVEL_POW_MUL_QEXPANSION_SLASH_COEFF) THEN
  ASM_REWRITE_TAC[level_pow_integers; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Differences and finite products of series that represent                  *)
(* functions.                                                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_SUB = prove
 (`!h s s' fn fn'.
        laurent_qsums h s fn /\ laurent_qsums h s' fn'
        ==> laurent_qsums h (ring_sub (laurent_field complex_ring) s s')
                            (\z. fn z - fn' z)`,
  REWRITE_TAC[ring_sub; complex_sub] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_QSUMS_ADD THEN ASM_SIMP_TAC[LAURENT_QSUMS_NEG]);;

let LAURENT_QSUMS_RING_PRODUCT = prove
 (`!h (t:K->bool)
    (S:K->((1->num)->complex)#((1->num)->complex)->bool) f.
        &0 < h /\ FINITE t /\
        (!x. x IN t ==> laurent_qsums h (S x) (f x))
        ==> laurent_qsums h
              (ring_product (laurent_field complex_ring) t S)
              (\z. cproduct t (\x. f x z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; CPRODUCT_CLAUSES; NOT_IN_EMPTY] THEN
    MP_TAC(SPECL [`h:real`; `Cx(&1)`] LAURENT_QSUMS_CONST) THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(S:K->((1->num)->complex)#((1->num)->complex)->bool) a IN
    ring_carrier (laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[laurent_qsums]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; CPRODUCT_CLAUSES] THEN
  MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The norm of A - g^12 from Gamma_1(M) to level one, for a form A of level  *)
(* one and weight 12 k: a form of level one, the product of the              *)
(* A - (g | r)^12 over the coset representatives r.                          *)
(* ------------------------------------------------------------------------- *)

let SL2Z_NORM_SUB_POW12 = prove
 (`!M k g A.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) g /\
        modular_form (12 * k) (group_carrier modular_group) A
        ==> modular_form
            (CARD (group_cosets modular_group (congruence_subgroup_1 M)) *
             (12 * k)) (group_carrier modular_group)
              (sl2z_norm (congruence_subgroup_1 M) (12 * k)
               (\z. A z - g z pow 12)) /\
            (!z. z IN upper_halfplane
                 ==> sl2z_norm (congruence_subgroup_1 M) (12 * k)
                     (\z. A z - g z pow 12) z =
                     cproduct
                         (group_cosets modular_group (congruence_subgroup_1 M))
                       (\x. A z -
                            modular_slash (&k)
                                (sl2z_coset_rep (congruence_subgroup_1 M) x) g
                                    z
                            pow 12))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SL2Z_NORM_MODULAR_FORM THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC MODULAR_FORM_SUB THEN
    ASM_SIMP_TAC[MODULAR_FORM_POW; ETA_AX] THEN
    UNDISCH_TAC `modular_form (12 * k) (group_carrier modular_group) A` THEN
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MODULAR_FORM_MULT_SUBSET) THEN
    REWRITE_TAC[GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[sl2z_norm] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`congruence_subgroup_1 M`; `x:mat2->bool`] SL2Z_COSET_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `modular_slash (&(12 * k)) (sl2z_coset_rep (congruence_subgroup_1 M) x)
       (\z. A z - g z pow 12) z =
    modular_slash (&(12 * k)) (sl2z_coset_rep (congruence_subgroup_1 M) x) A z
        -
    modular_slash (&(12 * k)) (sl2z_coset_rep (congruence_subgroup_1 M) x)
        (\z. g z pow 12) z`
  SUBST1_TAC THENL
   [REWRITE_TAC[SLASH_APPLY; COMPLEX_SUB_LDISTRIB]; ALL_TAC] THEN
  REWRITE_TAC[SLASH_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `modular_form (12 * k) (group_carrier modular_group) A` THEN
  REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The q-expansion of that norm has its coefficients in the subring of the   *)
(* algebraic integers up to powers of M, when the series of A at width M     *)
(* has: its series at width M is the product of the series of the factors.   *)
let SL2Z_NORM_SUB_POW12_SERIES = prove
 (`!M k g (pg:(1->num)->int) A AM.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) g /\
            is_integral_qexp g pg /\
        modular_form (12 * k) (group_carrier modular_group) A /\
        laurent_qsums (&M) AM A /\
        AM IN laurent_powser_over complex_ring (level_pow_integers M)
        ==> (!i. laurent_coeff complex_ring i
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1)
                        (sl2z_norm (congruence_subgroup_1 M) (12 * k)
                           (\z. A z - g z pow 12)) (m one))) IN
                 level_pow_integers M) /\
            laurent_qsums (&M)
             (ring_product (laurent_field complex_ring)
               (group_cosets modular_group (congruence_subgroup_1 M))
               (\x. ring_sub (laurent_field complex_ring) AM
                     (ring_pow (laurent_field complex_ring)
                       (laurent_embed complex_ring
                         (\m:1->num. qcoefficient (&M)
                            (modular_slash (&k)
                             (sl2z_coset_rep (congruence_subgroup_1 M) x) g)
                            (m one)))
                       12)))
             (sl2z_norm (congruence_subgroup_1 M) (12 * k)
              (\z. A z - g z pow 12))`,
  REPEAT GEN_TAC THEN INTRO_TAC "m0 mg qg ma qa ac" THEN
  MP_TAC(SPECL [`M:num`; `k:num`; `g:complex->complex`;
                `A:complex->complex`] SL2Z_NORM_SUB_POW12) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `N =
       sl2z_norm (congruence_subgroup_1 M) (12 * k)
           (\z:complex. A z - g z pow 12)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nf") (LABEL_TAC "np")) THEN
  ABBREV_TAC
   `PM =
       ring_product (laurent_field complex_ring)
           (group_cosets modular_group (congruence_subgroup_1 M))
          (\x. ring_sub (laurent_field complex_ring) AM
                (ring_pow (laurent_field complex_ring)
                  (laurent_embed complex_ring
                    (\m:1->num. qcoefficient (&M)
                       (modular_slash (&k)
                        (sl2z_coset_rep (congruence_subgroup_1 M) x) g)
                            (m one)))
                  12))` THEN
  SUBGOAL_THEN `laurent_qsums (&M) PM N` (LABEL_TAC "pq") THENL
   [EXPAND_TAC "PM" THEN MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
    EXISTS_TAC
     `\z. cproduct (group_cosets modular_group (congruence_subgroup_1 M))
            (\x. A z -
             modular_slash (&k) (sl2z_coset_rep (congruence_subgroup_1 M) x) g
                 z pow 12)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`&M:real`; `group_cosets modular_group (congruence_subgroup_1 M)`;
      `\x. ring_sub (laurent_field complex_ring) AM
            (ring_pow (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&M)
                   (modular_slash (&k)
                    (sl2z_coset_rep (congruence_subgroup_1 M) x) g) (m one)))
              12)`;
      `\(x:mat2->bool) (z:complex).
          A z -
              modular_slash (&k) (sl2z_coset_rep (congruence_subgroup_1 M) x) g
                  z pow 12`]
     LAURENT_QSUMS_RING_PRODUCT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
    X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_QSUMS_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC LAURENT_QSUMS_POW THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; ETA_AX] THEN
    MATCH_MP_TAC SLASH_GAMMA1_QSUMS THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SL2Z_COSET_REP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `PM IN laurent_powser_over complex_ring (level_pow_integers M)`
  (LABEL_TAC "pc") THENL
   [EXPAND_TAC "PM" THEN
    MP_TAC(ISPECL [`complex_ring`; `level_pow_integers M`]
      LAURENT_POWSER_OVER_SUBRING) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; LEVEL_POW_INTEGERS_SUBRING] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SLASH_GAMMA1_SERIES_INTEGRAL THEN
    EXISTS_TAC `pg:(1->num)->int` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SL2Z_COSET_REP];
    ALL_TAC] THEN
  ABBREV_TAC
   `S1 = laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (N:complex->complex) (m one))` THEN
  MP_TAC(ISPECL
         [`CARD (group_cosets modular_group (congruence_subgroup_1 M)) *
          (12 * k)`; `N:complex->complex`]
    LEVEL_ONE_FORM_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `laurent_qexpand complex_ring M S1 = PM` ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&M:real`; `N:complex->complex`] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; LAURENT_QSUMS_QEXPAND];
    ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`;
                 `S1:((1->num)->complex)#((1->num)->complex)->bool`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[laurent_qsums];
    DISCH_THEN(MP_TAC o SPEC `&M * i:int` o CONJUNCT2)] THEN
  ASM_SIMP_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL; INT_DIV_MUL;
               INT_OF_NUM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`complex_ring`; `level_pow_integers M`;
                 `PM:((1->num)->complex)#((1->num)->complex)->bool`]
    LAURENT_POWSER_OVER_COEFF) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; LEVEL_POW_INTEGERS_SUBRING] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of products, images of integer series, sums of series        *)
(* that represent functions.                                                 *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_MUL_VANISH = prove
 (`!(k:A ring) z w n.
        field k /\
        z IN ring_carrier (laurent_field k) /\
        w IN ring_carrier (laurent_field k) /\
        (!j. j < -- &n ==> laurent_coeff k j z = ring_0 k) /\
        (!j. j < -- &n ==> laurent_coeff k j w = ring_0 k)
        ==> !i. i < -- &(2 * n)
                ==> laurent_coeff k i (ring_mul (laurent_field k) z w) =
                    ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
    `w:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
   LAURENT_COEFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `{j:int | -- &n <= j /\ j <= i + &n} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    UNDISCH_TAC `i:int < -- &(2 * n)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    REWRITE_TAC[RING_SUM_CLAUSES]]);;

let INT_SERIES_C_IN_POWSER_OVER = prove
 (`!(k:A ring) R (p:(1->num)->int).
        R subring_of k ==> int_series_c k p IN laurent_powser_over k R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C; laurent_powser_over] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; INT_SERIES_C_IN_CARRIER] THEN
  ASM_SIMP_TAC[IN_SUBRING_INT]);;

let LAURENT_QSUMS_RING_SUM_NUMSEG = prove
 (`!h (S:num->((1->num)->complex)#((1->num)->complex)->bool) f n.
        (!i. i <= n ==> laurent_qsums h (S i) (f i))
        ==> laurent_qsums h
              (ring_sum (laurent_field complex_ring) (0..n) S)
              (\z. vsum (0..n) (\i. f i z))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(S:num->((1->num)->complex)#((1->num)->complex)->bool) 0 IN
      ring_carrier (laurent_field complex_ring)`
    ASSUME_TAC THENL [ASM_MESON_TAC[laurent_qsums]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; ETA_AX];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(S:num->((1->num)->complex)#((1->num)->complex)->bool) (SUC n) IN
      ring_carrier (laurent_field complex_ring)`
    ASSUME_TAC THENL [ASM_SMT_TAC[laurent_qsums; LE_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; LE_0] THEN
    MATCH_MP_TAC LAURENT_QSUMS_ADD THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[ETA_AX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]]);;

let INT_LT_NEG_NUM = prove
 (`!(j:int) n. j < -- &n ==> j < &0`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` INT_POS) THEN INT_ARITH_TAC);;

let RING_CANCEL3_LEMMA = prove
 (`!r (p:A) x y z w.
        p IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        z IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r x y = z /\ ring_mul r z w = ring_1 r
        ==> p = ring_mul r (ring_mul r (ring_mul r p x) y) w`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of a form of level one and weight 12 m with coefficients  *)
(* in a subring R of the complex numbers is P(j) Delta^m for a polynomial P  *)
(* of degree at most m with coefficients in R.                               *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_FORM_SERIES_POLY_JQ = prove
 (`!m (R:complex->bool) ff (pd:(1->num)->int).
        R subring_of complex_ring /\
        modular_form (12 * m) (group_carrier modular_group) ff /\
        is_integral_qexp modular_discriminant pd /\
        (!i. laurent_coeff complex_ring i
               (laurent_embed complex_ring
                  (\n:1->num. qcoefficient (&1) ff (n one))) IN R)
        ==> ?c. (!i. c i IN R) /\
                laurent_embed complex_ring
                  (\n:1->num. qcoefficient (&1) ff (n one)) =
                ring_mul (laurent_field complex_ring)
                  (ring_sum (laurent_field complex_ring) (0..m)
                     (\i. ring_mul (laurent_field complex_ring)
                            (laurent_const complex_ring (c i))
                            (ring_pow (laurent_field complex_ring)
                               (modular_jq complex_ring) i)))
                  (ring_pow (laurent_field complex_ring)
                     (int_series_c complex_ring pd) m) /\
                (!z. z IN upper_halfplane
                     ==> ff z =
                         vsum (0..m) (\i. c i * klein_j z pow i) *
                         modular_discriminant z pow m)`,
  REPEAT GEN_TAC THEN INTRO_TAC "rs mf qd co" THEN
  MP_TAC(SPECL
   [`m:num`; `\z:complex. (ff:complex->complex) z /
    modular_discriminant z pow m`]
   LEVEL_ONE_MODFUN_POLY_J) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`12 * m`; `group_carrier modular_group`;
      `\z:complex. (ff:complex->complex) z / modular_discriminant z pow m *
                   modular_discriminant z pow m`;
      `ff:complex->complex`] MODULAR_FORM_EQ) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[COMPLEX_DIV_RMUL; COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:num->complex` (MP_TAC o CONJUNCT2)) THEN
  ABBREV_TAC `c = \i. if i <= m then (c0:num->complex) i else Cx(&0)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ff z / modular_discriminant z pow m =
            vsum (0..m) (\i. (c:num->complex) i * klein_j z pow i)`
  (LABEL_TAC "fc") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN EXPAND_TAC "c" THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. m < j ==> (c:num->complex) j = Cx(&0)`
  (LABEL_TAC "cz") THENL
   [EXPAND_TAC "c" THEN SIMP_TAC[GSYM NOT_LT]; ALL_TAC] THEN
  EXISTS_TAC `c:num->complex` THEN
  GEN_REWRITE_TAC I [TAUT `p /\ q /\ r <=> r /\ p /\ q`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "fc" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `z IN upper_halfplane`))]) THEN
    SIMP_TAC[COMPLEX_DIV_RMUL; COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `S1 = laurent_embed complex_ring
          (\n:1->num. qcoefficient (&1) (ff:complex->complex) (n one))` THEN
  SUBGOAL_THEN `laurent_qsums (&1) S1 ff` (LABEL_TAC "s1") THENL
   [EXPAND_TAC "S1" THEN MATCH_MP_TAC LEVEL_ONE_FORM_QSUMS THEN
    EXISTS_TAC `12 * m` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qsums (&1) (int_series_c complex_ring pd)
      modular_discriminant`
  (LABEL_TAC "dq") THENL
   [MP_TAC(ISPECL [`12`; `modular_discriminant`] LEVEL_ONE_FORM_QSUMS) THEN
    SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM] THEN
    USE_THEN "qd" (fun th ->
      REWRITE_TAC[GSYM(REWRITE_RULE[modular_form_series]
        (MATCH_MP INT_SERIES_C_COMPLEX th))]);
    ALL_TAC] THEN
  ABBREV_TAC
   `PJ = ring_sum (laurent_field complex_ring) (0..m)
          (\i. ring_mul (laurent_field complex_ring)
                 (laurent_const complex_ring ((c:num->complex) i))
                 (ring_pow (laurent_field complex_ring)
                    (modular_jq complex_ring) i))` THEN
  SUBGOAL_THEN
   `laurent_qsums (&1) PJ (\z. vsum (0..m) (\i. c i * klein_j z pow i))`
  (LABEL_TAC "pj") THENL
   [EXPAND_TAC "PJ" THEN
    MP_TAC(ISPECL
     [`&1:real`;
      `\i. ring_mul (laurent_field complex_ring)
             (laurent_const complex_ring ((c:num->complex) i))
             (ring_pow (laurent_field complex_ring)
                (modular_jq complex_ring) i)`;
      `\(i:num) (z:complex). (c:num->complex) i * klein_j z pow i`; `m:num`]
     LAURENT_QSUMS_RING_SUM_NUMSEG) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN
    REWRITE_TAC[REAL_LT_01; LAURENT_QSUMS_CONST] THEN
    MATCH_MP_TAC LAURENT_QSUMS_POW THEN
    REWRITE_TAC[REAL_LT_01; ETA_AX; MODULAR_JQ_QSUMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `S1 = ring_mul (laurent_field complex_ring) PJ
          (ring_pow (laurent_field complex_ring)
             (int_series_c complex_ring pd) m)`
  (LABEL_TAC "eq") THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `ff:complex->complex`] THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
    EXISTS_TAC
     `\z. vsum (0..m) (\i. (c:num->complex) i * klein_j z pow i) *
          modular_discriminant z pow m` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      REMOVE_THEN "fc" (MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[COMPLEX_DIV_RMUL; COMPLEX_POW_EQ_0;
               MODULAR_DISCRIMINANT_NONZERO];
      MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[REAL_LT_01] THEN
      MATCH_MP_TAC LAURENT_QSUMS_POW THEN
      ASM_REWRITE_TAC[REAL_LT_01; ETA_AX]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`; `c:num->complex`; `m:num`]
    POLY_RING_OF_COEFFS) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ABBREV_TAC `p = \mon:1->num. (c:num->complex) (mon one)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`; `p:(1->num)->complex`]
    MODULAR_JQ_POLY_COEFF_SUBRING) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `laurent_field complex_ring`;
    `laurent_const complex_ring`; `\v:1. modular_jq complex_ring`;
    `p:(1->num)->complex`; `m:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
  ASM_SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; MODULAR_JQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `int_series_c complex_ring pd IN
    ring_carrier (laurent_field complex_ring) /\
    modular_jq complex_ring IN ring_carrier (laurent_field complex_ring) /\
    PJ IN ring_carrier (laurent_field complex_ring) /\
    S1 IN ring_carrier (laurent_field complex_ring) /\
    field (laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; MODULAR_JQ; FIELD_COMPLEX_RING;
             LAURENT_FIELD] THEN
    ASM_SMT_TAC[laurent_qsums];
    ALL_TAC] THEN
  ABBREV_TAC
   `e4m = \m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)` THEN
  SUBGOAL_THEN
   `coeff 0 (e4m:(1->num)->int) = &1 /\ is_integral_qexp (eisenstein_e 4) e4m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e4m" THEN
    REWRITE_TAC[COEFF; MODULAR_EISEN4_COEFF;
                IS_INTEGRAL_QEXP_EISNORM_4_EISEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `pd:(1->num)->int`; `e4m:(1->num)->int`]
    MODULAR_JQ_MUL_DELTA) THEN
  MP_TAC(ISPECL [`complex_ring`; `e4m:(1->num)->int`]
    INT_SERIES_C_MUL_INV_CONST_1) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ABBREV_TAC `E = int_series_c complex_ring e4m` THEN
  ABBREV_TAC
   `Ei = int_series_c complex_ring
          (ring_inv (powser_ring integer_ring (:1)) e4m)` THEN
  DISCH_THEN(LABEL_TAC "ei") THEN DISCH_THEN(LABEL_TAC "jd") THEN
  SUBGOAL_THEN
   `E IN ring_carrier (laurent_field complex_ring) /\
    Ei IN ring_carrier (laurent_field complex_ring) /\
    Ei IN laurent_powser_over complex_ring R`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E"; "Ei"] THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; FIELD_COMPLEX_RING;
                 INT_SERIES_C_IN_POWSER_OVER];
    ALL_TAC] THEN
  REMOVE_THEN "eq" (fun eq ->
    SUBGOAL_THEN
     `PJ = ring_mul (laurent_field complex_ring)
            (ring_mul (laurent_field complex_ring) S1
               (ring_pow (laurent_field complex_ring)
                  (modular_jq complex_ring) m))
            (ring_pow (laurent_field complex_ring) Ei (3 * m))`
    SUBST1_TAC THENL
     [SUBST1_TAC eq THEN MATCH_MP_TAC RING_CANCEL3_LEMMA THEN
      EXISTS_TAC `ring_pow (laurent_field complex_ring) E (3 * m)` THEN
      ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_POW] THEN
        SUBGOAL_THEN
         `ring_mul (laurent_field complex_ring)
            (int_series_c complex_ring pd) (modular_jq complex_ring) =
          ring_pow (laurent_field complex_ring) E 3`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[RING_MUL_SYM]; ASM_SIMP_TAC[RING_POW_POW]];
        ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `laurent_powser_over complex_ring R subring_of laurent_field complex_ring`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_POWSER_OVER_SUBRING; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `R:complex->bool`;
    `ring_pow (laurent_field complex_ring) Ei (3 * m)`]
   LAURENT_POWSER_OVER_COEFF) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; IN_SUBRING_POW] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < &0 ==> laurent_coeff complex_ring i S1 = ring_0 complex_ring`
  ASSUME_TAC THENL
   [EXPAND_TAC "S1" THEN
    SIMP_TAC[LAURENT_COEFF_EMBED; FIELD_COMPLEX_RING; LRW_POWSER1_CARRIER;
             COMPLEX_RING_CLAUSES; IN_UNIV;
             INT_ARITH `i:int < &0 ==> ~(&0 <= i)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j < -- &m
         ==> laurent_coeff complex_ring j S1 = ring_0 complex_ring) /\
    (!j. j < -- &(2 * m)
         ==> laurent_coeff complex_ring j
               (ring_pow (laurent_field complex_ring) Ei (3 * m)) =
             ring_0 complex_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `j:int` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP INT_LT_NEG_NUM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `S1:((1->num)->complex)#((1->num)->complex)->bool`;
    `ring_pow (laurent_field complex_ring) (modular_jq complex_ring) m`;
    `m:num`] LAURENT_COEFF_MUL_VANISH) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `R:complex->bool`;
    `S1:((1->num)->complex)#((1->num)->complex)->bool`;
    `ring_pow (laurent_field complex_ring) (modular_jq complex_ring) m`;
    `m:num`] LAURENT_COEFF_MUL_SUBRING) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_POW; MODULAR_JQ_POW_COEFF_LT;
               MODULAR_JQ_POW_COEFF_SUBRING] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LAURENT_COEFF_MUL_SUBRING THEN EXISTS_TAC `2 * m` THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_MUL; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* A form of level one and weight 12 m: its q-expansion is P(j) Delta^m for  *)
(* a complex polynomial P of degree at most m.                               *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ig_jint_saved_interface;;
type_invention_error := mg_ig_jint_saved_tie;;
