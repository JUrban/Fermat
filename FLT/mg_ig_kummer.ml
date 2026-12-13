(* ========================================================================= *)
(* The Hasse root and the Kummer theorems of the Igusa field.                *)
(*                                                                           *)
(* For a field kf of characteristic p, a level M and a form f of weight one  *)
(* on Gamma_1(M) with an integral q-expansion pf that is not 0 over kf, the  *)
(* Hasse root is a = 1 / pf in kf((t)) (hasse_root_fn kf pf) and the Igusa   *)
(* field is x1_function_field_c kf M with a adjoined. This file proves:      *)
(*  - a^2 lies in the field of the level M in characteristic 3               *)
(*    (KUMMER_GENERATOR_TWO_HASSE_ROOT_CHAR_THREE): a^2 = E6 / (f^2 E4),     *)
(*    and E4, E6 are 1 modulo 3;                                             *)
(*  - a^(p-1) lies in the field of the level M for p >= 5                    *)
(*    (KUMMER_GENERATOR_HASSE_ROOT): a^(p-1) = A^2 / (f^(p-1) A) for a form  *)
(*    A of weight p - 1 on Gamma_0(M) that is 1 modulo p;                    *)
(*  - the degree of the Igusa field over the field of the level M is p - 1   *)
(*    for p >= 5 (KUMMER_GENERATOR_HASSE_ROOT_AND_RELFINRANK);               *)
(*  - in characteristic 3 the Hasse root is not in the field of the level M  *)
(*    (HASSE_ROOT_NOT_IN_X1_CHAR_THREE).                                     *)
(*                                                                           *)
(* The degree. Over an algebraically closed kf, with b = a^(p-1), T =        *)
(* pf^12 / Delta, P the product of the j - s over the supersingular s other  *)
(* than 0 and 1728, and 12 m + 4 e4 + 6 e6 = p - 1, the theta identity       *)
(* theta(j)^(p-1) P^2 = j^(8m+2e4+4e6) (j - 1728)^(6m+2e4+2e6)               *)
(* (LAURENT_THETA_JQ_SS_PRODUCT) and theta(j)^6 = j^4 (j - 1728)^3 Delta     *)
(* give j^(4(p-1)) (j - 1728)^(3(p-1)) P^12 = b^12 T^(p-1) j^(..)            *)
(* (j - 1728)^(..), hence at every place of the field of the level M         *)
(*   4 e4 ord j + 6 e6 ord (j - 1728) + 12 ord P = 12 ord b + (p - 1) ord T  *)
(* (IGUSA_ORDER_RELATION_X1). At a place over a supersingular j-invariant    *)
(* s the order of j - s is the width 3, 2 or 1 of s and 12 divides ord T     *)
(* (the two theorems of FLT/mg_ig_x1ends.ml on the places of the level       *)
(* M), so ord b = 1 - (p - 1) t (HASSE_ROOT_POW_ORD). So b^d is no           *)
(* (p-1)-th power in the field for 0 < d < p - 1, over every field kf by     *)
(* the coefficient map into an algebraic closure                             *)
(* (HASSE_ROOT_POW_NOT_POWER), and the radical extension by a has degree     *)
(* p - 1 (RADICAL_DEGREE_OF_NOT_POWER: the norm of a would be a (p-1)-th     *)
(* root of b^d for the degree d).                                            *)
(*                                                                           *)
(* Characteristic 3. There E4 = 1 and j Delta = 1, so j = a^12 T; if a lay   *)
(* in the field of the level M, the order of j at a zero would be divisible  *)
(* by 12, while in a Galois model of the field it divides 6 (a theorem of    *)
(* FLT/mg_good_modelcards.ml).                                               *)
(*                                                                           *)
(* The general lemmas that this file uses on integer series, on the orders   *)
(* of x - c and on the field of the level M are those of                     *)
(* FLT/mg_ig_x1base.ml.                                                      *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ig_kummer_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_good_end.ml";;
type_invention_error := false;;
needs "FLT/mg_good_modelcards.ml";;
type_invention_error := false;;
needs "FLT/mg_ram_degree.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_genus.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1ends.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/ecautstab.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ffk_index.ml";;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_modpforms.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_tateorigin.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_thetass.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1base.ml";;
type_invention_error := mg_ig_kummer_saved_tie;;

let mg_ig_kummer_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* A power 1 / pf^n of the inverse of the image of a form f of weight one    *)
(* lies in the field of Gamma_1(M) as soon as there are forms g, h of        *)
(* weights n + w and w on Gamma_1(M) whose integral q-expansions have the    *)
(* image 1: it is the ratio g / (f^n h).                                     *)
let INV_INT_SERIES_POW_IN_QEXP_FIELD = prove
 (`!(kf:C ring) M f pf n w g pg h ph.
        field kf /\
        modular_form 1 (congruence_subgroup_1 M) f /\ is_integral_qexp f pf /\
        ~(int_series_c kf pf = ring_0 (laurent_field kf)) /\
        modular_form (n + w) (congruence_subgroup_1 M) g /\
            is_integral_qexp g pg /\
        int_series_c kf pg = ring_1 (laurent_field kf) /\
        modular_form w (congruence_subgroup_1 M) h /\ is_integral_qexp h ph /\
        int_series_c kf ph = ring_1 (laurent_field kf)
        ==> ring_pow (laurent_field kf)
              (ring_inv (laurent_field kf) (int_series_c kf pf)) n IN
            ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk mf qf nz mg qg xg mh qh xh" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `modular_form (n + w) (congruence_subgroup_1 M)
      (\z. (f:complex->complex) z pow n * h z) /\
    is_integral_qexp (\z. f z pow n * h z)
      (ring_mul (powser_ring integer_ring (:1))
         (ring_pow (powser_ring integer_ring (:1)) pf n) ph)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `1`; `f:complex->complex`;
                   `pf:(1->num)->int`; `n:num`] INT_FORM_POW_GAMMA1) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `n:num`; `w:num`; `\z:complex. (f:complex->complex) z pow n`;
      `h:complex->complex`;
      `ring_pow (powser_ring integer_ring (:1)) (pf:(1->num)->int) n`;
      `ph:(1->num)->int`] INT_FORM_PRODUCT_GAMMA1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `int_series_c (kf:C ring) pf IN ring_carrier(laurent_field kf)`
  (LABEL_TAC "xc") THENL
   [ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field kf)
      (ring_inv (laurent_field kf) (int_series_c (kf:C ring) pf)) n =
    ring_div (laurent_field kf) (int_series_c kf pg)
      (int_series_c kf
        (ring_mul (powser_ring integer_ring (:1))
           (ring_pow (powser_ring integer_ring (:1)) pf n) ph))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[INT_SERIES_C_PRODUCT; INT_SERIES_C_POW] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_POW; ring_div; RING_MUL_LID; RING_INV;
                 RING_INV_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_SUBSET_QEXP_FIELD THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`n + w`; `g:complex->complex`;
    `\z:complex. (f:complex->complex) z pow n * h z`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INT_SERIES_C_PRODUCT; INT_SERIES_C_POW] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_POW; FIELD_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The two theorems on the powers of the Hasse root.                         *)
(* ------------------------------------------------------------------------- *)

let KUMMER_GENERATOR_TWO_HASSE_ROOT_CHAR_THREE = prove
 (`!(kf:C ring) M f pf.
     field kf /\ ring_char kf = 3 /\ ~(M = 0) /\
     integral_weight_one_form kf M (f,pf)
     ==> is_kummer_generator (laurent_field kf) 2
           (x1_function_field_c kf M) (hasse_root_fn kf pf)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_weight_one_form; hasse_root_fn; is_kummer_generator;
              x1_function_field_c] THEN
  INTRO_TAC "fk ck m0 mf qf nz" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; INT_SERIES_C_IN_LAURENT_FIELD] THEN
  REWRITE_TAC[ARITH_RULE `0 < 2`] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
    `2`; `4`; `eisenstein_e 6`;
    `(\m. if m one = 0 then &1
          else --(&504 * &(divisor_sum 5 (m one)))):(1->num)->int`;
    `eisenstein_e 4`;
    `(\m. if m one = 0 then &1
          else &240 * &(divisor_sum 3 (m one))):(1->num)->int`]
   INV_INT_SERIES_POW_IN_QEXP_FIELD) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_6_SIGMA;
                  IS_INTEGRAL_QEXP_EISNORM_4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[EISNORM_MODULAR_FORM_GAMMA1; ARITH] THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_SERIES_C_EQ_1 THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_OF_INT_1; RING_OF_INT_EQ_0] THENL
   [REWRITE_TAC[INT_ARITH `--(&504 * x):int = &3 * (-- &168 * x)`];
    REWRITE_TAC[INT_ARITH `&240 * x:int = &3 * (&80 * x)`]] THEN
  CONV_TAC INTEGER_RULE);;

let KUMMER_GENERATOR_HASSE_ROOT = prove
 (`!p (kf:C ring) M f pf.
     prime p /\ 5 <= p /\ field kf /\ ring_char kf = p /\ ~(M = 0) /\
     integral_weight_one_form kf M (f,pf)
     ==> is_kummer_generator (laurent_field kf) (p - 1)
           (x1_function_field_c kf M) (hasse_root_fn kf pf)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_weight_one_form; hasse_root_fn; is_kummer_generator;
              x1_function_field_c] THEN
  INTRO_TAC "pp p5 fk ck m0 mf qf nz" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; INT_SERIES_C_IN_LAURENT_FIELD] THEN
  CONJ_TAC THENL [USE_THEN "p5" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `M:num`] MODULAR_FORM_GAMMA0_ZQEXP_CONG_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ha:complex->complex`
   (X_CHOOSE_THEN `b:num->int` (fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
       ["ma",0; "qa",1; "b0",2; "bn",3]))) THEN
  SUBGOAL_THEN
   `modular_form (p - 1) (congruence_subgroup_1 M) ha /\
    is_integral_qexp ha (\m:1->num. (b:num->int) (m one)) /\
    int_series_c (kf:C ring) (\m:1->num. (b:num->int) (m one)) =
    ring_1 (laurent_field kf)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MODULAR_FORM_ALT] THEN
      MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
      EXISTS_TAC `congruence_subgroup_0 M` THEN
      REWRITE_TAC[GAMMA1_SUBSET_GAMMA0; GSYM MODULAR_FORM_ALT] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IS_INTEGRAL_QEXP] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_SERIES_C_EQ_1 THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[GSYM RING_OF_INT_1; RING_OF_INT_EQ] THEN
        USE_THEN "b0" MP_TAC THEN CONV_TAC INTEGER_RULE;
        ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN
        USE_THEN "bn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT_NZ]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `p - 1`; `p - 1`; `ha:complex->complex`; `ha:complex->complex`;
    `(\m. (b:num->int) (m one)):(1->num)->int`;
    `(\m. (b:num->int) (m one)):(1->num)->int`]
   INT_FORM_PRODUCT_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
    `p - 1`; `p - 1`; `\z:complex. (ha:complex->complex) z * ha z`;
    `ring_mul (powser_ring integer_ring (:1))
       ((\m. (b:num->int) (m one)):(1->num)->int) (\m. b (m one))`;
    `ha:complex->complex`; `(\m. (b:num->int) (m one)):(1->num)->int`]
   INV_INT_SERIES_POW_IN_QEXP_FIELD) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INT_SERIES_C_PRODUCT; RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The degree of a radical extension l(a), a^n = f, is n when no power f^d   *)
(* with 0 < d < n is an n-th power in l (the norm of a is an n-th root of    *)
(* f^d for the degree d). For a prime n this is RADICAL_PRIME_DEGREE         *)
(* (FLT/curvekummer.ml), whose manner the proof follows.                     *)
(* ------------------------------------------------------------------------- *)

let RADICAL_DEGREE_OF_NOT_POWER = prove
 (`!l l' (j:B->C) n f a.
        field_extension (l,l') j /\ ~(n = 0) /\
        f IN ring_carrier l /\
        a IN ring_carrier l' /\ ring_pow l' a n = j f /\
        (!d c. 0 < d /\ d < n /\ c IN ring_carrier l
               ==> ~(ring_pow l c n = ring_pow l f d))
        ==> extension_degree
             (l,subfield_generated l' (a INSERT IMAGE j (ring_carrier l))) j =
            n`,
  REPEAT GEN_TAC THEN INTRO_TAC "ext n0 fc ac an np" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  USE_THEN "ext" (ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(j:B->C) f IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`; `f:B`] POLY_VAR_POW_SUB_CONST) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_extend (l,l') (j:B->C) (\v. a)
     (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l f)) =
    ring_0 l'`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_SUB; POLY_EXTEND_VARPOW; POLY_EXTEND_CONST;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST; RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (l,l') (j:B->C) a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_over] THEN
    EXISTS_TAC
     `poly_sub l (poly_pow l (poly_var l one) n) (poly_const l (f:B))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `a:C`;
                 `poly_sub l (poly_pow l (poly_var l one) n)
                             (poly_const l (f:B))`]
                MINIMAL_POLYNOMIAL_DEG_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `a:C`]
                SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `L0 = subfield_generated l' (a INSERT IMAGE (j:B->C) (ring_carrier l))`
  THEN
  ABBREV_TAC `m = minimal_polynomial (l,l') (j:B->C) a` THEN
  SUBGOAL_THEN `field_extension (l,L0) (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,L0) (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (algebra_norm (l,L0) (j:B->C) a) n =
    ring_pow l f (poly_deg l (m:(1->num)->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `L0:C ring`; `a:C`; `n:num`]
      ALGEBRA_NORM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_pow L0 a n = (j:B->C) f` SUBST1_TAC THENL
     [EXPAND_TAC "L0" THEN REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `L0:C ring`; `f:B`]
      ALGEBRA_TRACE_NORM_BASE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(poly_deg l (m:(1->num)->B) = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `L0:C ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  REMOVE_THEN "np" (MP_TAC o SPECL
   [`poly_deg l (m:(1->num)->B)`; `algebra_norm (l,L0) (j:B->C) a`]) THEN
  ASM_REWRITE_TAC[LT_NZ; ALGEBRA_TRACE_NORM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* theta(j) Delta = - E4^2 E6 and theta(j)^6 = j^4                           *)
(* (j - 1728)^3 Delta in k((t)) for every field k (over the rationals:       *)
(* LAURENT_THETA_JQ_POW6 of FLT/modcurve_thetaj.ml). The two proofs are      *)
(* those of the local lemmas inside LAURENT_THETA_JQ_SS_PRODUCT              *)
(* (FLT/modcurve_thetass.ml), made theorems.                                 *)
(* ------------------------------------------------------------------------- *)

let LAURENT_THETA_JQ_MUL_DELTA_FIELD =
  let gen3 = INTEGRAL_DOMAIN_RULE
   `!(r:B ring) j d tj td e4 te4 e6.
      integral_domain r /\ j IN ring_carrier r /\ d IN ring_carrier r /\
      tj IN ring_carrier r /\ td IN ring_carrier r /\ e4 IN ring_carrier r /\
      te4 IN ring_carrier r /\ e6 IN ring_carrier r /\
      ~(e4 = ring_0 r) /\
      ring_mul r j d = ring_pow r e4 3 /\
      ring_add r (ring_mul r j td) (ring_mul r d tj) =
      ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r e4 2) te4) /\
      ring_sub r (ring_mul r e4 td)
        (ring_mul r (ring_mul r (ring_of_num r 3) te4) d) = ring_mul r e6 d
      ==> ring_mul r tj d = ring_neg r (ring_mul r (ring_pow r e4 2) e6)` in
  let th3 = prove
   (`!(k:A ring) x.
       field k /\ x IN ring_carrier(laurent_field k)
       ==> laurent_theta k (ring_pow (laurent_field k) x 3) =
           ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
             (ring_mul (laurent_field k) (ring_pow (laurent_field k) x 2)
               (laurent_theta k x))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_RULE `!r x:B. x IN ring_carrier r
                   ==> ring_pow r x 3 = ring_mul r x (ring_mul r x x)`] THEN
    ASM_SIMP_TAC[LAURENT_THETA_MUL; RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!r x t:B. x IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_add r (ring_mul r x (ring_add r (ring_mul r x t)
                                                (ring_mul r x t)))
                       (ring_mul r (ring_mul r x x) t) =
            ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r x 2) t)`)
                THEN
    ASM_SIMP_TAC[LAURENT_THETA]) in
  prove
   (`!k:A ring.
       field k
       ==> ring_mul (laurent_field k) (laurent_theta k (modular_jq k))
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                 (poly_var integer_ring 0) modular_etaunit)) =
           ring_neg (laurent_field k)
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                 (ring_pow (powser_ring integer_ring {0:num}) modular_eisen4
                     2)
                 modular_eisen6))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
          MODULAR_EISEN46_DELTA_CARRIER]) THEN
    SUBGOAL_THEN
     `~(laurent_ofint k modular_eisen4 = ring_0(laurent_field (k:A ring)))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
      ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LRF_COEFF_0; INT_LE_REFL;
          NUM_OF_INT_OF_NUM] THEN
      REWRITE_TAC[modular_eisen4; COND_ID] THEN
      ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (modular_jq k)
        (laurent_ofint k
          (ring_mul (powser_ring integer_ring {0:num})
            (poly_var integer_ring 0) modular_etaunit)) =
      ring_pow (laurent_field (k:A ring)) (laurent_ofint k modular_eisen4) 3`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_C4_POW_3) THEN
      ASM_SIMP_TAC[MODULAR_TATELAURENT_C4; MODULAR_TATELAURENT_DISC] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (laurent_field k)
        (ring_mul (laurent_field k) (modular_jq k)
          (laurent_theta k (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit))))
        (ring_mul (laurent_field k)
          (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit))
          (laurent_theta k (modular_jq k))) =
      ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
        (ring_mul (laurent_field k)
          (ring_pow (laurent_field k) (laurent_ofint k modular_eisen4) 2)
          (laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o AP_TERM `laurent_theta (k:A ring)`) THEN
      SIMP_TAC[LAURENT_THETA_MUL; th3; MODULAR_JQ; LAURENT_OFINT_COEFF;
               ASSUME `field (k:A ring)`];
      ALL_TAC] THEN
    MATCH_MP_TAC gen3 THEN
    MAP_EVERY EXISTS_TAC
     [`modular_jq (k:A ring)`;
      `laurent_theta (k:A ring) (laurent_ofint k
         (ring_mul (powser_ring integer_ring {0:num})
           (poly_var integer_ring 0) modular_etaunit))`;
      `laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)`] THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN; MODULAR_JQ;
                 LAURENT_THETA; LAURENT_OFINT_COEFF;
                     LAURENT_E4_THETA_DELTA_SUB]);;

let LAURENT_THETA_JQ_POW6_FIELD =
  let gen5 = INTEGRAL_DOMAIN_RULE
   `!(r:B ring) j d tj e4 e6.
      integral_domain r /\ j IN ring_carrier r /\ d IN ring_carrier r /\
      tj IN ring_carrier r /\ e4 IN ring_carrier r /\ e6 IN ring_carrier r /\
      ~(e4 = ring_0 r) /\
      ring_mul r j d = ring_pow r e4 3 /\
      ring_mul r tj d = ring_neg r (ring_mul r (ring_pow r e4 2) e6) /\
      ring_sub r (ring_pow r e4 3) (ring_pow r e6 2) =
      ring_mul r (ring_of_num r 1728) d
      ==> ring_pow r tj 6 =
          ring_mul r (ring_mul r (ring_pow r j 4)
                       (ring_pow r (ring_sub r j (ring_of_num r 1728)) 3)) d`
                           in
  prove
   (`!k:A ring.
       field k
       ==> ring_pow (laurent_field k) (laurent_theta k (modular_jq k)) 6 =
           ring_mul (laurent_field k)
             (ring_mul (laurent_field k)
               (ring_pow (laurent_field k) (modular_jq k) 4)
               (ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) (modular_jq k)
                   (ring_of_num (laurent_field k) 1728)) 3))
             (laurent_ofint k (ring_mul (powser_ring integer_ring {0:num})
                 (poly_var integer_ring 0) modular_etaunit))`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC gen5 THEN
    MAP_EVERY EXISTS_TAC [`laurent_ofint (k:A ring) modular_eisen4`;
                          `laurent_ofint (k:A ring) modular_eisen6`] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_JQ_MUL_DELTA_OFINT) THEN
    MP_TAC(AP_TERM `laurent_ofint (k:A ring)` MODULAR_EISEN4_CUBE_SUB_SQ) THEN
    MP_TAC(SPEC `k:A ring` LAURENT_THETA_JQ_MUL_DELTA_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `d = (laurent_ofint (k:A ring) (ring_mul (powser_ring
        integer_ring {0:num})
                 (poly_var integer_ring 0) modular_etaunit))` THEN
    SUBGOAL_THEN `d IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC
        THENL
     [EXPAND_TAC "d" THEN
      ASM_SIMP_TAC[LAURENT_OFINT_COEFF; MODULAR_EISEN46_DELTA_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; MATCH_MP RING_HOMOMORPHISM_SUB th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_POW; RING_MUL;
      RING_OF_NUM; MODULAR_EISEN46_DELTA_CARRIER]) THEN
    REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN;
                 MODULAR_JQ; LAURENT_THETA; LAURENT_OFINT_COEFF]);;

(* ------------------------------------------------------------------------- *)
(* The identity behind the orders of the power b = (1 / x)^n of the Hasse    *)
(* root: in a field, from th^n pp^2 = jj^aa j1^cc (the theta identity with   *)
(* the supersingular product pp) and th^6 = jj^4 j1^3 dd (dd = Delta), with  *)
(* tt = x^12 / dd:                                                           *)
(*   jj^(4n) j1^(3n) pp^12 = b^12 tt^n jj^(6 aa) j1^(6 cc).                  *)
(* ------------------------------------------------------------------------- *)

let IGUSA_ORDER_IDENTITY_CORE = prove
 (`!f (a6:A) p12 g u d ix x12.
        field f /\ a6 IN ring_carrier f /\ p12 IN ring_carrier f /\
        g IN ring_carrier f /\ u IN ring_carrier f /\ d IN ring_carrier f /\
        ix IN ring_carrier f /\ x12 IN ring_carrier f /\
        ~(d = ring_0 f) /\
        ring_mul f a6 p12 = g /\ a6 = ring_mul f u d /\
        ring_mul f ix x12 = ring_1 f
        ==> ring_mul f u p12 =
            ring_mul f (ring_mul f ix (ring_mul f x12 (ring_inv f d))) g`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let IGUSA_ORDER_IDENTITY = prove
 (`!f (th:A) jj j1 pp dd x n aa cc.
        field f /\ th IN ring_carrier f /\ jj IN ring_carrier f /\
        j1 IN ring_carrier f /\ pp IN ring_carrier f /\
        dd IN ring_carrier f /\ x IN ring_carrier f /\
        ~(dd = ring_0 f) /\ ~(x = ring_0 f) /\
        ring_mul f (ring_pow f th n) (ring_pow f pp 2) =
        ring_mul f (ring_pow f jj aa) (ring_pow f j1 cc) /\
        ring_pow f th 6 =
        ring_mul f (ring_mul f (ring_pow f jj 4) (ring_pow f j1 3)) dd
        ==> ring_mul f
              (ring_mul f (ring_pow f jj (4 * n)) (ring_pow f j1 (3 * n)))
              (ring_pow f pp 12) =
            ring_mul f
              (ring_mul f (ring_pow f (ring_pow f (ring_inv f x) n) 12)
                          (ring_pow f (ring_div f (ring_pow f x 12) dd) n))
              (ring_mul f (ring_pow f jj (6 * aa))
                          (ring_pow f j1 (6 * cc)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fl tc jc j1c pc dc xc d0 x0 h1 h2" THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f (th:A) (6 * n)) (ring_pow f pp 12) =
    ring_mul f (ring_pow f jj (6 * aa)) (ring_pow f j1 (6 * cc))`
  (LABEL_TAC "i1") THENL
   [REMOVE_THEN "h1" (MP_TAC o AP_TERM `\z:A. ring_pow f z 6`) THEN
    REMOVE_THEN "h2" (K ALL_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW_POW; RING_POW] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ARITH_RULE `n * 6 = 6 * n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f (th:A) (6 * n) =
    ring_mul f
      (ring_mul f (ring_pow f jj (4 * n)) (ring_pow f j1 (3 * n)))
      (ring_pow f dd n)`
  (LABEL_TAC "i2") THENL
   [REMOVE_THEN "h2" (MP_TAC o AP_TERM `\z:A. ring_pow f z n`) THEN
    REMOVE_THEN "h1" (K ALL_TAC) THEN REMOVE_THEN "i1" (K ALL_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW_POW; RING_POW; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_inv f (ring_pow f (x:A) (12 * n)))
               (ring_pow f x (12 * n)) = ring_1 f`
  (LABEL_TAC "i3") THENL
   [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  REMOVE_THEN "h1" (K ALL_TAC) THEN REMOVE_THEN "h2" (K ALL_TAC) THEN
  REWRITE_TAC[ring_div] THEN
  USE_THEN "xc" (fun xc -> USE_THEN "dc" (fun dc -> USE_THEN "fl" (fun fl ->
    SIMP_TAC[RING_MUL_POW; RING_POW_POW; RING_POW_INV; RING_POW; RING_INV;
             RING_MUL; xc; dc; fl]))) THEN
  REWRITE_TAC[ARITH_RULE `n * 12 = 12 * n`] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_pow f (th:A) (6 * n)`; `ring_pow f (pp:A) 12`;
    `ring_mul f (ring_pow f (jj:A) (6 * aa)) (ring_pow f j1 (6 * cc))`;
    `ring_mul f (ring_pow f (jj:A) (4 * n)) (ring_pow f j1 (3 * n))`;
    `ring_pow f (dd:A) n`;
    `ring_inv f (ring_pow f (x:A) (12 * n))`;
    `ring_pow f (x:A) (12 * n)`] IGUSA_ORDER_IDENTITY_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; FIELD_POW_EQ_0] THEN
    USE_THEN "i2" ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* The orders at a place of the two sides of the identity.                   *)
let CURVE_ORD_IGUSA_ORDER_IDENTITY = prove
 (`!k l (h:A->B) w jj j1 pp bb tt n aa cc.
        curve_place (k,l) h w /\
        jj IN ring_carrier l /\ j1 IN ring_carrier l /\
        pp IN ring_carrier l /\ bb IN ring_carrier l /\
        tt IN ring_carrier l /\
        ~(jj = ring_0 l) /\ ~(j1 = ring_0 l) /\ ~(pp = ring_0 l) /\
        ~(bb = ring_0 l) /\ ~(tt = ring_0 l) /\
        ring_mul l
          (ring_mul l (ring_pow l jj (4 * n)) (ring_pow l j1 (3 * n)))
          (ring_pow l pp 12) =
        ring_mul l
          (ring_mul l (ring_pow l bb 12) (ring_pow l tt n))
          (ring_mul l (ring_pow l jj (6 * aa)) (ring_pow l j1 (6 * cc)))
        ==> &(4 * n) * curve_ord l w jj + &(3 * n) * curve_ord l w j1 +
            &12 * curve_ord l w pp =
            &12 * curve_ord l w bb + &n * curve_ord l w tt +
            &(6 * aa) * curve_ord l w jj + &(6 * cc) * curve_ord l w j1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN
    MP_TAC(AP_TERM `curve_ord (l:B ring) w` (last cs))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `(!y z:B. y IN ring_carrier l /\ ~(y = ring_0 l) /\
             z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> curve_ord l w (ring_mul l y z) =
                 curve_ord l w y + curve_ord l w z) /\
    (!(y:B) e. y IN ring_carrier l
               ==> curve_ord l w (ring_pow l y e) = &e * curve_ord l w y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_ORD_MUL; CURVE_ORD_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0] THEN
  INT_ARITH_TAC);;

(* The weights: p - 1 = 12 m + 4 e4 + 6 e6 for a prime p >= 5.               *)
let PRIME_PRED_WEIGHT_SPLIT = prove
 (`!p. prime p /\ 5 <= p
       ==> 12 * (p DIV 12) + 4 * (if p MOD 3 = 2 then 1 else 0) +
           6 * (if p MOD 4 = 3 then 1 else 0) = p - 1`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(2 divides p) /\ ~(3 divides p)` MP_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `12`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `q = p DIV 12` THEN ABBREV_TAC `r = p MOD 12` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  REWRITE_TAC[DIVIDES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `q * 12 + r = (q * 6) * 2 + r`; MOD_MULT_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(q * 6) * 2 + r = (q * 4) * 3 + r`;
              MOD_MULT_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(q * 4) * 3 + r = (q * 3) * 4 + r`;
              MOD_MULT_ADD] THEN
  REWRITE_TAC[ARITH_RULE `(q * 3) * 4 + r = q * 12 + r`] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `r < 12 ==> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
               r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* The identity in k((t)), k algebraically closed of characteristic p >= 5:  *)
(* IGUSA_ORDER_IDENTITY for th = theta(j), jj = j, j1 = j - 1728, pp = the   *)
(* product of the j - a over the supersingular a other than 0 and 1728       *)
(* (LAURENT_THETA_JQ_SS_PRODUCT), dd = the series of Delta, and any x.       *)
let IGUSA_ORDER_IDENTITY_LAURENT = prove
 (`!p (k:A ring) x.
        algebraically_closed_field k /\ prime p /\ 5 <= p /\
        ring_char k = p /\
        x IN ring_carrier (laurent_field k) /\
        ~(x = ring_0 (laurent_field k))
        ==> ring_mul (laurent_field k)
             (ring_mul (laurent_field k)
               (ring_pow (laurent_field k) (modular_jq k) (4 * (p - 1)))
               (ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) (modular_jq k)
                   (ring_of_num (laurent_field k) 1728)) (3 * (p - 1))))
             (ring_pow (laurent_field k)
               (ring_product (laurent_field k)
                 (ec_ssjset p k DIFF {ring_0 k, ring_of_num k 1728})
                 (\a. ring_sub (laurent_field k) (modular_jq k)
                        (laurent_const k a))) 12) =
            ring_mul (laurent_field k)
             (ring_mul (laurent_field k)
               (ring_pow (laurent_field k)
                 (ring_pow (laurent_field k)
                   (ring_inv (laurent_field k) x) (p - 1)) 12)
               (ring_pow (laurent_field k)
                 (ring_div (laurent_field k)
                   (ring_pow (laurent_field k) x 12)
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0:num})
                       (poly_var integer_ring 0) modular_etaunit)))
                 (p - 1)))
             (ring_mul (laurent_field k)
               (ring_pow (laurent_field k) (modular_jq k)
                 (6 * (8 * (p DIV 12) +
                       2 * (if p MOD 3 = 2 then 1 else 0) +
                       4 * (if p MOD 4 = 3 then 1 else 0))))
               (ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) (modular_jq k)
                   (ring_of_num (laurent_field k) 1728))
                 (6 * (6 * (p DIV 12) +
                       2 * (if p MOD 3 = 2 then 1 else 0) +
                       2 * (if p MOD 4 = 3 then 1 else 0)))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pp p5 ck xc x0" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jc" o CONJUNCT1) THEN
  MATCH_MP_TAC IGUSA_ORDER_IDENTITY THEN
  EXISTS_TAC `laurent_theta (k:A ring) (modular_jq k)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[LAURENT_THETA];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM];
    REWRITE_TAC[RING_PRODUCT];
    ASM_SIMP_TAC[LAURENT_OFINT_COEFF];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPEC `k:A ring` LAURENT_JQ_MUL_DELTA_OFINT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e4") (LABEL_TAC "jd")) THEN
    DISCH_TAC THEN REMOVE_THEN "jd" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0; LAURENT_OFINT_COEFF] THEN ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`p:num`; `k:A ring`; `p DIV 12`; `if p MOD 3 = 2 then 1 else 0`;
      `if p MOD 4 = 3 then 1 else 0`] LAURENT_THETA_JQ_SS_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_PRED_WEIGHT_SPLIT] THEN
      CONJ_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
      DISCH_THEN ACCEPT_TAC];
    ASM_SIMP_TAC[LAURENT_THETA_JQ_POW6_FIELD]]);;

(* The relation of the orders at any place of the field of the level M:      *)
(* with e4 = [p MOD 3 = 2], e6 = [p MOD 4 = 3], P the supersingular product, *)
(* b = 1 / x^(p-1) and T = x^12 / Delta for the image x of a form of weight  *)
(* one:  4 e4 ord j + 6 e6 ord (j - 1728) + 12 ord P = 12 ord b +            *)
(* (p - 1) ord T.                                                            *)
let IGUSA_ORDER_RELATION_X1 = prove
 (`!p (kf:C ring) M f pf w.
     prime p /\ 5 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\
     integral_weight_one_form kf M (f,pf) /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w
     ==> &(4 * (if p MOD 3 = 2 then 1 else 0)) *
         curve_ord (x1_function_field_c kf M) w (modular_jq kf) +
         &(6 * (if p MOD 4 = 3 then 1 else 0)) *
         curve_ord (x1_function_field_c kf M) w
           (ring_sub (laurent_field kf) (modular_jq kf)
              (ring_of_num (laurent_field kf) 1728)) +
         &12 *
         curve_ord (x1_function_field_c kf M) w
           (ring_product (laurent_field kf)
              (ec_ssjset p kf DIFF {ring_0 kf, ring_of_num kf 1728})
              (\a. ring_sub (laurent_field kf) (modular_jq kf)
                     (laurent_const kf a))) =
         &12 *
         curve_ord (x1_function_field_c kf M) w
           (ring_pow (laurent_field kf)
              (ring_inv (laurent_field kf) (int_series_c kf pf)) (p - 1)) +
         &(p - 1) *
         curve_ord (x1_function_field_c kf M) w
           (ring_div (laurent_field kf)
              (ring_pow (laurent_field kf) (int_series_c kf pf) 12)
              (laurent_ofint kf
                (ring_mul (powser_ring integer_ring {0:num})
                   (poly_var integer_ring 0) modular_etaunit)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_weight_one_form; GSYM CONJ_ASSOC] THEN
  INTRO_TAC "pp p5 ac ck m0 mf qf nz pl" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] KUMMER_GENERATOR_HASSE_ROOT) THEN
  ASM_REWRITE_TAC[integral_weight_one_form; is_kummer_generator;
                  hasse_root_fn] THEN
  INTRO_TAC "n0 ic i0 bK" THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] X1_FIELD_DIV_DELTA) THEN
  ASM_REWRITE_TAC[INT_SERIES_C_DELTA_OFINT] THEN
  DISCH_THEN(LABEL_TAC "tK") THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `int_series_c (kf:C ring) pf`]
    IGUSA_ORDER_IDENTITY_LAURENT) THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD] THEN
  ABBREV_TAC `x = int_series_c (kf:C ring) pf` THEN
  SUBGOAL_THEN
   `(x:((1->num)->C)#((1->num)->C)->bool) IN ring_carrier(laurent_field kf)`
  (LABEL_TAC "xc") THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC
   `dd = laurent_ofint (kf:C ring)
           (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit)` THEN
  SUBGOAL_THEN
   `(dd:((1->num)->C)#((1->num)->C)->bool) IN
    ring_carrier(laurent_field kf) /\ ~(dd = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN
    ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LAURENT_OFINT_DELTA_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (laurent_field kf) (modular_jq (kf:C ring))
      (ring_of_num (laurent_field kf) 1728) IN
    ring_carrier (x1_function_field_c kf M) /\
    ~(ring_sub (laurent_field kf) (modular_jq kf)
        (ring_of_num (laurent_field kf) 1728) = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:C ring`; `M:num`; `ring_of_num (kf:C ring) 1728`]
      X1_FIELD_SUB_CONST) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o CONJUNCT1)
    THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}) /\
    (!a. a IN ec_ssjset p kf DIFF {ring_0 kf, ring_of_num kf 1728}
         ==> a IN ring_carrier kf)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIFF THEN MATCH_MP_TAC FINITE_EC_SSJSET THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[IN_DIFF; ec_ssjset; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (laurent_field kf)
      (ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728})
      (\a. ring_sub (laurent_field kf) (modular_jq kf)
             (laurent_const kf a)) IN
    ring_carrier (x1_function_field_c kf M) /\
    ~(ring_product (laurent_field kf)
        (ec_ssjset p kf DIFF {ring_0 kf, ring_of_num kf 1728})
        (\a. ring_sub (laurent_field kf) (modular_jq kf)
               (laurent_const kf a)) = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`kf:C ring`; `M:num`;
        `ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}`;
        `\a. ring_sub (laurent_field kf) (modular_jq (kf:C ring))
               (laurent_const kf a)`] X1_FIELD_RING_PRODUCT) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[X1_FIELD_SUB_CONST];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_PRODUCT]];
      ASM_SIMP_TAC[FIELD_PRODUCT_EQ_0] THEN
      ASM_MESON_TAC[X1_FIELD_SUB_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow (laurent_field kf)
        (ring_inv (laurent_field kf)
           (x:((1->num)->C)#((1->num)->C)->bool)) (p - 1) =
      ring_0 (laurent_field kf)) /\
    ~(ring_div (laurent_field kf)
        (ring_pow (laurent_field kf) x 12) dd =
      ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0; FIELD_MUL_EQ_0; RING_POW; RING_INV;
                 FIELD_INV_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `j1 = ring_sub (laurent_field kf) (modular_jq (kf:C ring))
           (ring_of_num (laurent_field kf) 1728)` THEN
  ABBREV_TAC
   `pr = ring_product (laurent_field kf)
          (ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728})
          (\a. ring_sub (laurent_field kf) (modular_jq kf)
                 (laurent_const kf a))` THEN
  ABBREV_TAC
   `bb = ring_pow (laurent_field kf)
           (ring_inv (laurent_field kf)
              (x:((1->num)->C)#((1->num)->C)->bool)) (p - 1)` THEN
  ABBREV_TAC
   `tt = ring_div (laurent_field kf)
           (ring_pow (laurent_field kf)
              (x:((1->num)->C)#((1->num)->C)->bool) 12) dd` THEN
  DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `modular_jq (kf:C ring)`;
    `j1:((1->num)->C)#((1->num)->C)->bool`;
    `pr:((1->num)->C)#((1->num)->C)->bool`;
    `bb:((1->num)->C)#((1->num)->C)->bool`;
    `tt:((1->num)->C)#((1->num)->C)->bool`;
    `p - 1`;
    `8 * p DIV 12 + 2 * (if p MOD 3 = 2 then 1 else 0) +
     4 * (if p MOD 4 = 3 then 1 else 0)`;
    `6 * p DIV 12 + 2 * (if p MOD 3 = 2 then 1 else 0) +
     2 * (if p MOD 4 = 3 then 1 else 0)`] CURVE_ORD_IGUSA_ORDER_IDENTITY) THEN
  ASM_SIMP_TAC[X1_FIELD_OPS; MODULAR_JQ_NONZERO] THEN
  MP_TAC(SPEC `p:num` PRIME_PRED_WEIGHT_SPLIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The order of b = a^(p-1) at a place over a supersingular j-invariant is   *)
(* 1 modulo p - 1.                                                           *)
(* ------------------------------------------------------------------------- *)

let HASSE_ROOT_POW_ORD = prove
 (`!p (kf:C ring) M f pf.
     prime p /\ 5 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf)
     ==> ?w t. curve_place (kf,x1_function_field_c kf M)
                 (laurent_const kf) w /\
               curve_ord (x1_function_field_c kf M) w
                 (ring_pow (laurent_field kf) (hasse_root_fn kf pf) (p - 1)) =
               &1 - &(p - 1) * t`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp p5 ac ck m0 m5 pm wf" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  USE_THEN "wf" (STRIP_ASSUME_TAC o REWRITE_RULE[integral_weight_one_form])
  THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ch" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`] RING_OF_NUM_1728_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nz1728") THEN
  USE_THEN "nz1728" (LABEL_TAC "nz1728'" o GSYM) THEN
  MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jL" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`] EC_SSJSET_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:C` (LABEL_TAC "js")) THEN
  SUBGOAL_THEN `(j0:C) IN ring_carrier kf` (LABEL_TAC "j0c") THENL
   [USE_THEN "js" MP_TAC THEN SIMP_TAC[ec_ssjset; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`; `j0:C`]
   CURVE_PLACE_ZERO_EXISTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->C)#((1->num)->C)->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "pos"))) THEN
  EXISTS_TAC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN
  ASM_REWRITE_TAC[hasse_root_fn] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `modular_jq (kf:C ring)`; `j0:C`] CURVE_ORD_NONNEG_OF_SUB_CONST_POS) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_THEN(LABEL_TAC "nn") THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`; `j0:C`]
   ORD_SUB_CONST_EQ_JWIDTH_X1) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [USE_THEN "pos" MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "jw") THEN
  USE_THEN "pos" MP_TAC THEN USE_THEN "jw" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "jwp") THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
    `(\m. ring_mul (powser_ring integer_ring {0:num})
            (poly_var integer_ring 0) modular_etaunit
            (\i. if i = 0 then m one else 0)):(1->num)->int`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   TWELVE_DVD_ORD_OF_ORD_NONNEG_X1) THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT;
                  INT_SERIES_C_DELTA_OFINT] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                   `pf:(1->num)->int`] X1_FIELD_DIV_DELTA) THEN
    ASM_REWRITE_TAC[INT_SERIES_C_DELTA_OFINT];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` (LABEL_TAC "tw")) THEN
  EXISTS_TAC `t:int` THEN
  SUBGOAL_THEN
   `!b:C. b IN ring_carrier kf
          ==> curve_ord (x1_function_field_c kf M) w
                (ring_sub (laurent_field kf) (modular_jq kf)
                   (laurent_const kf b)) =
              if j0 = b then &(ec_jwidth kf j0) else &0`
  (LABEL_TAC "ob") THENL
   [X_GEN_TAC `b:C` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN USE_THEN "jw" ACCEPT_TAC;
      MP_TAC(ISPECL
       [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
        `laurent_const (kf:C ring)`;
        `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
        `modular_jq (kf:C ring)`; `j0:C`; `b:C`]
       CURVE_ORD_SUB_CONST_OTHER) THEN
      ASM_REWRITE_TAC[X1_FIELD_OPS] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x1_function_field_c kf M) w (modular_jq (kf:C ring)) =
    (if j0 = ring_0 kf then &(ec_jwidth kf j0) else &0) /\
    curve_ord (x1_function_field_c kf M) w
      (ring_sub (laurent_field kf) (modular_jq kf)
         (ring_of_num (laurent_field kf) 1728)) =
    (if j0 = ring_of_num kf 1728 then &(ec_jwidth kf j0) else &0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ob" (fun th ->
      MP_TAC(SPEC `ring_0 (kf:C ring)` th) THEN
      MP_TAC(SPEC `ring_of_num (kf:C ring) 1728` th)) THEN
    REWRITE_TAC[RING_0; RING_OF_NUM] THEN
    USE_THEN "ch" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}) /\
    ec_ssjset p kf DIFF {ring_0 kf, ring_of_num kf 1728} SUBSET
    ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIFF THEN MATCH_MP_TAC FINITE_EC_SSJSET THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[SUBSET; IN_DIFF; ec_ssjset; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x1_function_field_c kf M) w
      (ring_product (laurent_field kf)
         (ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728})
         (\b. ring_sub (laurent_field kf) (modular_jq kf)
                (laurent_const kf b))) =
    if j0 IN ec_ssjset p kf DIFF {ring_0 kf, ring_of_num kf 1728}
    then &(ec_jwidth kf j0) else &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`;
      `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
      `modular_jq (kf:C ring)`; `j0:C`] CURVE_ORD_PRODUCT_SUB_CONST) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `M:num`;
      `ec_ssjset p (kf:C ring) DIFF {ring_0 kf, ring_of_num kf 1728}`;
      `\b. ring_sub (laurent_field kf) (modular_jq (kf:C ring))
             (laurent_const kf b)`] X1_FIELD_RING_PRODUCT) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `a:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`kf:C ring`; `M:num`; `a:C`] X1_FIELD_SUB_CONST) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
   IGUSA_ORDER_RELATION_X1) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `j0:C = ring_0 kf` THENL
   [REMOVE_THEN "js" MP_TAC THEN ASM_SIMP_TAC[EC_SSJSET_ZERO] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[ec_jwidth; IN_DIFF; IN_INSERT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j0:C = ring_of_num kf 1728` THENL
   [REMOVE_THEN "js" MP_TAC THEN ASM_SIMP_TAC[EC_SSJSET_1728] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[ec_jwidth; IN_DIFF; IN_INSERT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[ec_jwidth; IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* b^d is not a (p-1)-th power in the field of the level M for 0 < d < p - 1 *)
(* (b = a^(p-1)): over an algebraically closed field by the order at a       *)
(* supersingular place, over any field by the coefficient map into an        *)
(* algebraic closure.                                                        *)
(* ------------------------------------------------------------------------- *)

let HASSE_ROOT_POW_NOT_POWER_ALGCLOSED = prove
 (`!p (kf:C ring) M f pf d c.
     prime p /\ 5 <= p /\ algebraically_closed_field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\ 0 < d /\ d < p - 1 /\
     c IN ring_carrier (x1_function_field_c kf M)
     ==> ~(ring_pow (laurent_field kf) c (p - 1) =
           ring_pow (laurent_field kf)
             (ring_pow (laurent_field kf) (hasse_root_fn kf pf) (p - 1)) d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp p5 ac ck m0 m5 pm wf d0 dn cK" THEN
  DISCH_THEN(LABEL_TAC "eq") THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] HASSE_ROOT_POW_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->C)#((1->num)->C)->bool)->bool`
   (X_CHOOSE_THEN `t:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "ob")))) THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] KUMMER_GENERATOR_HASSE_ROOT) THEN
  ASM_REWRITE_TAC[is_kummer_generator] THEN INTRO_TAC "n0 aL a0 bK" THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `c:((1->num)->C)#((1->num)->C)->bool`; `p - 1`] CURVE_ORD_POW) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `ring_pow (laurent_field kf) (hasse_root_fn (kf:C ring) pf) (p - 1)`;
    `d:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p - 1) divides d` MP_TAC THENL
   [REWRITE_TAC[num_divides; int_divides] THEN
    EXISTS_TAC
     `curve_ord (x1_function_field_c (kf:C ring) M) w c + &d * t` THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    USE_THEN "d0" MP_TAC THEN USE_THEN "dn" MP_TAC THEN ARITH_TAC]);;

let HASSE_ROOT_POW_NOT_POWER = prove
 (`!p (kf:C ring) M f pf d c.
     prime p /\ 5 <= p /\ field kf /\
     ring_char kf = p /\ ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf) /\ 0 < d /\ d < p - 1 /\
     c IN ring_carrier (x1_function_field_c kf M)
     ==> ~(ring_pow (laurent_field kf) c (p - 1) =
           ring_pow (laurent_field kf)
             (ring_pow (laurent_field kf) (hasse_root_fn kf pf) (p - 1)) d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp p5 fk ck m0 m5 pm wf d0 dn cK" THEN
  MP_TAC(ISPEC `kf:C ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`kc:(C#num) ring`; `em:C->C#num`] THEN
  REWRITE_TAC[algebraic_extension; field_extension] THEN STRIP_TAC THEN
  DISCH_THEN(LABEL_TAC "eq") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char (kc:(C#num) ring) = p` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`kf:C ring`; `kc:(C#num) ring`; `em:C->C#num`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cmh") THEN
  MP_TAC(ISPECL
         [`kf:C ring`; `kc:(C#num) ring`; `em:C->C#num`; `congruence_subgroup_1
          M`]
    QEXP_FIELD_COEFFMAP_HOM) THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_c] THEN
  DISCH_THEN(LABEL_TAC "cmK" o CONJUNCT2) THEN
  USE_THEN "wf" (STRIP_ASSUME_TAC o REWRITE_RULE[integral_weight_one_form])
  THEN
  SUBGOAL_THEN `integral_weight_one_form (kc:(C#num) ring) M (f,pf)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[integral_weight_one_form] THEN
    UNDISCH_TAC
     `~(int_series_c (kf:C ring) pf = ring_0 (laurent_field kf))` THEN
    ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] KUMMER_GENERATOR_HASSE_ROOT) THEN
  ASM_REWRITE_TAC[is_kummer_generator] THEN INTRO_TAC "n0 aL a0 bK" THEN
  SUBGOAL_THEN
   `laurent_coeffmap (kf:C ring,kc:(C#num) ring) em (hasse_root_fn kf pf) =
    hasse_root_fn kc pf`
  (LABEL_TAC "cma") THENL
   [REWRITE_TAC[hasse_root_fn] THEN
    MP_TAC(ISPECL
     [`laurent_field (kf:C ring)`; `laurent_field (kc:(C#num) ring)`;
      `laurent_coeffmap (kf:C ring,kc:(C#num) ring) em`]
     FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `int_series_c (kf:C ring) pf`) THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; LAURENT_COEFFMAP_INT_SERIES_C];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:((1->num)->C)#((1->num)->C)->bool) IN ring_carrier(laurent_field kf)`
  (LABEL_TAC "cL") THENL
   [MATCH_MP_TAC QEXP_FIELD_CARRIER_SUBSET THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN
    ASM_REWRITE_TAC[GSYM x1_function_field_c];
    ALL_TAC] THEN
  REMOVE_THEN "eq" (MP_TAC o AP_TERM
   `laurent_coeffmap (kf:C ring,kc:(C#num) ring) em`) THEN
  USE_THEN "cmh" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
  MP_TAC(ISPECL
   [`p:num`; `kc:(C#num) ring`; `M:num`; `f:complex->complex`;
    `pf:(1->num)->int`; `d:num`;
    `laurent_coeffmap (kf:C ring,kc:(C#num) ring) em c`]
   HASSE_ROOT_POW_NOT_POWER_ALGCLOSED) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the Igusa field over the field of the level M.              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_GENERATOR_HASSE_ROOT_AND_RELFINRANK = prove
 (`!p (kf:C ring) M f pf.
     prime p /\ 5 <= p /\ field kf /\ ring_char kf = p /\ ~(M = 0) /\
     5 <= M /\ ~(p divides M) /\
     integral_weight_one_form kf M (f,pf)
     ==> is_kummer_generator (laurent_field kf) (p - 1)
           (x1_function_field_c kf M) (hasse_root_fn kf pf) /\
         extension_degree
          (x1_function_field_c kf M,igusa_function_field_x1c kf M pf) I =
         p - 1`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp p5 fk ck m0 m5 pm wf" THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] KUMMER_GENERATOR_HASSE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "kg") THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "kg" (MP_TAC o REWRITE_RULE[is_kummer_generator]) THEN
  INTRO_TAC "n0 aL a0 bK" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  REWRITE_TAC[igusa_function_field_x1c] THEN
  MP_TAC(ISPECL
   [`x1_function_field_c (kf:C ring) M`; `laurent_field (kf:C ring)`;
    `I:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)`;
    `p - 1`;
    `ring_pow (laurent_field kf) (hasse_root_fn (kf:C ring) pf) (p - 1)`;
    `hasse_root_fn (kf:C ring) pf`] RADICAL_DEGREE_OF_NOT_POWER) THEN
  REWRITE_TAC[IMAGE_I; I_THM; X1_FIELD_OPS] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                  FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "n0" MP_TAC THEN ARITH_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`p:num`; `kf:C ring`; `M:num`; `f:complex->complex`;
        `pf:(1->num)->int`; `d:num`;
        `c:((1->num)->C)#((1->num)->C)->bool`] HASSE_ROOT_POW_NOT_POWER) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 3: the Hasse root is not in the field of the level M.      *)
(* There E4 = 1, so j Delta = 1 and j = a^12 T with T = x^12 / Delta; if a   *)
(* lay in the field, the order of j at a zero would be divisible by 12,      *)
(* against the Galois model in which it divides 6.                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_OFINT_EISEN4_CHAR_THREE = prove
 (`!k:A ring.
        field k /\ ring_char k = 3
        ==> laurent_ofint k modular_eisen4 = ring_1 (laurent_field k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(\m. modular_eisen4 (\i. if i = 0 then m one else 0)):(1->num)->int`]
   INT_SERIES_C_EQ_1) THEN
  REWRITE_TAC[INT_SERIES_C; laurent_ofint] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:1->num` THEN
  REWRITE_TAC[modular_eisen4] THEN SIMP_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_OF_INT_1; RING_OF_INT_EQ_0] THEN
  REWRITE_TAC[INT_ARITH `&240 * x:int = &3 * (&80 * x)`] THEN
  CONV_TAC INTEGER_RULE);;

let FIELD_EQ_MUL_DIV_OF_INVERSES = prove
 (`!f (j:A) d u uu.
        field f /\ j IN ring_carrier f /\ d IN ring_carrier f /\
        u IN ring_carrier f /\ uu IN ring_carrier f /\ ~(d = ring_0 f) /\
        ring_mul f j d = ring_1 f /\ ring_mul f u uu = ring_1 f
        ==> j = ring_mul f u (ring_div f uu d)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let INT_SIX_NOT_TWELVE_MUL = prove
 (`!y:int. ~(&6 = &12 * y)`,
  GEN_TAC THEN DISJ_CASES_TAC(INT_ARITH `y <= &0 \/ &1 <= y:int`) THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* In characteristic 3: j = (1 / x)^12 (x^12 / Delta) for every x <> 0.      *)
let MODULAR_JQ_CHAR_THREE = prove
 (`!(k:A ring) x.
        field k /\ ring_char k = 3 /\
        x IN ring_carrier (laurent_field k) /\
        ~(x = ring_0 (laurent_field k))
        ==> modular_jq k =
            ring_mul (laurent_field k)
              (ring_pow (laurent_field k) (ring_inv (laurent_field k) x) 12)
              (ring_div (laurent_field k) (ring_pow (laurent_field k) x 12)
                 (laurent_ofint k
                   (ring_mul (powser_ring integer_ring {0:num})
                      (poly_var integer_ring 0) modular_etaunit)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC FIELD_EQ_MUL_DIV_OF_INVERSES THEN
  ASM_SIMP_TAC[RING_POW; RING_INV; LAURENT_OFINT_COEFF;
               LAURENT_OFINT_DELTA_NONZERO] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` LAURENT_JQ_MUL_DELTA_OFINT) THEN
    ASM_SIMP_TAC[LAURENT_OFINT_EISEN4_CHAR_THREE; RING_POW_ONE];
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_LINV;
                 RING_POW_ONE]]);;

let HASSE_ROOT_NOT_IN_X1_CHAR_THREE =
  let tv = `v:(((1->num)->C)#((1->num)->C)->bool)->bool`
  and tkl = `kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring`
  and tio = `io:(((1->num)->C)#((1->num)->C)->bool)->
                (((1->num)->C)#((1->num)->C)->bool)#num`
  and tw = `w:((((1->num)->C)#((1->num)->C)->bool)#num)->bool` in
  prove
 (`!(kf:C ring) M f pf.
     algebraically_closed_field kf /\ ring_char kf = 3 /\
     ~(M = 0) /\ 5 <= M /\ ~(3 divides M) /\
     integral_weight_one_form kf M (f,pf)
     ==> ~(hasse_root_fn kf pf IN ring_carrier(x1_function_field_c kf M))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ck m0 m5 pm wf" THEN
  REWRITE_TAC[hasse_root_fn] THEN DISCH_THEN(LABEL_TAC "aK") THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  USE_THEN "wf" (STRIP_ASSUME_TAC o REWRITE_RULE[integral_weight_one_form])
  THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fK ext jK jtr fin" THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ch" o CONJUNCT1) THEN
  MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jL" o CONJUNCT1) THEN
  ABBREV_TAC `x = int_series_c (kf:C ring) pf` THEN
  SUBGOAL_THEN
   `(x:((1->num)->C)#((1->num)->C)->bool) IN ring_carrier(laurent_field kf)`
  (LABEL_TAC "xc") THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`; `f:complex->complex`;
                 `pf:(1->num)->int`] X1_FIELD_DIV_DELTA) THEN
  ASM_REWRITE_TAC[INT_SERIES_C_DELTA_OFINT] THEN
  DISCH_THEN(LABEL_TAC "tK") THEN
  ABBREV_TAC
   `dd = laurent_ofint (kf:C ring)
           (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit)` THEN
  SUBGOAL_THEN
   `(dd:((1->num)->C)#((1->num)->C)->bool) IN
    ring_carrier(laurent_field kf) /\ ~(dd = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN
    ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LAURENT_OFINT_DELTA_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `x:((1->num)->C)#((1->num)->C)->bool`]
    MODULAR_JQ_CHAR_THREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jat" o SYM) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`;
    `ring_0 (kf:C ring)`] CURVE_PLACE_ZERO_EXISTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS; RING_0] THEN
  USE_THEN "ch" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN tv
   (CONJUNCTS_THEN2 (LABEL_TAC "pv") (LABEL_TAC "posv"))) THEN
  SUBGOAL_THEN
   `?t. curve_ord (x1_function_field_c (kf:C ring) M) v
          (ring_div (laurent_field kf)
             (ring_pow (laurent_field kf) x 12) dd) = &12 * t`
  (X_CHOOSE_THEN `t:int` (LABEL_TAC "tw")) THENL
   [REWRITE_TAC[GSYM int_divides] THEN
    MP_TAC(ISPECL
     [`3`; `kf:C ring`; `M:num`; `f:complex->complex`; `pf:(1->num)->int`;
      `(\m. ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit
              (\i. if i = 0 then m one else 0)):(1->num)->int`;
      tv] TWELVE_DVD_ORD_OF_ORD_NONNEG_X1) THEN
    ASM_REWRITE_TAC[PRIME_3; IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT;
                    INT_SERIES_C_DELTA_OFINT] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "posv" MP_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x1_function_field_c kf M) v (modular_jq (kf:C ring)) =
    &12 * (curve_ord (x1_function_field_c kf M) v
             (ring_inv (laurent_field kf) x) + t)`
  (LABEL_TAC "oj") THENL
   [MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`; tv;
      `ring_pow (laurent_field kf)
         (ring_inv (laurent_field kf)
            (x:((1->num)->C)#((1->num)->C)->bool)) 12`;
      `ring_div (laurent_field kf)
         (ring_pow (laurent_field kf)
            (x:((1->num)->C)#((1->num)->C)->bool) 12) dd`]
     CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`; tv;
      `ring_inv (laurent_field kf)
         (x:((1->num)->C)#((1->num)->C)->bool)`; `12`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL
     [`x1_function_field_c (kf:C ring) M`;
      `ring_inv (laurent_field kf)
         (x:((1->num)->C)#((1->num)->C)->bool)`; `12`] RING_POW) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[FIELD_POW_EQ_0; FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_POW;
                   RING_INV];
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{1}`; `kf:C ring`]
    EXISTS_GALOIS_ORD_DVD_SIX_QEXP_FIELD_GAMMAH_OF_CHAR_THREE) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL;
                  GSYM x1_function_field_c] THEN
  DISCH_THEN(X_CHOOSE_THEN tkl (X_CHOOSE_THEN tio (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["fkl",0; "ioh",1; "fin2",2; "gal",3; "six",4]))) THEN
  SUBGOAL_THEN
   `field_extension
     (x1_function_field_c (kf:C ring) M,
      kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring)
     (io:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)#num)`
  (LABEL_TAC "eio") THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (kf:C ring,kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring)
     ((io:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)#num) o laurent_const kf)`
  (LABEL_TAC "ekl") THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN
    EXISTS_TAC `x1_function_field_c (kf:C ring) M` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; `(io:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)#num) o
     laurent_const (kf:C ring)`;
    `modular_jq (kf:C ring)`; `(io:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)#num)
     (modular_jq (kf:C ring))`; tio]
   CURVE_GALOIS_EMBEDDING_FACTS) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "fio" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; tio; tv] CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN tw
   (CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "wv"))) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (x1_function_field_c (kf:C ring) M)
        ==> ((io:(((1->num)->C)#((1->num)->C)->bool)->
                 (((1->num)->C)#((1->num)->C)->bool)#num) y IN w <=>
             y IN v)`
  (LABEL_TAC "ywv") THENL
   [USE_THEN "wv" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; tio; tv; tw]
   CURVE_RAMIFICATION_INDEX_POS) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`; tkl;
    `laurent_const (kf:C ring)`; tio; tv; tw; `modular_jq (kf:C ring)`]
   CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated (x1_function_field_c (kf:C ring) M) v,
          subring_generated
            (kl:((((1->num)->C)#((1->num)->C)->bool)#num) ring) w)
         (io:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->C)#((1->num)->C)->bool)#num)
         {y | y IN w /\ (y = ring_0 kl \/ ~(ring_inv kl y IN w))}` THEN
  DISCH_THEN(LABEL_TAC "ow") THEN DISCH_THEN(LABEL_TAC "epos") THEN
  REMOVE_THEN "six" (MP_TAC o SPEC tw) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
    REMOVE_THEN "posv" MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[int_divides; NOT_EXISTS_THM] THEN X_GEN_TAC `z:int` THEN
    MP_TAC(SPEC
     `&e * (curve_ord (x1_function_field_c (kf:C ring) M) v
              (ring_inv (laurent_field kf) x) + t) * z`
     INT_SIX_NOT_TWELVE_MUL) THEN
    INT_ARITH_TAC]);;

the_interface := mg_ig_kummer_saved_interface;;
type_invention_error := mg_ig_kummer_saved_tie;;
