(* ========================================================================= *)
(* Gamma_0(M) acting on the q-expansion function field of Gamma_H(M) over    *)
(* the integers modulo a prime l that does not divide M.                     *)
(*                                                                           *)
(* For gm in Gamma_0(M) and a form f on Gamma_H(M) with integral             *)
(* q-expansion some M^n f|gm has an integral q-expansion again, and one of   *)
(* the two expansions vanishes modulo l if and only if the other does        *)
(* (DIAMOND_SLASH_REDUCTION_ZERO, _IFF, over every field in which M is       *)
(* invertible). So the ratio of the reductions of M^n f|gm and M^n g|gm      *)
(* depends only on the ratio of the reductions of f and g: the relation      *)
(* diamond_pull k M H gm x y ("y is the pull of x by gm") is the graph of a  *)
(* field homomorphism on the ratios of integral forms, compatible with       *)
(* products of matrices. Over Z/l every element of the field is such a       *)
(* ratio, and rho gm = the pull by the inverse of gm is the action.          *)
(*                                                                           *)
(*   INTEGRAL_QEXP_CMUL_EQ   integral q-expansions of proportional forms.    *)
(*   DIAMOND_SLASH_REDUCTION_ZERO, DIAMOND_SLASH_REDUCTION_ZERO_IFF          *)
(*   DIAMOND_SLASH_INTEGRAL   all high powers of M make f|gm integral.       *)
(*   diamond_pull, DIAMOND_PULL_REP, DIAMOND_PULL_EXISTS, DIAMOND_PULL_MEM,  *)
(*   DIAMOND_PULL_ZERO, DIAMOND_PULL_SUB, DIAMOND_PULL_UNIQUE,               *)
(*   DIAMOND_PULL_MUL, DIAMOND_PULL_CONST, DIAMOND_PULL_REFL,                *)
(*   DIAMOND_PULL_COMPOSE, DIAMOND_PULL_FUNCTION   the pull and its laws.    *)
(*   DIAMOND_RATIOS_CLOSED, QEXP_FIELD_ZMOD_CARRIER   the ratios are closed  *)
(*       under the field operations; over Z/l the field is the set of the    *)
(*       ratios.                                                             *)
(*   QEXP_FIELD_ZMOD_DIAMOND_ACTION   the action over Z/l.                   *)
(*   EXISTS_MONOIDHOM_GAMMA0_ALGEQUIV_QEXP_FIELD_ZMOD   the main statement.  *)
(* ========================================================================= *)

let mg_dia_modl_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_dia_sep.ml";;
prioritize_int();; prioritize_real();;
prioritize_num();; prioritize_complex();;
needs "FLT/mg_qexp_cusps.ml";;
prioritize_int();; prioritize_real();;
prioritize_num();; prioritize_complex();;
needs "FLT/mg_ffk_x0full.ml";;
type_invention_error := true;;

let mg_dia_modl_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* A variant of prove without its test on the hypotheses of the result (the  *)
(* theorems that are proved with it have none).                              *)

let mg_dia_modl_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_dia_modl_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* If integer multiples a u and b v of two functions with integral           *)
(* q-expansions p and q agree on the upper half plane then a p = b q.        *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_QEXP_CMUL_EQ = prove
 (`!u v (p:(1->num)->int) (q:(1->num)->int) a b.
      qexp1 u /\ qexp1 v /\ is_integral_qexp u p /\ is_integral_qexp v q /\
      (!z. z IN upper_halfplane
       ==> Cx(real_of_int a) * u z = Cx(real_of_int b) * v z)
      ==> !m. a * p m = b * q m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`; `\z:complex. Cx(real_of_int a) * (u:complex->complex) z`;
    `\z:complex. Cx(real_of_int b) * (v:complex->complex) z`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(m:1->num) one`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\i:1. (m:1->num) one) = m` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ; int_eq; int_mul_th]);;

(* ------------------------------------------------------------------------- *)
(* The reduction lemma: if the integral q-expansion p of a form f on         *)
(* Gamma_H(M) vanishes in k then so does the integral q-expansion p1 of      *)
(* M^n f|gm, gm in Gamma_0(M), when M is invertible in k. In characteristic  *)
(* 0 the form is 0; in characteristic l the form f/l has the integral        *)
(* q-expansion p/l, some M^a (f/l)|gm is integral, and M^a p1 is l M^n times *)
(* its q-expansion.                                                          *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_SLASH_REDUCTION_ZERO = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm w f (p:(1->num)->int) n f1
    (p1:(1->num)->int).
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     modular_form w (gammaH M H) f /\ is_integral_qexp f p /\
     is_integral_qexp f1 p1 /\
     (!z. z IN upper_halfplane
      ==> f1 z = Cx(&M) pow n * modular_slash (&w) gm f z) /\
     int_series_c k p = ring_0 (laurent_field k)
     ==> int_series_c k p1 = ring_0 (laurent_field k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  SUBGOAL_THEN `!v u. modular_form v (gammaH M H) u ==> qexp1 u`
  (LABEL_TAC "q1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`v:num`; `gammaH M H`] THEN
    ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form w (gammaH M H) (modular_slash (&w) gm f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (f:complex->complex) /\
       qexp1 (modular_slash (&w) gm (f:complex->complex))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f1:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_UHP_TRANSFER THEN
    EXISTS_TAC `\z. Cx(&M) pow n *
        modular_slash (&w) gm (f:complex->complex) z` THEN
    ASM_SIMP_TAC[QEXP1_CMUL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> fractional_linear gm z IN upper_halfplane` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (gm:mat2) = &1` SUBST1_TAC THENL
     [ASM_MESON_TAC[SL2Z_DET; GAMMA0_IN_SL2Z]; INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char (k:A ring) = 0` THENL
   [UNDISCH_TAC `int_series_c (k:A ring) p = ring_0 (laurent_field k)` THEN
    ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_EQ_0_CHAR_0] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(p:(1->num)->int) = ring_0 (powser_ring integer_ring (:1))`
    SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[POWSER_RING_CLAUSES; INTEGER_RING; poly_0; poly_const;
                      COND_ID; FUN_EQ_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IS_INTEGRAL_QEXP_EQ_ZERO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `qcoefficient (&1) (f1:complex->complex) = \j. Cx(&0)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z:complex. Cx(&0))` THEN CONJ_TAC
      THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[SLASH_APPLY; COMPLEX_MUL_RZERO];
        SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID]];
      ALL_TAC] THEN
    X_GEN_TAC `m:1->num` THEN
    UNDISCH_TAC `is_integral_qexp (f1:complex->complex) p1` THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    DISCH_THEN(MP_TAC o SPEC `(m:1->num) one`) THEN
    SUBGOAL_THEN `(\i:1. (m:1->num) one) = m` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
    REWRITE_TAC[CX_INJ; int_eq; int_of_num_th] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `l = ring_char (k:A ring)` THEN
  SUBGOAL_THEN `prime l /\ ~(l divides M)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
      UNDISCH_TAC `~(ring_of_num (k:A ring) M = ring_0 k)` THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?p':(1->num)->int. !m. (p:(1->num)->int) m = &l * p' m`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM int_divides] THEN
    UNDISCH_TAC `int_series_c (k:A ring) p = ring_0 (laurent_field k)` THEN
    ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w (gammaH M H) (\z. inv(Cx(&l)) * (f:complex->complex) z) /\
    is_integral_qexp (\z. inv(Cx(&l)) * (f:complex->complex) z) p'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORM_CMUL] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1] THEN
    UNDISCH_TAC `is_integral_qexp (f:complex->complex) p` THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    X_GEN_TAC `j:num` THEN UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN
    SPEC_TAC(`Cx(real_of_int((p':(1->num)->int) (\i:1. j)))`,`c:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `w:num`; `\z. inv(Cx(&l)) * (f:complex->complex) z`;
    `p':(1->num)->int`; `gm:mat2`]
   EXISTS_INTEGRAL_QEXP_LEVEL_POW_SMUL_SLASH_OF_MEM_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_IMP_GAMMA1 THEN
    EXISTS_TAC `H:num->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SLASH_CMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `f2:complex->complex`
   (X_CHOOSE_THEN `p2:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`f1:complex->complex`; `f2:complex->complex`; `p1:(1->num)->int`;
    `p2:(1->num)->int`; `(&M:int) pow a`; `(&l:int) * &M pow n`]
   INTEGRAL_QEXP_CMUL_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 M`] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[int_mul_th; int_pow_th; int_of_num_th; CX_MUL; CX_POW] THEN
    UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN
    SPEC_TAC(`modular_slash (&w) gm (f:complex->complex) z`,`s:complex`) THEN
    SPEC_TAC(`Cx(&M) pow a`,`x:complex`) THEN
    SPEC_TAC(`Cx(&M) pow n`,`y:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_TAC] THEN
  ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_EQ_0] THEN
  X_GEN_TAC `m:1->num` THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!l x y:int. coprime(l,x) /\ l divides x * y ==> l divides y`) THEN
  EXISTS_TAC `(&M:int) pow a` THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_POW; GSYM num_coprime; COPRIME_REXP] THEN
    ASM_SMT_TAC[PRIME_COPRIME_EQ];
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE]);;

(* The two reductions vanish together: the converse by the inverse matrix,   *)
(* which takes M^n f|gm back to M^n f.                                       *)

let DIAMOND_SLASH_REDUCTION_ZERO_IFF = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm w f (p:(1->num)->int) n f1
    (p1:(1->num)->int).
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     modular_form w (gammaH M H) f /\ is_integral_qexp f p /\
     modular_form w (gammaH M H) f1 /\ is_integral_qexp f1 p1 /\
     (!z. z IN upper_halfplane
      ==> f1 z = Cx(&M) pow n * modular_slash (&w) gm f z)
     ==> (int_series_c k p1 = ring_0 (laurent_field k) <=>
          int_series_c k p = ring_0 (laurent_field k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (f:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN `gm IN group_carrier modular_group /\
      mat2_adj gm IN congruence_subgroup_0 M` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_IN_SL2Z; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                  SUBGROUP_SL2Z];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `mat2_adj gm`; `w:num`;
      `f1:complex->complex`; `p1:(1->num)->int`; `0`;
      `\z. Cx(real_of_int(&M pow n)) * (f:complex->complex) z`;
      `\m:1->num. &M pow n * (p:(1->num)->int) m`]
     DIAMOND_SLASH_REDUCTION_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IS_INTEGRAL_QEXP_INT_CMUL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; int_pow_th; int_of_num_th;
                  CX_POW] THEN
      TRANS_TAC EQ_TRANS
       `modular_slash (&w) (mat2_adj gm)
           (\z. Cx(&M) pow n * modular_slash (&w) gm (f:complex->complex) z) z`
           THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SLASH_CMUL; ETA_AX] THEN ASM_SIMP_TAC[SLASH_SLASH_ADJ];
        MATCH_MP_TAC SLASH_UHP_EQ THEN
        ASM_SIMP_TAC[MAT2_DET_ADJ; SL2Z_DET] THEN
        CONV_TAC INT_REDUCE_CONV];
      ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_MUL; RING_OF_INT_POW;
                   RING_OF_INT_OF_NUM; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
                   RING_OF_INT; RING_OF_NUM; RING_POW]];
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`; `w:num`;
      `f:complex->complex`; `p:(1->num)->int`; `n:num`;
      `f1:complex->complex`; `p1:(1->num)->int`]
     DIAMOND_SLASH_REDUCTION_ZERO) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integral q-expansions depend on the function on the upper half plane      *)
(* only; all large powers of M make f|gm integral.                           *)
(* ------------------------------------------------------------------------- *)

let IS_INTEGRAL_QEXP_UHP_EQ = prove
 (`!u v (p:(1->num)->int).
      (!z. z IN upper_halfplane ==> u z = v z) /\ is_integral_qexp u p
      ==> is_integral_qexp v p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IS_INTEGRAL_QEXP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&1:real`; `u:complex->complex`; `v:complex->complex`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let DIAMOND_SLASH_INTEGRAL = mg_dia_modl_prove
 (`!M (H:num->bool) gm w f (p:(1->num)->int).
     ~(M = 0) /\ zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     modular_form w (gammaH M H) f /\ is_integral_qexp f p
     ==> ?a. !n. a <= n
                 ==> modular_form w (gammaH M H)
                       (\z. Cx(&M) pow n * modular_slash (&w) gm f z) /\
                     ?p1:(1->num)->int.
                       is_integral_qexp
                         (\z. Cx(&M) pow n * modular_slash (&w) gm f z) p1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`M:num`; `w:num`; `f:complex->complex`; `p:(1->num)->int`; `gm:mat2`]
   EXISTS_INTEGRAL_QEXP_LEVEL_POW_SMUL_SLASH_OF_MEM_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_IMP_GAMMA1 THEN
    EXISTS_TAC `H:num->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `fa:complex->complex`
   (X_CHOOSE_THEN `pa:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `a:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?b. n = a + b` (X_CHOOSE_THEN `b:num` SUBST1_TAC) THENL
   [EXISTS_TAC `n - a:num` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\m:1->num. &M pow b * (pa:(1->num)->int) m` THEN
  MATCH_MP_TAC IS_INTEGRAL_QEXP_UHP_EQ THEN
  EXISTS_TAC `\z. Cx(real_of_int(&M pow b)) * (fa:complex->complex) z` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[int_pow_th; int_of_num_th; CX_POW; COMPLEX_POW_ADD] THEN
    SPEC_TAC(`modular_slash (&w) gm (f:complex->complex) z`,`s:complex`) THEN
    SPEC_TAC(`Cx(&M) pow a`,`x:complex`) THEN
    SPEC_TAC(`Cx(&M) pow b`,`y:complex`) THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC IS_INTEGRAL_QEXP_INT_CMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 M`] THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION]]);;

(* ------------------------------------------------------------------------- *)
(* The pull relation: x is the ratio of the reductions of two forms f, f'    *)
(* of one weight on Gamma_H(M) with integral q-expansions, and y the ratio   *)
(* of the reductions of M^n f|gm and M^n f'|gm.                              *)
(* ------------------------------------------------------------------------- *)

let diamond_pull = new_definition
 `diamond_pull (k:A ring) M (H:num->bool) gm x y <=>
    ?w f f' f1 g1 (pf:(1->num)->int) (pg:(1->num)->int)
       (pf1:(1->num)->int) (pg1:(1->num)->int) n.
       modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) f' /\
       modular_form w (gammaH M H) f1 /\ modular_form w (gammaH M H) g1 /\
       is_integral_qexp f pf /\ is_integral_qexp f' pg /\
       is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
       (!z. z IN upper_halfplane
        ==> f1 z = Cx(&M) pow n * modular_slash (&w) gm f z) /\
       (!z. z IN upper_halfplane
        ==> g1 z = Cx(&M) pow n * modular_slash (&w) gm f' z) /\
       ~(int_series_c k pg = ring_0 (laurent_field k)) /\
       ~(int_series_c k pg1 = ring_0 (laurent_field k)) /\
       x = ring_div (laurent_field k) (int_series_c k pf)
                    (int_series_c k pg) /\
       y = ring_div (laurent_field k) (int_series_c k pf1)
                    (int_series_c k pg1)`;;

(* Every representation of x has a pull: with a common exponent n both       *)
(* M^n f|gm and M^n f'|gm are integral, and the second does not vanish in k. *)

let DIAMOND_PULL_REP = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm w f f' (pf:(1->num)->int)
    (pg:(1->num)->int).
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) f' /\
     is_integral_qexp f pf /\ is_integral_qexp f' pg /\
     ~(int_series_c k pg = ring_0 (laurent_field k))
     ==> ?f1 g1 (pf1:(1->num)->int) (pg1:(1->num)->int) n.
            modular_form w (gammaH M H) f1 /\
            modular_form w (gammaH M H) g1 /\
            is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
            (!z. z IN upper_halfplane
             ==> f1 z = Cx(&M) pow n * modular_slash (&w) gm f z) /\
            (!z. z IN upper_halfplane
             ==> g1 z = Cx(&M) pow n * modular_slash (&w) gm f' z) /\
            ~(int_series_c k pg1 = ring_0 (laurent_field k)) /\
            diamond_pull k M H gm
              (ring_div (laurent_field k) (int_series_c k pf)
                        (int_series_c k pg))
              (ring_div (laurent_field k) (int_series_c k pf1)
                        (int_series_c k pg1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`M:num`; `H:num->bool`; `gm:mat2`; `w:num`; `f:complex->complex`;
    `pf:(1->num)->int`] DIAMOND_SLASH_INTEGRAL) THEN
  MP_TAC(SPECL
   [`M:num`; `H:num->bool`; `gm:mat2`; `w:num`; `f':complex->complex`;
    `pg:(1->num)->int`] DIAMOND_SLASH_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (LABEL_TAC "B")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (LABEL_TAC "A")) THEN
  REMOVE_THEN "A" (MP_TAC o SPEC `a + b:num`) THEN
  REMOVE_THEN "B" (MP_TAC o SPEC `a + b:num`) THEN
  REWRITE_TAC[LE_ADD; LE_ADDR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `pg1:(1->num)->int`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `pf1:(1->num)->int`)) THEN
  MAP_EVERY EXISTS_TAC
   [`\z. Cx(&M) pow (a + b) * modular_slash (&w) gm (f:complex->complex) z`;
    `\z. Cx(&M) pow (a + b) * modular_slash (&w) gm (f':complex->complex) z`;
    `pf1:(1->num)->int`; `pg1:(1->num)->int`; `a + b:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(int_series_c (k:A ring) pg1 = ring_0 (laurent_field k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`; `w:num`;
      `f':complex->complex`; `pg:(1->num)->int`; `a + b:num`;
      `\z. Cx(&M) pow (a + b) * modular_slash (&w) gm (f':complex->complex) z`;
      `pg1:(1->num)->int`] DIAMOND_SLASH_REDUCTION_ZERO_IFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[diamond_pull] THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `f:complex->complex`; `f':complex->complex`;
    `\z. Cx(&M) pow (a + b) * modular_slash (&w) gm (f:complex->complex) z`;
    `\z. Cx(&M) pow (a + b) * modular_slash (&w) gm (f':complex->complex) z`;
    `pf:(1->num)->int`; `pg:(1->num)->int`;
    `pf1:(1->num)->int`; `pg1:(1->num)->int`; `a + b:num`] THEN
  ASM_REWRITE_TAC[]);;

let DIAMOND_PULL_EXISTS = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm x.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     x IN int_form_ratios_c k (gammaH M H)
     ==> ?y. diamond_pull k M H gm x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`; `w:num`;
    `f:complex->complex`; `f':complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`] DIAMOND_PULL_REP) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let DIAMOND_PULL_MEM = prove
 (`!(k:A ring) M (H:num->bool) gm x y.
     diamond_pull k M H gm x y
     ==> x IN int_form_ratios_c k (gammaH M H) /\
         y IN int_form_ratios_c k (gammaH M H)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[diamond_pull; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`w:num`; `f:complex->complex`; `f':complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`];
    MAP_EVERY EXISTS_TAC
     [`w:num`; `f1:complex->complex`; `g1:complex->complex`;
      `pf1:(1->num)->int`; `pg1:(1->num)->int`]] THEN
  ASM_REWRITE_TAC[]);;

(* The pull of 0 is 0: the reduction lemma for the numerators.               *)

let DIAMOND_PULL_ZERO = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm x y.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     diamond_pull k M H gm x y /\ x = ring_0 (laurent_field k)
     ==> y = ring_0 (laurent_field k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_pull] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  SUBGOAL_THEN
   `!p. int_series_c (k:A ring) p IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `int_series_c (k:A ring) pf = ring_0 (laurent_field k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_DIV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `int_series_c (k:A ring) pf1 = ring_0 (laurent_field k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`; `w:num`;
      `f:complex->complex`; `pf:(1->num)->int`; `n:num`;
      `f1:complex->complex`; `pf1:(1->num)->int`]
     DIAMOND_SLASH_REDUCTION_ZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_DIV_EQ_0; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Cross products: for forms f, f' of weight w and h, h' of weight w2 with   *)
(* integral q-expansions, the forms f h' - f' h, f' h' and f h, their        *)
(* q-expansions and their slashes.                                           *)
(* ------------------------------------------------------------------------- *)

let INT_SERIES_C_CROSS = prove
 (`!(k:A ring) (p:(1->num)->int) q r s.
      field k
      ==> int_series_c k
            (ring_add (powser_ring integer_ring (:1))
               (ring_mul (powser_ring integer_ring (:1)) p s)
               (\m. -- &1 * ring_mul (powser_ring integer_ring (:1)) q r m)) =
          ring_add (laurent_field k)
            (ring_mul (laurent_field k) (int_series_c k p) (int_series_c k s))
            (ring_mul (laurent_field k)
               (ring_neg (laurent_field k) (ring_1 (laurent_field k)))
               (ring_mul (laurent_field k)
                  (int_series_c k q) (int_series_c k r)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INT_SERIES_C_ADD; INT_SERIES_C_INT_CMUL; ETA_AX;
               INT_SERIES_C_MUL; RING_OF_INT_NEG; RING_OF_INT_1]);;

let INTEGRAL_FORM_PRODUCTS = prove
 (`!G w w2 f f' h h' (pf:(1->num)->int) (pg:(1->num)->int)
    (qf:(1->num)->int) (qg:(1->num)->int).
      ring_mat2 (&1) (&1) (&0) (&1) IN G /\
      modular_form w G f /\ modular_form w G f' /\
      modular_form w2 G h /\ modular_form w2 G h' /\
      is_integral_qexp f pf /\ is_integral_qexp f' pg /\
      is_integral_qexp h qf /\ is_integral_qexp h' qg
      ==> modular_form (w + w2) G
            (\z. f z * h' z + --Cx(&1) * f' z * h z) /\
          is_integral_qexp (\z. f z * h' z + --Cx(&1) * f' z * h z)
            (ring_add (powser_ring integer_ring (:1))
               (ring_mul (powser_ring integer_ring (:1)) pf qg)
               (\m. -- &1 *
                    ring_mul (powser_ring integer_ring (:1)) pg qf m)) /\
          modular_form (w + w2) G (\z. f' z * h' z) /\
          is_integral_qexp (\z. f' z * h' z)
            (ring_mul (powser_ring integer_ring (:1)) pg qg) /\
          modular_form (w + w2) G (\z. f z * h z) /\
          is_integral_qexp (\z. f z * h z)
            (ring_mul (powser_ring integer_ring (:1)) pf qf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qexp1 (f:complex->complex) /\ qexp1 (f':complex->complex) /\
    qexp1 (h:complex->complex) /\ qexp1 (h':complex->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `h':complex->complex`; `pf:(1->num)->int`;
    `qg:(1->num)->int`] IS_INTEGRAL_QEXP_MUL) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `h':complex->complex`] QEXP1_MUL) THEN
  MP_TAC(ISPECL
   [`f':complex->complex`; `h:complex->complex`; `pg:(1->num)->int`;
    `qf:(1->num)->int`] IS_INTEGRAL_QEXP_MUL) THEN
  MP_TAC(ISPECL [`f':complex->complex`; `h:complex->complex`] QEXP1_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. (f':complex->complex) z * (h:complex->complex) z`;
    `ring_mul (powser_ring integer_ring (:1)) (pg:(1->num)->int) qf`;
    `-- &1:int`] IS_INTEGRAL_QEXP_INT_CMUL) THEN
  MP_TAC(ISPECL
   [`--Cx(&1)`;
    `\z:complex. (f':complex->complex) z * (h:complex->complex) z`]
   QEXP1_CMUL) THEN
  ASM_REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_FORM_CMUL THEN
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`\z:complex. (f:complex->complex) z * (h':complex->complex) z`;
      `\z:complex. --Cx(&1) *
                   (f':complex->complex) z * (h:complex->complex) z`;
      `ring_mul (powser_ring integer_ring (:1)) (pf:(1->num)->int) qg`;
      `\m:1->num. -- &1 *
           ring_mul (powser_ring integer_ring (:1))
                    (pg:(1->num)->int) qf m`] IS_INTEGRAL_QEXP_ADD) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IS_INTEGRAL_QEXP_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IS_INTEGRAL_QEXP_MUL THEN ASM_REWRITE_TAC[]]);;

let DIAMOND_SLASH_CROSS = prove
 (`!M gm w w2 n n2 (f:complex->complex) f' h h' (f1:complex->complex)
    g1 h1 k1 z.
      f1 z = Cx(&M) pow n * modular_slash (&w) gm f z /\
      g1 z = Cx(&M) pow n * modular_slash (&w) gm f' z /\
      h1 z = Cx(&M) pow n2 * modular_slash (&w2) gm h z /\
      k1 z = Cx(&M) pow n2 * modular_slash (&w2) gm h' z
      ==> f1 z * k1 z + --Cx(&1) * g1 z * h1 z =
          Cx(&M) pow (n + n2) *
          modular_slash (&(w + w2)) gm (\z. f z * h' z + --Cx(&1) * f' z * h z)
              z /\
          g1 z * k1 z =
          Cx(&M) pow (n + n2) *
              modular_slash (&(w + w2)) gm (\z. f' z * h' z) z /\
          f1 z * h1 z =
          Cx(&M) pow (n + n2) *
              modular_slash (&(w + w2)) gm (\z. f z * h z) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The pull of a difference is the difference of the pulls.                  *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULL_SUB = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm x y x' y'.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     diamond_pull k M H gm x y /\ diamond_pull k M H gm x' y'
     ==> diamond_pull k M H gm (ring_sub (laurent_field k) x x')
                               (ring_sub (laurent_field k) y y')`,
  let crossident = prove
   (`!(r:A ring) a b c d.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ~(b = ring_0 r) /\ ~(d = ring_0 r)
        ==> ring_sub r (ring_div r a b) (ring_div r c d) =
            ring_div r
             (ring_add r (ring_mul r a d)
                (ring_mul r (ring_neg r (ring_1 r)) (ring_mul r b c)))
             (ring_mul r b d)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  REWRITE_TAC[diamond_pull] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
    (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
    (X_CHOOSE_THEN `pg:(1->num)->int` (X_CHOOSE_THEN `pf1:(1->num)->int`
    (X_CHOOSE_THEN `pg1:(1->num)->int`
    (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))))))))))
   (X_CHOOSE_THEN `w2:num` (X_CHOOSE_THEN `h:complex->complex`
    (X_CHOOSE_THEN `h':complex->complex` (X_CHOOSE_THEN `h1:complex->complex`
    (X_CHOOSE_THEN `k1:complex->complex` (X_CHOOSE_THEN `qf:(1->num)->int`
    (X_CHOOSE_THEN `qg:(1->num)->int` (X_CHOOSE_THEN `qf1:(1->num)->int`
    (X_CHOOSE_THEN `qg1:(1->num)->int`
    (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC))))))))))) THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH M H` ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gammaH M H`; `w:num`; `w2:num`; `f:complex->complex`;
    `f':complex->complex`; `h:complex->complex`; `h':complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `qf:(1->num)->int`;
    `qg:(1->num)->int`] INTEGRAL_FORM_PRODUCTS) THEN
  MP_TAC(ISPECL
   [`gammaH M H`; `w:num`; `w2:num`; `f1:complex->complex`;
    `g1:complex->complex`; `h1:complex->complex`; `k1:complex->complex`;
    `pf1:(1->num)->int`; `pg1:(1->num)->int`; `qf1:(1->num)->int`;
    `qg1:(1->num)->int`] INTEGRAL_FORM_PRODUCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`w + w2:num`;
    `\z:complex. (f:complex->complex) z * (h':complex->complex) z +
                 --Cx(&1) * (f':complex->complex) z * (h:complex->complex) z`;
    `\z:complex. (f':complex->complex) z * (h':complex->complex) z`;
    `\z:complex. (f1:complex->complex) z * (k1:complex->complex) z +
                 --Cx(&1) * (g1:complex->complex) z * (h1:complex->complex) z`;
    `\z:complex. (g1:complex->complex) z * (k1:complex->complex) z`;
    `ring_add (powser_ring integer_ring (:1))
       (ring_mul (powser_ring integer_ring (:1)) (pf:(1->num)->int) qg)
       (\m. -- &1 * ring_mul (powser_ring integer_ring (:1))
                             (pg:(1->num)->int) qf m)`;
    `ring_mul (powser_ring integer_ring (:1)) (pg:(1->num)->int) qg`;
    `ring_add (powser_ring integer_ring (:1))
       (ring_mul (powser_ring integer_ring (:1)) (pf1:(1->num)->int) qg1)
       (\m. -- &1 * ring_mul (powser_ring integer_ring (:1))
                             (pg1:(1->num)->int) qf1 m)`;
    `ring_mul (powser_ring integer_ring (:1)) (pg1:(1->num)->int) qg1`;
    `n + n2:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  SUBGOAL_THEN
   `!p. int_series_c (k:A ring) p IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `gm:mat2`; `w:num`; `w2:num`; `n:num`; `n2:num`;
      `f:complex->complex`; `f':complex->complex`; `h:complex->complex`;
      `h':complex->complex`; `f1:complex->complex`; `g1:complex->complex`;
      `h1:complex->complex`; `k1:complex->complex`; `z:complex`]
     DIAMOND_SLASH_CROSS) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `gm:mat2`; `w:num`; `w2:num`; `n:num`; `n2:num`;
      `f:complex->complex`; `f':complex->complex`; `h:complex->complex`;
      `h':complex->complex`; `f1:complex->complex`; `g1:complex->complex`;
      `h1:complex->complex`; `k1:complex->complex`; `z:complex`]
     DIAMOND_SLASH_CROSS) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[INT_SERIES_C_MUL; FIELD_MUL_EQ_0];
    ASM_SIMP_TAC[INT_SERIES_C_MUL; FIELD_MUL_EQ_0];
    ASM_SIMP_TAC[INT_SERIES_C_CROSS; INT_SERIES_C_MUL] THEN
    MATCH_MP_TAC crossident THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[INT_SERIES_C_CROSS; INT_SERIES_C_MUL] THEN
    MATCH_MP_TAC crossident THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pull is a function: two pulls of x differ by a pull of 0.             *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULL_UNIQUE = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm x y y'.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     diamond_pull k M H gm x y /\ diamond_pull k M H gm x y'
     ==> y = y'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(laurent_field k) /\
    y IN ring_carrier(laurent_field k) /\
    y' IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `gammaH M H`]
      INT_FORM_RATIOS_C_SUBSET_LAURENT) THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[DIAMOND_PULL_MEM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `y:((1->num)->A)#((1->num)->A)->bool`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `y':((1->num)->A)#((1->num)->A)->bool`] DIAMOND_PULL_SUB) THEN
  ASM_SIMP_TAC[RING_SUB_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`;
    `ring_0 (laurent_field (k:A ring))`;
    `ring_sub (laurent_field (k:A ring)) y y'`] DIAMOND_PULL_ZERO) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Products, constants, the identity matrix.                                 *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULL_MUL = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm x y x' y'.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
     diamond_pull k M H gm x y /\ diamond_pull k M H gm x' y'
     ==> diamond_pull k M H gm (ring_mul (laurent_field k) x x')
                               (ring_mul (laurent_field k) y y')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  REWRITE_TAC[diamond_pull] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
    (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
    (X_CHOOSE_THEN `pg:(1->num)->int` (X_CHOOSE_THEN `pf1:(1->num)->int`
    (X_CHOOSE_THEN `pg1:(1->num)->int`
    (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))))))))))
   (X_CHOOSE_THEN `w2:num` (X_CHOOSE_THEN `h:complex->complex`
    (X_CHOOSE_THEN `h':complex->complex` (X_CHOOSE_THEN `h1:complex->complex`
    (X_CHOOSE_THEN `k1:complex->complex` (X_CHOOSE_THEN `qf:(1->num)->int`
    (X_CHOOSE_THEN `qg:(1->num)->int` (X_CHOOSE_THEN `qf1:(1->num)->int`
    (X_CHOOSE_THEN `qg1:(1->num)->int`
    (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC))))))))))) THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH M H` ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gammaH M H`; `w:num`; `w2:num`; `f:complex->complex`;
    `f':complex->complex`; `h:complex->complex`; `h':complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `qf:(1->num)->int`;
    `qg:(1->num)->int`] INTEGRAL_FORM_PRODUCTS) THEN
  MP_TAC(ISPECL
   [`gammaH M H`; `w:num`; `w2:num`; `f1:complex->complex`;
    `g1:complex->complex`; `h1:complex->complex`; `k1:complex->complex`;
    `pf1:(1->num)->int`; `pg1:(1->num)->int`; `qf1:(1->num)->int`;
    `qg1:(1->num)->int`] INTEGRAL_FORM_PRODUCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`w + w2:num`;
    `\z:complex. (f:complex->complex) z * (h:complex->complex) z`;
    `\z:complex. (f':complex->complex) z * (h':complex->complex) z`;
    `\z:complex. (f1:complex->complex) z * (h1:complex->complex) z`;
    `\z:complex. (g1:complex->complex) z * (k1:complex->complex) z`;
    `ring_mul (powser_ring integer_ring (:1)) (pf:(1->num)->int) qf`;
    `ring_mul (powser_ring integer_ring (:1)) (pg:(1->num)->int) qg`;
    `ring_mul (powser_ring integer_ring (:1)) (pf1:(1->num)->int) qf1`;
    `ring_mul (powser_ring integer_ring (:1)) (pg1:(1->num)->int) qg1`;
    `n + n2:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  SUBGOAL_THEN
   `!p. int_series_c (k:A ring) p IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `gm:mat2`; `w:num`; `w2:num`; `n:num`; `n2:num`;
      `f:complex->complex`; `f':complex->complex`; `h:complex->complex`;
      `h':complex->complex`; `f1:complex->complex`; `g1:complex->complex`;
      `h1:complex->complex`; `k1:complex->complex`; `z:complex`]
     DIAMOND_SLASH_CROSS) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `gm:mat2`; `w:num`; `w2:num`; `n:num`; `n2:num`;
      `f:complex->complex`; `f':complex->complex`; `h:complex->complex`;
      `h':complex->complex`; `f1:complex->complex`; `g1:complex->complex`;
      `h1:complex->complex`; `k1:complex->complex`; `z:complex`]
     DIAMOND_SLASH_CROSS) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[INT_SERIES_C_MUL; FIELD_MUL_EQ_0];
    ASM_SIMP_TAC[INT_SERIES_C_MUL; FIELD_MUL_EQ_0];
    ASM_SIMP_TAC[INT_SERIES_C_MUL; FIELD_DIV_ARITH];
    ASM_SIMP_TAC[INT_SERIES_C_MUL; FIELD_DIV_ARITH]]);;

(* The constant functions with integer values: their q-expansions, the       *)
(* images in k((q)), and their pulls.                                        *)

let IS_INTEGRAL_QEXP_INT_CONST = prove
 (`!a. is_integral_qexp (\z:complex. Cx(real_of_int a))
                        (\m:1->num. if m one = 0 then a else &0)`,
  GEN_TAC THEN SIMP_TAC[IS_INTEGRAL_QEXP; QCOEFF_CONST; REAL_LT_01] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th]);;

let INT_SERIES_C_INT_CONST = prove
 (`!(k:A ring) a.
      int_series_c k (\m:1->num. if m one = 0 then a else &0) =
      laurent_const k (ring_of_int k a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_SERIES_C; laurent_const; poly_const] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; monomial_1; FORALL_ONE_THM] THEN
  X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0]);;

let DIAMOND_PULL_CONST = prove
 (`!(k:A ring) M (H:num->bool) gm a.
      field k
      ==> diamond_pull k M H gm (laurent_const k (ring_of_int k a))
                                (laurent_const k (ring_of_int k a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_pull] THEN
  MAP_EVERY EXISTS_TAC
   [`0`; `\z:complex. Cx(real_of_int a)`; `\z:complex. Cx(real_of_int(&1))`;
    `\z:complex. Cx(real_of_int a)`; `\z:complex. Cx(real_of_int(&1))`;
    `\m:1->num. if m one = 0 then (a:int) else &0`;
    `\m:1->num. if m one = 0 then (&1:int) else &0`;
    `\m:1->num. if m one = 0 then (a:int) else &0`;
    `\m:1->num. if m one = 0 then (&1:int) else &0`; `0`] THEN
  REWRITE_TAC[MODULAR_FORM_CONST; IS_INTEGRAL_QEXP_INT_CONST;
              INT_SERIES_C_INT_CONST] THEN
  REWRITE_TAC[SLASH_APPLY; complex_pow; COMPLEX_INV_1; COMPLEX_MUL_LID;
              RING_OF_INT_1] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_DIV_1; RING_OF_INT]);;

let DIAMOND_PULL_REFL = prove
 (`!(k:A ring) M (H:num->bool) x.
      x IN int_form_ratios_c k (gammaH M H)
      ==> diamond_pull k M H (ring_matrix_1 integer_ring) x x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM; diamond_pull] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `f:complex->complex`; `f':complex->complex`;
    `f:complex->complex`; `f':complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `0`] THEN
  ASM_REWRITE_TAC[SLASH_ID; complex_pow; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Composition: pulling by gm and then by gm' is pulling by gm gm'.          *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_SLASH_COMPOSE = prove
 (`!M gm gm' w n n' (f:complex->complex) f1 f2.
      gm IN group_carrier modular_group /\
          gm' IN group_carrier modular_group /\
      (!z. z IN upper_halfplane
       ==> f1 z = Cx(&M) pow n * modular_slash (&w) gm f z) /\
      (!z. z IN upper_halfplane
       ==> f2 z = Cx(&M) pow n' * modular_slash (&w) gm' f1 z)
      ==> !z. z IN upper_halfplane
              ==> f2 z = Cx(&M) pow (n' + n) *
                         modular_slash (&w)
                             (ring_matrix_mul integer_ring gm gm') f z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SLASH_MUL_SL2Z; COMPLEX_POW_ADD] THEN
  SUBGOAL_THEN
   `modular_slash (&w) gm' f1 z =
    modular_slash (&w) gm'
        (\z. Cx(&M) pow n * modular_slash (&w) gm (f:complex->complex) z) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[SL2Z_DET] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[SLASH_CMUL; ETA_AX] THEN CONV_TAC COMPLEX_RING]);;

let DIAMOND_PULL_COMPOSE = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool) gm gm' x y z.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gm IN congruence_subgroup_0 M /\
         gm' IN congruence_subgroup_0 M /\
     diamond_pull k M H gm x y /\ diamond_pull k M H gm' y z
     ==> diamond_pull k M H (ring_matrix_mul integer_ring gm gm') x z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "yz")))))))) THEN
  GEN_REWRITE_TAC LAND_CONV [diamond_pull] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` (X_CHOOSE_THEN `pf1:(1->num)->int`
   (X_CHOOSE_THEN `pg1:(1->num)->int`
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `gm':mat2`; `w:num`;
    `f1:complex->complex`; `g1:complex->complex`; `pf1:(1->num)->int`;
    `pg1:(1->num)->int`] DIAMOND_PULL_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:complex->complex`
   (X_CHOOSE_THEN `g2:complex->complex` (X_CHOOSE_THEN `pf2:(1->num)->int`
   (X_CHOOSE_THEN `pg2:(1->num)->int`
   (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `z = ring_div (laurent_field (k:A ring)) (int_series_c k pf2)
                 (int_series_c k pg2)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `gm':mat2`;
      `ring_div (laurent_field (k:A ring)) (int_series_c k pf1)
                (int_series_c k pg1)`;
      `z:((1->num)->A)#((1->num)->A)->bool`;
      `ring_div (laurent_field (k:A ring)) (int_series_c k pf2)
                (int_series_c k pg2)`] DIAMOND_PULL_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "yz" MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `gm IN group_carrier modular_group /\
      gm' IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_IN_SL2Z]; ALL_TAC] THEN
  REWRITE_TAC[diamond_pull] THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `f:complex->complex`; `f':complex->complex`;
    `f2:complex->complex`; `g2:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`;
    `pf2:(1->num)->int`; `pg2:(1->num)->int`; `n2 + n:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC DIAMOND_SLASH_COMPOSE THENL
   [EXISTS_TAC `f1:complex->complex`; EXISTS_TAC `g1:complex->complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The ratios of the integral forms on Gamma_H(M) contain the images of the  *)
(* integers and are closed under differences, products and inverses (the     *)
(* pulls by the identity matrix give the first two). Over the integers       *)
(* modulo a prime l not dividing M they are the whole field.                 *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_RATIOS_CLOSED = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool).
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H
     ==> int_form_ratios_c k (gammaH M H) SUBSET
         ring_carrier(laurent_field k) /\
         (!a. laurent_const k (ring_of_int k a) IN
              int_form_ratios_c k (gammaH M H)) /\
         (!x y. x IN int_form_ratios_c k (gammaH M H) /\
                y IN int_form_ratios_c k (gammaH M H)
                ==> ring_sub (laurent_field k) x y IN
                    int_form_ratios_c k (gammaH M H) /\
                    ring_mul (laurent_field k) x y IN
                    int_form_ratios_c k (gammaH M H)) /\
         (!x. x IN int_form_ratios_c k (gammaH M H) /\
              ~(x = ring_0 (laurent_field k))
              ==> ring_inv (laurent_field k) x IN
                  int_form_ratios_c k (gammaH M H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN
      congruence_subgroup_0 M` ASSUME_TAC THENL
   [MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_SL2Z]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  SUBGOAL_THEN
   `!p. int_series_c (k:A ring) p IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_FORM_RATIOS_C_SUBSET_LAURENT] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ASM_MESON_TAC[DIAMOND_PULL_CONST; DIAMOND_PULL_MEM];
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->A)#((1->num)->A)->bool`;
      `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `M:num`; `H:num->bool`;
        `(ring_matrix_1 integer_ring:mat2)`;
        `x:((1->num)->A)#((1->num)->A)->bool`;
        `x:((1->num)->A)#((1->num)->A)->bool`;
        `y:((1->num)->A)#((1->num)->A)->bool`;
        `y:((1->num)->A)#((1->num)->A)->bool`] DIAMOND_PULL_SUB);
      MP_TAC(ISPECL
       [`k:A ring`; `M:num`; `H:num->bool`;
        `(ring_matrix_1 integer_ring:mat2)`;
        `x:((1->num)->A)#((1->num)->A)->bool`;
        `x:((1->num)->A)#((1->num)->A)->bool`;
        `y:((1->num)->A)#((1->num)->A)->bool`;
        `y:((1->num)->A)#((1->num)->A)->bool`] DIAMOND_PULL_MUL)] THEN
    ASM_SIMP_TAC[DIAMOND_PULL_REFL] THEN MESON_TAC[DIAMOND_PULL_MEM];
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
      (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
      (X_CHOOSE_THEN `pg:(1->num)->int` STRIP_ASSUME_TAC)))))
     ASSUME_TAC) THEN
    SUBGOAL_THEN `~(int_series_c (k:A ring) pf = ring_0 (laurent_field k))`
    ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_DIV_EQ_0]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `f':complex->complex`; `f:complex->complex`;
      `pg:(1->num)->int`; `pf:(1->num)->int`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `int_series_c (k:A ring) pf`;
      `int_series_c (k:A ring) pg`; `int_series_c (k:A ring) pf`;
      `int_series_c (k:A ring) pg`] FIELD_DIV_ARITH) THEN
    ASM_SIMP_TAC[]]);;

let QEXP_FIELD_ZMOD_CARRIER = mg_dia_modl_prove
 (`!l M (H:num->bool).
     prime l /\ ~(M = 0) /\ ~(l divides M) /\ zmod_unit_subgroup M H
     ==> field (integer_mod_ring l) /\
         ~(ring_of_num (integer_mod_ring l) M = ring_0 (integer_mod_ring l)) /\
         ring_carrier
           (qexp_function_field_c (integer_mod_ring l) (gammaH M H)) =
         int_form_ratios_c (integer_mod_ring l) (gammaH M H)`,
  let negid = prove
   (`!(r:A ring) x.
        x IN ring_carrier r ==> ring_neg r x = ring_sub r (ring_0 r) x`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and addid = prove
   (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r x y = ring_sub r x (ring_sub r (ring_0 r) y)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (integer_mod_ring l) /\ 0 < l /\
    ~(ring_of_num (integer_mod_ring l) M = ring_0 (integer_mod_ring l))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; RING_OF_NUM_EQ_0;
                    INTEGER_MOD_RING_CHAR] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_mod_ring l`; `M:num`; `H:num->bool`]
    DIAMOND_RATIOS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cst")
   (CONJUNCTS_THEN2 (LABEL_TAC "ops") (LABEL_TAC "inv")))) THEN
  SUBGOAL_THEN
   `!x. x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H)
        ==> x IN ring_carrier(laurent_field (integer_mod_ring l))`
  (LABEL_TAC "car") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  SUBGOAL_THEN
   `ring_0 (laurent_field (integer_mod_ring l)) IN
    int_form_ratios_c (integer_mod_ring l) (gammaH M H) /\
    ring_1 (laurent_field (integer_mod_ring l)) IN
    int_form_ratios_c (integer_mod_ring l) (gammaH M H)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST
      (ASSUME `field (integer_mod_ring l)`))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC
     [GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    REWRITE_TAC[GSYM RING_OF_INT_0; GSYM RING_OF_INT_1] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `int_form_ratios_c (integer_mod_ring l) (gammaH M H) subfield_of
    laurent_field (integer_mod_ring l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN REWRITE_TAC[subring_of] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((1->num)->int)#((1->num)->int)->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[negid];
      MAP_EVERY X_GEN_TAC
       [`x:((1->num)->int)#((1->num)->int)->bool`;
        `y:((1->num)->int)#((1->num)->int)->bool`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[addid];
      MAP_EVERY X_GEN_TAC
       [`x:((1->num)->int)#((1->num)->int)->bool`;
        `y:((1->num)->int)#((1->num)->int)->bool`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:((1->num)->int)#((1->num)->int)->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `x = ring_0 (laurent_field (integer_mod_ring l))` THENL
       [ASM_REWRITE_TAC[RING_INV_0]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (integer_mod_ring l))
          (ring_carrier (integer_mod_ring l)) UNION
    int_form_ratios_c (integer_mod_ring l) (gammaH M H) =
    int_form_ratios_c (integer_mod_ring l) (gammaH M H)`
  SUBST1_TAC THENL
   [REWRITE_TAC[SET_RULE `(s:A->bool) UNION t = t <=> s SUBSET t`] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `c = ring_of_int (integer_mod_ring l) c` SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC INT_REM_LT THEN
      UNDISCH_TAC `c IN ring_carrier (integer_mod_ring l)` THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING; IN_ELIM_THM];
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The pull as a function of the matrix and the ratio, with its laws.        *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULL_FUNCTION = mg_dia_modl_prove
 (`!(k:A ring) M (H:num->bool).
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H
     ==> ?Q.
         (!gm x y. gm IN congruence_subgroup_0 M /\ diamond_pull k M H gm x y
                       ==> Q gm x = y) /\
             (!gm x. gm IN congruence_subgroup_0 M /\
                     x IN int_form_ratios_c k (gammaH M H)
                     ==> Q gm x IN int_form_ratios_c k (gammaH M H)) /\
             (!gm gm' x. gm IN congruence_subgroup_0 M /\
              gm' IN congruence_subgroup_0 M /\
                         x IN int_form_ratios_c k (gammaH M H)
                         ==> Q gm' (Q gm x) =
                             Q (ring_matrix_mul integer_ring gm gm') x) /\
             (!x. x IN int_form_ratios_c k (gammaH M H)
                  ==> Q (ring_matrix_1 integer_ring) x = x) /\
             (!gm x x'. gm IN congruence_subgroup_0 M /\
                        x IN int_form_ratios_c k (gammaH M H) /\
                        x' IN int_form_ratios_c k (gammaH M H)
                        ==> Q gm (ring_sub (laurent_field k) x x') =
                            ring_sub (laurent_field k) (Q gm x) (Q gm x') /\
                            Q gm (ring_mul (laurent_field k) x x') =
                            ring_mul (laurent_field k) (Q gm x) (Q gm x')) /\
             (!gm a. gm IN congruence_subgroup_0 M
                     ==> Q gm (laurent_const k (ring_of_int k a)) =
                         laurent_const k (ring_of_int k a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_1 integer_ring IN congruence_subgroup_0 M /\
    (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
              ==> ring_matrix_mul integer_ring gm gm' IN
                  congruence_subgroup_0 M)`
  STRIP_ASSUME_TAC THENL
   [MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?Q. (!gm x. gm IN congruence_subgroup_0 M /\
                x IN int_form_ratios_c (k:A ring) (gammaH M H)
                ==> diamond_pull k M H gm x (Q gm x)) /\
        (!gm x y. gm IN congruence_subgroup_0 M /\ diamond_pull k M H gm x y
                  ==> Q gm x = y)`
  MP_TAC THENL
   [EXISTS_TAC `\gm x. @y. diamond_pull (k:A ring) M H gm x y` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC DIAMOND_PULL_EXISTS THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`;
        `x:((1->num)->A)#((1->num)->A)->bool`;
        `@y. diamond_pull (k:A ring) M H gm x y`;
        `y:((1->num)->A)#((1->num)->A)->bool`] DIAMOND_PULL_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIAMOND_PULL_MEM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Q:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "sel") (LABEL_TAC "eq"))) THEN
  EXISTS_TAC
   `Q:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[DIAMOND_PULL_MEM];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "eq" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC DIAMOND_PULL_COMPOSE THEN
    EXISTS_TAC
     `(Q:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)) gm x` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIAMOND_PULL_MEM];
    REPEAT STRIP_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DIAMOND_PULL_REFL];
    REPEAT STRIP_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC DIAMOND_PULL_SUB; MATCH_MP_TAC DIAMOND_PULL_MUL] THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DIAMOND_PULL_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* The action over the integers modulo l: rho gm is the pull by the inverse  *)
(* of gm on the field (= the ratios) and the identity outside it.            *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_ZMOD_DIAMOND_ACTION = mg_dia_modl_prove
 (`!l M (H:num->bool).
     prime l /\ ~(M = 0) /\ ~(l divides M) /\ zmod_unit_subgroup M H
     ==> ?rho.
           (!gm. gm IN congruence_subgroup_0 M
                 ==> rho gm IN group_carrier
                       (galois_group
                         (integer_mod_ring l,
                          qexp_function_field_c (integer_mod_ring l)
                                                (gammaH M H))
                         (laurent_const (integer_mod_ring l)))) /\
           (!gm gm'. gm IN congruence_subgroup_0 M /\
            gm' IN congruence_subgroup_0 M
                     ==> rho (ring_matrix_mul integer_ring gm gm') =
                         rho gm o rho gm') /\
           is_diamond_pullback_mod_l (integer_mod_ring l) M H rho`,
  let addid = prove
   (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r x y = ring_sub r x (ring_sub r (ring_0 r) y)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let back_tac t =
    TRANS_TAC EQ_TRANS t THEN CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN
      ASM_SIMP_TAC[MAT2_DET_ADJ; SL2Z_DET] THEN CONV_TAC INT_REDUCE_CONV;
      ASM_SIMP_TAC[SLASH_SLASH_ADJ]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `M:num`; `H:num->bool`] QEXP_FIELD_ZMOD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Fc"))) THEN
  MP_TAC(ISPECL [`integer_mod_ring l`; `M:num`; `H:num->bool`]
    DIAMOND_PULL_FUNCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Q:mat2->(((1->num)->int)#((1->num)->int)->bool)->
      (((1->num)->int)#((1->num)->int)->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "eq") (CONJUNCTS_THEN2 (LABEL_TAC "qin")
    (CONJUNCTS_THEN2 (LABEL_TAC "qcomp") (CONJUNCTS_THEN2 (LABEL_TAC "qid")
    (CONJUNCTS_THEN2 (LABEL_TAC "qops") (LABEL_TAC "qcst"))))))) THEN
  MP_TAC(ISPECL [`integer_mod_ring l`; `M:num`; `H:num->bool`]
    DIAMOND_RATIOS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cst")
   (CONJUNCTS_THEN2 (LABEL_TAC "ops") (LABEL_TAC "inv")))) THEN
  SUBGOAL_THEN
   `(!gm. gm IN congruence_subgroup_0 M
     ==> mat2_adj gm IN congruence_subgroup_0 M /\
         gm IN group_carrier modular_group) /\
    (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
              ==> ring_matrix_mul integer_ring gm gm' IN
                  congruence_subgroup_0 M) /\
    (!gm. gm IN congruence_subgroup_0 M
          ==> ring_matrix_mul integer_ring gm (mat2_adj gm) =
              ring_matrix_1 integer_ring /\
              ring_matrix_mul integer_ring (mat2_adj gm) gm =
                  ring_matrix_1 integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_SL2Z
           (SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0)) THEN
    MESON_TAC[GAMMA0_IN_SL2Z; SL2Z_DET; MAT2_MUL_ADJ_LEFT;
              MAT2_MUL_ADJ_RIGHT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H)
        ==> x IN ring_carrier(laurent_field (integer_mod_ring l))`
  (LABEL_TAC "car") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (laurent_field (integer_mod_ring l)) IN
    int_form_ratios_c (integer_mod_ring l) (gammaH M H) /\
    ring_1 (laurent_field (integer_mod_ring l)) IN
    int_form_ratios_c (integer_mod_ring l) (gammaH M H) /\
    (!gm. gm IN congruence_subgroup_0 M
          ==> Q gm (ring_0 (laurent_field (integer_mod_ring l))) =
              ring_0 (laurent_field (integer_mod_ring l)) /\
              Q gm (ring_1 (laurent_field (integer_mod_ring l))) =
              ring_1 (laurent_field (integer_mod_ring l)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST
      (ASSUME `field (integer_mod_ring l)`))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC
     [GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    REWRITE_TAC[GSYM RING_OF_INT_0; GSYM RING_OF_INT_1] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H) /\
          y IN int_form_ratios_c (integer_mod_ring l) (gammaH M H)
          ==> ring_add (laurent_field (integer_mod_ring l)) x y IN
              int_form_ratios_c (integer_mod_ring l) (gammaH M H)`
  (LABEL_TAC "addin") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[addid]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm x. gm IN congruence_subgroup_0 M /\
           x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H)
           ==> Q gm x IN ring_carrier(laurent_field (integer_mod_ring l))`
  (LABEL_TAC "qcar") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm x y. gm IN congruence_subgroup_0 M /\
             x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H) /\
             y IN int_form_ratios_c (integer_mod_ring l) (gammaH M H)
             ==> Q gm (ring_add (laurent_field (integer_mod_ring l)) x y) =
                 ring_add (laurent_field (integer_mod_ring l))
                          (Q gm x) (Q gm y)`
  (LABEL_TAC "qadd") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[addid]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (integer_mod_ring l)
        ==> ring_of_int (integer_mod_ring l) c = c`
  (LABEL_TAC "croi") THENL
   [GEN_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
    SUBGOAL_THEN `0 < l` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ; LT_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rho. (!gm x. x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H)
                  ==> rho gm x =
                      (Q:mat2->(((1->num)->int)#((1->num)->int)->bool)->
                         (((1->num)->int)#((1->num)->int)->bool))
                      (mat2_adj gm) x) /\
          (!gm x. ~(x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H))
                  ==> rho gm x = x)`
  (X_CHOOSE_THEN
    `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
         (((1->num)->int)#((1->num)->int)->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2"))) THENL
   [EXISTS_TAC
     `\gm x. if x IN int_form_ratios_c (integer_mod_ring l) (gammaH M H)
             then (Q:mat2->(((1->num)->int)#((1->num)->int)->bool)->
                     (((1->num)->int)#((1->num)->int)->bool))
                  (mat2_adj gm) x
             else x` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
        (((1->num)->int)#((1->num)->int)->bool)` THEN
  SUBGOAL_THEN
   `!gm x. gm IN congruence_subgroup_0 M
           ==> (rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
                   (((1->num)->int)#((1->num)->int)->bool))
               gm (rho (mat2_adj gm) x) = x /\
               rho (mat2_adj gm) (rho gm x) = x`
  (LABEL_TAC "rinv") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `(x:((1->num)->int)#((1->num)->int)->bool) IN
      int_form_ratios_c (integer_mod_ring l) (gammaH M H)` THEN
    ASM_SIMP_TAC[MAT2_ADJ_ADJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN congruence_subgroup_0 M
         ==> ring_homomorphism
              (qexp_function_field_c (integer_mod_ring l) (gammaH M H),
               qexp_function_field_c (integer_mod_ring l) (gammaH M H))
              ((rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
                    (((1->num)->int)#((1->num)->int)->bool)) gm)`
  (LABEL_TAC "rhom") THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_HOMOMORPHISM] THEN
    USE_THEN "Fc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
      EXISTS_TAC
       `(rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
             (((1->num)->int)#((1->num)->int)->bool)) (mat2_adj gm)` THEN
      USE_THEN "Fc" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[MAT2_ADJ_ADJ];
      REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
      EXISTS_TAC
       `(rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
             (((1->num)->int)#((1->num)->int)->bool)) (mat2_adj gm)` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `c:int` THEN DISCH_TAC THEN
      REMOVE_THEN "croi" (fun th ->
        FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    X_GEN_TAC `x:((1->num)->int)#((1->num)->int)->bool` THEN
    ASM_CASES_TAC
     `(x:((1->num)->int)#((1->num)->int)->bool) IN
      int_form_ratios_c (integer_mod_ring l) (gammaH M H)` THEN
    ASM_SIMP_TAC[MAT2_ADJ_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[IS_DIAMOND_PULLBACK_MOD_L] THEN
  MAP_EVERY X_GEN_TAC
   [`gm:mat2`; `w:num`; `f:complex->complex`; `f':complex->complex`;
    `f1:complex->complex`; `g1:complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`; `pf1:(1->num)->int`; `pg1:(1->num)->int`;
    `x:((1->num)->int)#((1->num)->int)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN
   `~(int_series_c (integer_mod_ring l) pg1 =
      ring_0 (laurent_field (integer_mod_ring l)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_mod_ring l`; `M:num`; `H:num->bool`; `gm:mat2`; `w:num`;
      `f':complex->complex`; `pg:(1->num)->int`; `0`;
      `g1:complex->complex`; `pg1:(1->num)->int`]
     DIAMOND_SLASH_REDUCTION_ZERO_IFF) THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (integer_mod_ring l))
      (int_series_c (integer_mod_ring l) pf1)
      (int_series_c (integer_mod_ring l) pg1) IN
    int_form_ratios_c (integer_mod_ring l) (gammaH M H)`
  ASSUME_TAC THENL
   [USE_THEN "Fc" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "r1" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "eq" MATCH_MP_TAC THEN ASM_SIMP_TAC[diamond_pull] THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `f1:complex->complex`; `g1:complex->complex`;
    `f:complex->complex`; `f':complex->complex`; `pf1:(1->num)->int`;
    `pg1:(1->num)->int`; `pf:(1->num)->int`; `pg:(1->num)->int`; `0`] THEN
  ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
  [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THENL
   [back_tac `modular_slash (&w) (mat2_adj gm)
    (modular_slash (&w) gm (f:complex->complex)) z`;
    back_tac `modular_slash (&w) (mat2_adj gm)
        (modular_slash (&w) gm (f':complex->complex)) z`]);;

(* ------------------------------------------------------------------------- *)
(* The action of Gamma_0(M) on the field of Gamma_H(M) over the integers     *)
(* modulo l, with the integrality of the slashed forms, the matrices that    *)
(* act trivially, and the field of Gamma_0(M) inside the fixed field.        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_MONOIDHOM_GAMMA0_ALGEQUIV_QEXP_FIELD_ZMOD = mg_dia_modl_prove
 (`!l M (H:num->bool).
     prime l /\ ~(M = 0) /\ ~(l divides M) /\ zmod_unit_subgroup M H
     ==> ?rho.
           (!gm. gm IN congruence_subgroup_0 M
                 ==> rho gm IN group_carrier
                       (galois_group
                         (integer_mod_ring l,
                          qexp_function_field_c (integer_mod_ring l)
                                                (gammaH M H))
                         (laurent_const (integer_mod_ring l)))) /\
           (!gm gm'. gm IN congruence_subgroup_0 M /\
            gm' IN congruence_subgroup_0 M
                     ==> rho (ring_matrix_mul integer_ring gm gm') =
                         rho gm o rho gm') /\
           (!gm w (f:complex->complex) (p:(1->num)->int).
                gm IN congruence_subgroup_0 M /\
                    modular_form w (gammaH M H) f /\
                is_integral_qexp f p
                ==> ?n f1 (p1:(1->num)->int).
                       modular_form w (gammaH M H) f1 /\
                       (!z. z IN upper_halfplane
                            ==> f1 z =
                                Cx(&M) pow n * modular_slash (&w) gm f z) /\
                       is_integral_qexp f1 p1 /\
                       (int_series_c (integer_mod_ring l) p1 =
                        ring_0 (laurent_field (integer_mod_ring l)) <=>
                        int_series_c (integer_mod_ring l) p =
                        ring_0 (laurent_field (integer_mod_ring l)))) /\
           is_diamond_pullback_mod_l (integer_mod_ring l) M H rho /\
           (!gm. gm IN congruence_subgroup_0 M /\
                 (?h. h IN H /\
                      ((gm$2$2 == &h) (mod &M) \/
                       (gm$2$2 == -- &h) (mod &M)))
                 ==> rho gm = I) /\
           ring_carrier(x0_function_field_full (integer_mod_ring l) M) SUBSET
           ring_carrier(qexp_function_field_c (integer_mod_ring l)
                                              (gammaH M H)) /\
           (!gm x. gm IN congruence_subgroup_0 M /\
                   x IN ring_carrier
                         (x0_function_field_full (integer_mod_ring l) M)
                   ==> rho gm x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `M:num`; `H:num->bool`] QEXP_FIELD_ZMOD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPECL [`l:num`; `M:num`; `H:num->bool`]
    QEXP_FIELD_ZMOD_DIAMOND_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
        (((1->num)->int)#((1->num)->int)->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "gal") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (LABEL_TAC "pb")))) THEN
  EXISTS_TAC
   `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
        (((1->num)->int)#((1->num)->int)->bool)` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gal" ACCEPT_TAC;
    USE_THEN "mul" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
     [`gm:mat2`; `w:num`; `f:complex->complex`; `p:(1->num)->int`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `H:num->bool`; `gm:mat2`; `w:num`; `f:complex->complex`;
      `p:(1->num)->int`] DIAMOND_SLASH_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (MP_TAC o SPEC `a:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_TAC `p1:(1->num)->int`)) THEN
    MAP_EVERY EXISTS_TAC
     [`a:num`; `\z. Cx(&M) pow a *
      modular_slash (&w) gm (f:complex->complex) z`;
      `p1:(1->num)->int`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`integer_mod_ring l`; `M:num`; `H:num->bool`; `gm:mat2`; `w:num`;
      `f:complex->complex`; `p:(1->num)->int`; `a:num`;
      `\z. Cx(&M) pow a * modular_slash (&w) gm (f:complex->complex) z`;
      `p1:(1->num)->int`] DIAMOND_SLASH_REDUCTION_ZERO_IFF) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "pb" ACCEPT_TAC;
    X_GEN_TAC `gm:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`integer_mod_ring l`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
           (((1->num)->int)#((1->num)->int)->bool)`; `gm:mat2`]
     DIAMOND_PULLBACK_EQ_I) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(qexp_function_field_c (integer_mod_ring l)
                   (congruence_subgroup_0 M))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_mod_ring l`; `M:num`]
        X0_FULL_SUBSET_QEXP_FIELD_GAMMA0) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
      REWRITE_TAC[GAMMAH_SUBSET_GAMMA0]];
    MAP_EVERY X_GEN_TAC
     [`gm:mat2`; `x:((1->num)->int)#((1->num)->int)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`integer_mod_ring l`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
           (((1->num)->int)#((1->num)->int)->bool)`; `gm:mat2`;
           `congruence_subgroup_0 M`]
     DIAMOND_PULLBACK_FIXES_SUBFIELD) THEN
    ASM_SIMP_TAC[GAMMAH_SUBSET_GAMMA0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring l`; `M:num`]
      X0_FULL_SUBSET_QEXP_FIELD_GAMMA0) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_dia_modl_saved_interface;;
type_invention_error := mg_dia_modl_saved_tie;;
