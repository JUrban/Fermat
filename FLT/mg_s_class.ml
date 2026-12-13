(* ========================================================================= *)
(* The class of a cusp form of weight 2 with coefficients in the functions   *)
(* on a torus set.                                                           *)
(*                                                                           *)
(* Let (xs, a, x0) be a torus set modulo m (mgs_torus_set of                 *)
(* FLT/mg_s_defs.ml: a finite set with a transitive action of GL2(Z/m)       *)
(* and a base point whose stabilizer is the diagonal matrices), n a level    *)
(* prime to m, and fw a cusp form of weight 2 on Gamma_0(n m^2). The         *)
(* functions PHI(z) = mgs_phi m n (&2) (chi_0 n) xs a x0 fw z on xs satisfy  *)
(* PHI(s z)(x) = j(s,z)^2 PHI(z)(s^-1 x) for s in Gamma_0(n), so that        *)
(*                                                                           *)
(*   mgs_cocycle m n xs a x0 fw :  s |-> the integral of PHI from i to s i   *)
(*                                                                           *)
(* is a crossed homomorphism of Gamma_0(n) with values in the functions on   *)
(* xs, on which Gamma_0(n) acts through its reduction modulo m. The main     *)
(* statements, for a submodule wt of the functions that holds all PHI(z):    *)
(*                                                                           *)
(*   MG_S_B_COCYCLE  the cocycle is a crossed homomorphism with values in wt *)
(*   MG_S_B_SHAPIRO  its value at the base point on cohcarrier_conj_lower m  *)
(*                   y, y in Gamma_0(n m^2), is m times the period of fw     *)
(*                   along y                                                 *)
(*   MG_S_B_HECKE    for a prime l not dividing n m the functions PHI of     *)
(*                   T_l fw lie in wt again, and T_l of the class of the     *)
(*                   cocycle of fw in H^1(Gamma_0(n), wt) is the class of    *)
(*                   the cocycle of T_l fw                                   *)
(*   MG_S_B_NONZERO  the cocycle of a nonzero form is not principal          *)
(*   MG_S_B_LINEAR   the cocycle is linear in the form                       *)
(*                                                                           *)
(* How the proofs go. Section 1: the period eperiod f s of FLT/              *)
(* mf_periods.ml is the difference of the values at s i and at i of any      *)
(* primitive of f on the upper half-plane; so it is linear in f without any  *)
(* invariance of f, and if f(s w) = j(s,w)^2 f'(w) the period of f along a   *)
(* product s t is the period of f along s plus the period of f' along t.     *)
(* Sections 2 and 3: with the law of PHI (MG_S_PHI_EQUIVARIANT of            *)
(* FLT/mg_s_phi.ml) this is the cocycle relation at every point of xs.       *)
(* The values lie in wt because an equivariant retraction of the functions   *)
(* onto wt (Maschke) commutes with the integral: a linear endomorphism is a  *)
(* finite combination of evaluations (MGSC_COCYCLE_HOM). Section 4: at the   *)
(* base point PHI(z) is fw(z / m), and for s = cohcarrier_conj_lower m y one *)
(* has (s z) / m = y (z / m); the substitution gives the factor m            *)
(* (MGSC_PERIOD_DILATE_CONJ). Section 5: a coboundary vanishes at the base   *)
(* point on the stabilizer of the base point, so a principal cocycle would   *)
(* make all periods of fw vanish, and then fw = 0 (MLPT_PERIOD_CLASS_NONZERO *)
(* of FLT/ml_aut_point.ml). Section 6: in the cohomology of all              *)
(* functions on xs, Shapiro's isomorphism for a torus set                    *)
(* (MLSHAP_TORUS_SET_SHAPIRO) carries T_l of the class of the cocycle of fw  *)
(* and the class of the cocycle of T_l fw both to m times the period class   *)
(* of T_l fw (MLPT_PERIOD_CLASS_HECKE), and it is injective. Section 7: an   *)
(* equivariant endomorphism e of the functions that vanishes exactly on wt   *)
(* kills the class of fw, hence the class of T_l fw; then z |-> e(PHI(m z))  *)
(* at the base point is a cusp form of level n m^2 all of whose periods      *)
(* vanish, so e(PHI) = 0 for T_l fw (MGSC_PHI_ZERO), and its PHI lies in wt. *)
(* Sections 8 and 9: H^1 of the direct summand wt injects into H^1 of all    *)
(* functions, compatibly with the Hecke operators.                           *)
(*                                                                           *)
(* The sections 1 and 8 and the two lemmas MGSC_MAP_KILL, MGSC_MAP_PRINCIPAL *)
(* are general. No new constant. The theorems                                *)
(* MGSC_HECKE_ALL, MGSC_HECKE_PHI and MG_S_B_HECKE use                       *)
(* MLSHAP_TORUS_SET_SHAPIRO of FLT/ml_aut_shapiro_prod.ml.                   *)
(*                                                                           *)
(* The needs lines below are the files that this file needs, in the order of *)
(* a fresh load. The calls of prioritize between them are chosen so that in  *)
(* a fresh load every file starts under the order of the numeral priorities  *)
(* under which a fresh load of the first of the lines FLT/                   *)
(* mg_s_typea.ml, ml_aut_point.ml, ml_aut_coeff.ml, ml_aut_shapiro_prod.ml   *)
(* that reads it starts it.                                                  *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file, which is read under prioritize_num; the interface and the flag *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_s_class_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_typea.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/heckefamily.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/heckefamt.ml";;
type_invention_error := false;;
needs "FLT/coheigenclass.ml";;
type_invention_error := false;;
needs "FLT/cohparaeis.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_coeff.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_prod.ml";;
type_invention_error := mg_s_class_saved_tie;;

let mg_s_class_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. Periods along integer matrices. The period of f along a matrix s is    *)
(* the difference of the values at s i and at i of any primitive of f on the *)
(* upper half-plane; so it is linear in f without any condition of           *)
(* invariance, and it is additive along a product s t when                   *)
(* f(s w) = j(s,w)^2 g(w): the period of f along s t is the period of f      *)
(* along s plus the period of g along t.                                     *)
(* ========================================================================= *)

let MGSC_II = prove
 (`ii IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]);;

let MGSC_EPERIOD_PRIMITIVE = prove
 (`!f p (s:int^2^2).
        f holomorphic_on upper_halfplane /\
        (!w. w IN upper_halfplane
             ==> (p has_complex_derivative f w) (at w)) /\
        fractional_linear s ii IN upper_halfplane
        ==> eperiod f s =
            p(fractional_linear s ii) - p ii`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[eperiod] THEN
  MP_TAC(SPECL [`f:complex->complex`; `cprim f`; `p:complex->complex`]
    UHP_PRIMITIVE_UNIQUE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(SPEC `f:complex->complex` CPRIM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (fun th ->
    MP_TAC(SPEC `fractional_linear s ii` th) THEN MP_TAC(SPEC `ii` th))) THEN
  ASM_REWRITE_TAC[MGSC_II] THEN CONV_TAC COMPLEX_RING);;

let MGSC_EPERIOD_EQ = prove
 (`!f f' (s:int^2^2).
        f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f z = f' z) /\
        fractional_linear s ii IN upper_halfplane
        ==> eperiod f s =
            eperiod f' s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f':complex->complex) holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `cprim f'`; `s:int^2^2`]
    MGSC_EPERIOD_PRIMITIVE) THEN
  MP_TAC(SPECL [`f':complex->complex`; `cprim f'`; `s:int^2^2`]
    MGSC_EPERIOD_PRIMITIVE) THEN
  MP_TAC(SPEC `f':complex->complex` CPRIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let MGSC_EPERIOD_LINEAR = prove
 (`!f f' c1 c2 (s:int^2^2).
        f holomorphic_on upper_halfplane /\
        f' holomorphic_on upper_halfplane /\
        fractional_linear s ii IN upper_halfplane
        ==> eperiod (\z. c1 * f z + c2 * f' z) s =
            c1 * eperiod f s +
            c2 * eperiod f' s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. c1 * (f:complex->complex) z + c2 * f' z`;
    `\z. c1 * cprim f z + c2 * cprim f' z`; `s:int^2^2`]
   MGSC_EPERIOD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL;
                   HOLOMORPHIC_ON_CONST; ETA_AX];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CPRIM_AT THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[eperiod] THEN
  CONV_TAC COMPLEX_RING);;

let MGSC_EPERIOD_CMUL = prove
 (`!f c (s:int^2^2).
        f holomorphic_on upper_halfplane /\
        fractional_linear s ii IN upper_halfplane
        ==> eperiod (\z. c * f z) s =
            c * eperiod f s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. c * (f:complex->complex) z`; `\z. c * cprim f z`; `s:int^2^2`]
   MGSC_EPERIOD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; ETA_AX];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CPRIM_AT THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[eperiod] THEN
  CONV_TAC COMPLEX_RING);;

let MGSC_EPERIOD_VSUM = prove
 (`!(fam:I->complex->complex) (c:I->complex) t (s:int^2^2).
        FINITE t /\ (!i. i IN t ==> fam i holomorphic_on upper_halfplane) /\
        fractional_linear s ii IN upper_halfplane
        ==> eperiod (\z. vsum t (\i. c i * fam i z)) s =
            vsum t (\i. c i * eperiod (fam i) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. vsum t (\i. (c:I->complex) i * (fam:I->complex->complex) i z)`;
    `\z. vsum t (\i. (c:I->complex) i *
                     cprim ((fam:I->complex->complex) i) z)`;
    `s:int^2^2`] MGSC_EPERIOD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; ETA_AX];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CPRIM_AT THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[eperiod] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB] THEN REWRITE_TAC[COMPLEX_SUB_LDISTRIB]);;

(* The function z |-> f(z / m) and its periods.                              *)
let MGSC_DILATE_HOLOMORPHIC = prove
 (`!m f. ~(m = 0) /\ f holomorphic_on upper_halfplane
         ==> (\z. f(z / Cx(&m))) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(z / Cx(&m))) = f o (\z. z / Cx(&m))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[MGSP_DIV_IN_UPPER_HALFPLANE] THEN
  REWRITE_TAC[complex_div] THEN
  SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST]);;

let MGSC_EPERIOD_DILATE = prove
 (`!m f (s:int^2^2).
        ~(m = 0) /\ f holomorphic_on upper_halfplane /\
        fractional_linear s ii IN upper_halfplane
        ==> eperiod (\z. f(z / Cx(&m))) s =
            Cx(&m) * (cprim f (fractional_linear s ii / Cx(&m)) -
                      cprim f (ii / Cx(&m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex)(z / Cx(&m))`;
    `\z. Cx(&m) * cprim f (z / Cx(&m))`; `s:int^2^2`]
   MGSC_EPERIOD_PRIMITIVE) THEN
  ASM_SIMP_TAC[MGSC_DILATE_HOLOMORPHIC] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:complex->complex)(w / Cx(&m)) =
      Cx(&m) * (f(w / Cx(&m)) * inv(Cx(&m)))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(m = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
    SUBGOAL_THEN
     `(\z. cprim f (z / Cx(&m))) = cprim f o (\z. z / Cx(&m))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [REWRITE_TAC[complex_div] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_LINEAR];
      REWRITE_TAC[] THEN MATCH_MP_TAC CPRIM_AT THEN
      ASM_SIMP_TAC[MGSP_DIV_IN_UPPER_HALFPLANE]];
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

(* The period along a product: if f(s w) = j(s,w)^2 f'(w) on the upper      *)
(* half-plane, the period of f along s t is the period of f along s plus the *)
(* period of f' along t (w |-> F(s w) is a primitive of f' when F is one of  *)
(* f).                                                                       *)
let MGSC_PERIOD_STEP = prove
 (`!f f' (s:int^2^2) (t:int^2^2).
        f holomorphic_on upper_halfplane /\
        f' holomorphic_on upper_halfplane /\
        s IN group_carrier modular_group /\
        t IN group_carrier modular_group /\
        (!w. w IN upper_halfplane
             ==> f(fractional_linear s w) =
                 automorphy_factor s w pow 2 * f' w)
        ==> eperiod f
              (group_mul modular_group s t) =
            eperiod f s +
            eperiod f' t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "law"))))) THEN
  ASSUME_TAC MGSC_II THEN
  SUBGOAL_THEN
   `fractional_linear t ii IN upper_halfplane /\
    fractional_linear s ii IN upper_halfplane /\
    fractional_linear s (fractional_linear t ii) IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear (group_mul modular_group s t) ii =
    fractional_linear s (fractional_linear t ii)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:int^2^2`; `t:int^2^2`; `ii`]
     (CONJUNCT2(CONJUNCT2(REWRITE_RULE[group_action]
        GROUP_ACTION_FRACTIONAL_LINEAR)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> (cprim f has_complex_derivative f w) (at w)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `f:complex->complex` CPRIM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> ((\w. cprim f (fractional_linear s w)) has_complex_derivative
             (f':complex->complex) w) (at w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f':complex->complex) w =
      f(fractional_linear s w) * inv(automorphy_factor s w pow 2)`
    SUBST1_TAC THENL
     [REMOVE_THEN "law" (MP_TAC o SPEC `w:complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `~(automorphy_factor s w = Cx(&0))` MP_TAC THENL
       [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN
        ASM_REWRITE_TAC[];
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\w. cprim f (fractional_linear s w)) =
      cprim f o fractional_linear s`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR_MODULAR THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `cprim f`; `group_mul modular_group s t`]
   MGSC_EPERIOD_PRIMITIVE) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `cprim f`; `s:int^2^2`]
   MGSC_EPERIOD_PRIMITIVE) THEN
  MP_TAC(ISPECL
   [`f':complex->complex`; `\w. cprim f (fractional_linear s w)`;
    `t:int^2^2`] MGSC_EPERIOD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* 2. The functions PHI of a cusp form of weight 2 on Gamma_0(n m^2) (with   *)
(* the principal character modulo n): they are holomorphic, linear in the    *)
(* form, and PHI(s z)(x) = j(s,z)^2 PHI(z)(s^-1 x) for s in Gamma_0(n).      *)
(* ========================================================================= *)

(* A torus set is finite and holds its base point.                           *)
let MGSC_TORUS = prove
 (`!m (xs:P->bool) a x0.
        mgs_torus_set m xs a x0
        ==> FINITE xs /\
            group_action (general_linear_group (integer_mod_ring m)) xs a /\
            x0 IN xs`,
  REWRITE_TAC[mgs_torus_set] THEN SIMP_TAC[]);;


(* A cusp form of weight 2 on Gamma_0(N) in the notions of the library.      *)
let MGSC_FORM = prove
 (`!N fw. cusp_form 2 (congruence_subgroup_0 N) fw
          ==> fw holomorphic_on upper_halfplane /\
              (!y t. y IN congruence_subgroup_0 N /\ t IN upper_halfplane
                     ==> modular_slash (&2) y fw t = fw t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0; IN_CUSP_FORMS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MGSC_FORM_LAW = prove
 (`!m n fw.
        ~(n = 0) /\ cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw
        ==> !y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
                  t IN upper_halfplane
                  ==> modular_slash (&2) y fw t =
                      chi_0 n (num_of_int(y$2$2 rem &n)) * fw t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_FORM) THEN
  SUBGOAL_THEN `(y:int^2^2) IN congruence_subgroup_0 n` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_0 (n * m EXP 2)` THEN
    SPEC_TAC(`y:int^2^2`,`y:int^2^2`) THEN REWRITE_TAC[GSYM SUBSET] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ZCHAR_CHI_0_GAMMA0; COMPLEX_MUL_LID]);;

(* Elements of Gamma_0(n) lie in the modular group and move i inside the     *)
(* upper half-plane.                                                         *)
let MGSC_GAMMA0_II = prove
 (`!n (s:int^2^2).
        s IN congruence_subgroup_0 n
        ==> s IN group_carrier modular_group /\
            group_inv modular_group s IN group_carrier modular_group /\
            fractional_linear s ii IN upper_halfplane`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
               MGSC_II]);;

(* The value of PHI at a point of the torus set, by the definition.          *)
let MGSC_PHI_AT = prove
 (`!m n k c (xs:P->bool) a x0 f z x.
        x IN xs
        ==> mgs_phi m n k c xs a x0 f z x =
            c(num_of_int((mgs_lift m n a x0 x)$2$2 rem &n)) *
            modular_slash k (group_inv modular_group (mgs_lift m n a x0 x))
                          (\t. f(t / Cx(&m))) z`,
  REWRITE_TAC[mgs_phi; modular_group] THEN SIMP_TAC[RESTRICTION]);;

let MGSC_PHI_HOLOMORPHIC = prove
 (`!m n k c (xs:P->bool) a x0 f x.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\
        f holomorphic_on upper_halfplane /\ x IN xs
        ==> (\z. mgs_phi m n k c xs a x0 f z x) holomorphic_on
            upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `x:P`]
   MGSP_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MGSC_GAMMA0_II o CONJUNCT1) THEN
  REWRITE_TAC[IN_MODULAR_GROUP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MGSC_PHI_AT] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
  ASM_SIMP_TAC[MGSC_DILATE_HOLOMORPHIC; INT_LT_01]);;

let MGSC_PHI_LAW = prove
 (`!m n (xs:P->bool) a x0 fw s z x.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        s IN congruence_subgroup_0 n /\ z IN upper_halfplane /\ x IN xs
        ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw (fractional_linear s z) x =
            automorphy_factor s z pow 2 *
            mgs_phi m n (&2) (chi_0 n) xs a x0 fw z
             (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                   (group_inv modular_group s)) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `&2:int`; `chi_0 n`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `fw:complex->complex`; `s:int^2^2`;
    `z:complex`; `x:P`] MG_S_PHI_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MGSC_FORM_LAW THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ZCHAR_CHI_0_GAMMA0; COMPLEX_ZPOW_NUM; COMPLEX_MUL_LID;
               modular_group]);;

let MGSC_PHI_LINEAR = prove
 (`!m n k c (xs:P->bool) a x0 f f' c1 c2 z x.
        x IN xs
        ==> mgs_phi m n k c xs a x0 (\w. c1 * f w + c2 * f' w) z x =
            c1 * mgs_phi m n k c xs a x0 f z x +
            c2 * mgs_phi m n k c xs a x0 f' z x`,
  SIMP_TAC[MGSC_PHI_AT] THEN REWRITE_TAC[MODULAR_SLASH; complex_div] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* 3. The cocycle of a cusp form of weight 2: it is linear in the form and a *)
(* crossed homomorphism of Gamma_0(n) with values in the functions on the    *)
(* torus set.                                                                *)
(* ========================================================================= *)

(* The level group Gamma_0(n) of the cohomological files.                    *)
let MGSC_GAMMA = prove
 (`!n. group_carrier
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n))))) =
       congruence_subgroup_0 n /\
       group_mul
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n))))) =
       group_mul modular_group /\
       group_inv
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n))))) =
       group_inv modular_group /\
       group_id
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n))))) =
       group_id modular_group`,
  GEN_TAC THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; CONJUNCT2 SUBGROUP_GENERATED;
              GSYM modular_group] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let MGSC_COCYCLE_AT = prove
 (`!m n (xs:P->bool) a x0 f s x.
        s IN congruence_subgroup_0 n /\ x IN xs
        ==> mgs_cocycle m n xs a x0 f s x =
            eperiod (\z. mgs_phi m n (&2) (chi_0 n) xs a x0 f z x) s`,
  SIMP_TAC[mgs_cocycle; RESTRICTION]);;

let MGSC_COCYCLE_IN_CARRIER = prove
 (`!m n (xs:P->bool) a x0 f s.
        s IN congruence_subgroup_0 n
        ==> mgs_cocycle m n xs a x0 f s IN
            group_carrier
             (FST(product_module xs (\x:P. ring_module complex_ring)))`,
  SIMP_TAC[mgs_cocycle; RESTRICTION; MGSA_IN_CARRIER]);;

let MG_S_B_LINEAR = prove
 (`!m n (xs:P->bool) a x0 fw fv c1 c2 s x.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
     cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fv /\
     s IN congruence_subgroup_0 n /\ x IN xs
     ==> mgs_cocycle m n xs a x0 (\z. c1 * fw z + c2 * fv z) s x =
         c1 * mgs_cocycle m n xs a x0 fw s x +
         c2 * mgs_cocycle m n xs a x0 fv s x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_AT; MGSC_PHI_LINEAR] THEN
  MP_TAC(ISPECL
   [`\z. mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 fw z x`;
    `\z. mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 fv z x`;
    `c1:complex`; `c2:complex`; `s:int^2^2`] MGSC_EPERIOD_LINEAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_FORM)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC MGSC_PHI_HOLOMORPHIC THEN ASM_REWRITE_TAC[]);;

(* The cocycle relation at a point.                                          *)
let MGSC_COCYCLE_STEP = prove
 (`!m n (xs:P->bool) a x0 fw s t x.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        s IN congruence_subgroup_0 n /\ t IN congruence_subgroup_0 n /\
        x IN xs
        ==> mgs_cocycle m n xs a x0 fw (group_mul modular_group s t) x =
            mgs_cocycle m n xs a x0 fw s x +
            mgs_cocycle m n xs a x0 fw t
             (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                   (group_inv modular_group s)) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_FORM) THEN
  MP_TAC(SPECL [`n:num`; `s:int^2^2`] MGSC_GAMMA0_II) THEN
  MP_TAC(SPECL [`n:num`; `t:int^2^2`] MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul modular_group s t IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:int^2^2->P->P)
      (ring_matrix_map (ring_of_int (integer_mod_ring m))
        (group_inv modular_group s)) x IN xs`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
      MGSP_RED_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_AT] THEN
  MP_TAC(ISPECL
   [`\z. mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 fw z x`;
    `\z. mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 fw z
          (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                (group_inv modular_group s)) x)`;
    `s:int^2^2`; `t:int^2^2`] MGSC_PERIOD_STEP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MGSC_PHI_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MGSC_PHI_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MGSC_PHI_LAW THEN ASM_REWRITE_TAC[]]);;

(* The cocycle with values in all functions on the torus set.                *)
let MGSC_COCYCLE_ALL = prove
 (`!m n (xs:P->bool) a x0 fw.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw
        ==> mgs_cocycle m n xs a x0 fw IN
            crossed_homomorphisms
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h n
                 (group_carrier(unit_group(integer_mod_ring n)))))
             (product_module xs (\x:P. ring_module complex_ring))
             (ml_red_act m (mgs_fun_act m a xs))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; MGSC_GAMMA] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[mgs_cocycle; RESTRICTION_IN_EXTENSIONAL];
    SIMP_TAC[MGSC_COCYCLE_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul modular_group s t IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    PERMUTATION_MODULE_EQ) THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_IN_CARRIER] THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER; ml_red_act] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; MGSA_FUN_ACT; COMPLEX_RING_CLAUSES] THEN
  MP_TAC(SPEC `m:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
  DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC MGSC_COCYCLE_STEP THEN ASM_REWRITE_TAC[]);;

(* A linear endomorphism of the functions commutes with the integral: the    *)
(* value of e at the cocycle is the period of z |-> e(PHI(z)).               *)
let MGSC_COCYCLE_HOM = prove
 (`!m n (xs:P->bool) a x0 f e s y.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\
        f holomorphic_on upper_halfplane /\
        module_homomorphism complex_ring
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring)) e /\
        s IN congruence_subgroup_0 n /\ y IN xs
        ==> e (mgs_cocycle m n xs a x0 f s) y =
            eperiod (\z. e (mgs_phi m n (&2) (chi_0 n) xs a x0 f z) y) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  MP_TAC(ISPECL
   [`xs:P->bool`; `e:(P->complex)->(P->complex)`;
    `mgs_cocycle m n (xs:P->bool) a x0 f s`; `y:P`] MGSA_HOM_EXPAND) THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(\z. (e:(P->complex)->(P->complex))
           (mgs_phi m n (&2) (chi_0 n) xs a x0 f z) y) =
    (\z. vsum xs
          (\x. e (RESTRICTION xs (\w. if w = x then Cx(&1) else Cx(&0))) y *
               mgs_phi m n (&2) (chi_0 n) xs a x0 f z x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    MP_TAC(ISPECL
     [`xs:P->bool`; `e:(P->complex)->(P->complex)`;
      `mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 f z`; `y:P`]
     MGSA_HOM_EXPAND) THEN
    ASM_REWRITE_TAC[MGSA_PHI_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(x:P) (z:complex). mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 f z x`;
    `\x:P. (e:(P->complex)->(P->complex))
            (RESTRICTION xs (\w. if w = x then Cx(&1) else Cx(&0))) y`;
    `xs:P->bool`; `s:int^2^2`] MGSC_EPERIOD_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      MATCH_MP_TAC MGSC_PHI_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[MGSC_GAMMA0_II]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[MGSC_COCYCLE_AT] THEN
  CONV_TAC COMPLEX_RING);;

(* If the functions PHI(z) lie in a submodule, so do the values of the       *)
(* cocycle: an equivariant retraction onto the submodule fixes them.         *)
let MGSC_COCYCLE_IN = prove
 (`!m n (xs:P->bool) a x0 f wt s.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\
        f holomorphic_on upper_halfplane /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 f z IN wt) /\
        s IN congruence_subgroup_0 n
        ==> mgs_cocycle m n xs a x0 f s IN wt`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`] MGSA_RETRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(P->complex)->(P->complex)`
   (CONJUNCTS_THEN2
     (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[group_module_homomorphism])
     (CONJUNCTS_THEN2 (LABEL_TAC "rin") (LABEL_TAC "rid")))) THEN
  SUBGOAL_THEN
   `mgs_cocycle m n (xs:P->bool) a x0 f s =
    r (mgs_cocycle m n xs a x0 f s)`
  SUBST1_TAC THENL
   [ALL_TAC;
    USE_THEN "rin" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MGSC_COCYCLE_IN_CARRIER]] THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    PERMUTATION_MODULE_EQ) THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_IN_CARRIER] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `mgs_cocycle m n (xs:P->bool) a x0 f s` o
      CONJUNCT1 o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
    ASM_SIMP_TAC[MGSC_COCYCLE_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `y:P` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `f:complex->complex`; `r:(P->complex)->(P->complex)`; `s:int^2^2`;
    `y:P`] MGSC_COCYCLE_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_AT] THEN
  MATCH_MP_TAC MGSC_EPERIOD_EQ THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MGSC_PHI_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    AP_THM_TAC THEN USE_THEN "rid" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[MGSC_GAMMA0_II]]);;

let MG_S_B_COCYCLE = prove
 (`!m n (xs:P->bool) a x0 fw wt.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
     group_submodule complex_ring (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module complex_ring))
       (mgs_fun_act m a xs) wt /\
     (!z. z IN upper_halfplane
          ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt)
     ==> mgs_cocycle m n xs a x0 fw IN
         crossed_homomorphisms (subgroup_generated (special_linear_group
           integer_ring) (cohcarrier_gamma_h (n)
           (group_carrier(unit_group(integer_mod_ring (n))))))
           (subgroup_generated (FST(product_module xs (\x:P. ring_module
           complex_ring))) wt,SND(product_module xs (\x:P. ring_module
           complex_ring)))
           (ml_red_act m (mgs_fun_act m a xs))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`] MGSC_COCYCLE_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP MGSC_FORM) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; FST; MGSC_GAMMA;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC MGSC_COCYCLE_IN THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 4. The value of the cocycle at the base point on the stabilizer of the    *)
(* base point. For y in Gamma_0(n m^2) the matrix cohcarrier_conj_lower m y  *)
(* = diag(m,1) y diag(m,1)^-1 lies in Gamma_0(n), is diagonal modulo m, and  *)
(* (s z) / m = y (z / m) for it; as PHI(z) at the base point is fw(z / m),   *)
(* the value there is m times the period of fw along y.                      *)
(* ========================================================================= *)

let MGSC_CONJ_LOWER = prove
 (`!m n (y:int^2^2).
        ~(m = 0) /\ y IN congruence_subgroup_0 (n * m EXP 2)
        ==> cohcarrier_conj_lower m y IN congruence_subgroup_0 n /\
            &m divides (cohcarrier_conj_lower m y)$1$2 /\
            &m divides (cohcarrier_conj_lower m y)$2$1 /\
            !z. z IN upper_halfplane
                ==> fractional_linear (cohcarrier_conj_lower m y) z /
                    Cx(&m) =
                    fractional_linear y (z / Cx(&m))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
              RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?q:int. c1 = &m * q /\ &n divides q /\ &m divides q`
  (X_CHOOSE_THEN `q:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))
  THENL
   [UNDISCH_TAC `&(n * m EXP 2) divides (c1:int)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
    EXISTS_TAC `&n * &m * k:int` THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC INT_RING; CONV_TAC INTEGER_RULE; CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN `a1 * d1 - (b1 * &m) * q = &1:int` ASSUME_TAC THENL
   [UNDISCH_TAC `a1 * d1 - b1 * &m * q = &1:int` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_mul_th; int_of_num_th; CX_MUL] THEN
  MP_TAC(SPECL [`ring_mat2 a1 (b1 * &m) q d1:int^2^2`; `z:complex`]
    AUTOMORPHY_FACTOR_NONZERO) THEN
  ASM_REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; INTEGER_MATRIX_DET_MAT2;
                  GSYM IN_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&m) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* The periods of z |-> fw(z / m) along cohcarrier_conj_lower m y.           *)
let MGSC_PERIOD_DILATE_CONJ = prove
 (`!m n fw (y:int^2^2).
        ~(m = 0) /\ cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        y IN congruence_subgroup_0 (n * m EXP 2)
        ==> eperiod (\z. fw(z / Cx(&m)))
              (cohcarrier_conj_lower m y) =
            Cx(&m) * eperiod fw y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `y:int^2^2`] MGSC_CONJ_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `ii` o CONJUNCT2 o CONJUNCT2)) THEN
  REWRITE_TAC[MGSC_II] THEN DISCH_THEN(LABEL_TAC "fl") THEN
  MP_TAC(SPECL [`n:num`; `cohcarrier_conj_lower m y`] MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_FORM) THEN
  MP_TAC(SPECL
   [`m:num`; `fw:complex->complex`; `cohcarrier_conj_lower m y`]
   MGSC_EPERIOD_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN USE_THEN "fl" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL
   [`n * m EXP 2`; `fw:complex->complex`;
    `(y:int^2^2)`]
   CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `fw:complex->complex` CPRIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`fw:complex->complex`; `cprim fw`;
    `(y:int^2^2)`; `ii / Cx(&m)`]
   EPERIOD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MGSP_DIV_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[MGSC_II]);;

let MG_S_B_SHAPIRO = prove
 (`!m n (xs:P->bool) a x0 fw y.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
     y IN congruence_subgroup_0 (n * m EXP 2)
     ==> mgs_cocycle m n xs a x0 fw (cohcarrier_conj_lower m y) x0 =
         Cx(&m) * eperiod fw y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `y:int^2^2`] MGSC_CONJ_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`n:num`; `cohcarrier_conj_lower m y`] MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_FORM) THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_AT] THEN
  MP_TAC(ISPECL
   [`\z. mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 fw z x0`;
    `\z. (fw:complex->complex)(z / Cx(&m))`;
    `cohcarrier_conj_lower m y`] MGSC_EPERIOD_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MGSC_PHI_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MGSA_PHI_BASE THEN
      ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
      MATCH_MP_TAC MGSC_FORM_LAW THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MGSC_PERIOD_DILATE_CONJ THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. The class of the cocycle. A coboundary s |-> s v - v vanishes at the   *)
(* base point on the stabilizer of the base point; so the cocycle of a       *)
(* nonzero cusp form is not principal: its values there are m times the      *)
(* periods of the form, and these do not all vanish.                         *)
(* ========================================================================= *)

let MGSC_DIV_AT = prove
 (`!(xs:P->bool) u v x.
        x IN xs
        ==> group_div (FST(product_module xs (\x:P. ring_module complex_ring)))
                      u v x = u x - v x`,
  REWRITE_TAC[group_div; PERMUTATION_MODULE_OPERATIONS;
              COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  CONV_TAC COMPLEX_RING);;

let MGSC_STAB_FIX = prove
 (`!m n (xs:P->bool) a x0 (y:int^2^2).
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\
        y IN congruence_subgroup_0 (n * m EXP 2)
        ==> a (group_inv (general_linear_group (integer_mod_ring m))
                (ring_matrix_map (ring_of_int (integer_mod_ring m))
                  (cohcarrier_conj_lower m y))) x0 = x0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `y:int^2^2`] MGSC_CONJ_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `cohcarrier_conj_lower m y`] MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `cohcarrier_conj_lower m y` o el 3 o
    CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `xs:P->bool`; `a:int^2^2->P->P`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (cohcarrier_conj_lower m y):int^2^2`; `x0:P`] GROUP_ACTION_LINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MLCOEFF_RED_IN_GL THEN ASM_REWRITE_TAC[GSYM modular_group]);;

let MGSC_COBOUNDARY_BASE = prove
 (`!m n (xs:P->bool) a x0 (v:P->complex) (y:int^2^2).
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\
        y IN congruence_subgroup_0 (n * m EXP 2)
        ==> group_div (FST(product_module xs (\x:P. ring_module complex_ring)))
              (ml_red_act m (mgs_fun_act m a xs) (cohcarrier_conj_lower m y)
                 v)
              v x0 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  ASM_SIMP_TAC[MGSC_DIV_AT; ml_red_act; MGSA_FUN_ACT] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `y:int^2^2`] MGSC_STAB_FIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let MG_S_B_NONZERO = prove
 (`!m n (xs:P->bool) a x0 fw wt.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
     group_submodule complex_ring (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module complex_ring))
       (mgs_fun_act m a xs) wt /\
     (!z. z IN upper_halfplane
          ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt) /\
     ~(!z. z IN upper_halfplane ==> fw z = Cx(&0))
     ==> ~(mgs_cocycle m n xs a x0 fw IN
           principal_crossed_homomorphisms (subgroup_generated
             (special_linear_group integer_ring) (cohcarrier_gamma_h (n)
             (group_carrier(unit_group(integer_mod_ring (n))))))
             (subgroup_generated (FST(product_module xs (\x:P. ring_module
             complex_ring))) wt,SND(product_module xs (\x:P. ring_module
             complex_ring)))
             (ml_red_act m (mgs_fun_act m a xs)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`; `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PRINCIPAL_CROSSED_HOMOMORPHISMS_ALT) THEN
  ASM_REWRITE_TAC[FST; GROUP_DIV_SUBGROUP_GENERATED; MGSC_GAMMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:P->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pr"))) THEN
  MP_TAC(SPECL [`n * m EXP 2`; `fw:complex->complex`]
    MLPT_PERIOD_CLASS_NONZERO) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`; `y:int^2^2`] MG_S_B_SHAPIRO) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `y:int^2^2`] MGSC_CONJ_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "pr" (MP_TAC o SPEC `cohcarrier_conj_lower m y`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `v:P->complex`; `y:int^2^2`] MGSC_COBOUNDARY_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~(m = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* 6. The Hecke operators. In the cohomology with values in all functions    *)
(* on the torus set, T_l of the class of the cocycle of fw is the class of   *)
(* the cocycle of T_l fw: Shapiro's isomorphism carries both to m times the  *)
(* period class of T_l fw, and it is injective.                              *)
(* ========================================================================= *)

(* The Hecke operator on a multiple of the period class.                     *)
let MGSC_PERIOD_HECKE_SCALED = prove
 (`!N l c fw.
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) fw /\ prime l /\
            ~(l divides N)
        ==> cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l
              (ring_module complex_ring)
              (RESTRICTION (congruence_subgroup_0 N)
                (\y:int^2^2.
                    c *
                    eperiod fw y)) =
            RESTRICTION (congruence_subgroup_0 N)
              (\y:int^2^2.
                  c * eperiod (hecke l 2 fw) y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_FORM) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (hecke l 2 fw)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP MGSC_FORM) THEN
  SUBGOAL_THEN
   `RESTRICTION (congruence_subgroup_0 N)
     (\y:int^2^2. c * eperiod fw y) =
    RESTRICTION (congruence_subgroup_0 N)
     (eperiod (\z. c * fw z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:int^2^2` THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MGSC_EPERIOD_CMUL THEN ASM_MESON_TAC[MGSC_GAMMA0_II];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `congruence_subgroup_0 N` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_hecke_t; COHCARRIER_GAMMA_H_TOP;
                RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`N:num`; `l:num`; `\z. c * (fw:complex->complex) z`; `y:int^2^2`]
   MLPT_PERIOD_CLASS_HECKE) THEN
  ASM_SIMP_TAC[CUSP_FORM_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; HECKE_CMUL] THEN
  MATCH_MP_TAC MGSC_EPERIOD_CMUL THEN ASM_MESON_TAC[MGSC_GAMMA0_II]);;

(* The image of the cocycle under the map of Shapiro's lemma.                *)
let MGSC_SHAPIRO_VALUE = prove
 (`!m n (xs:P->bool) a x0 fw.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw
        ==> RESTRICTION
             (cohcarrier_gamma_h (n * m EXP 2)
               (group_carrier(unit_group(integer_mod_ring (n * m EXP 2)))))
             (\y. mgs_cocycle m n xs a x0 fw (cohcarrier_conj_lower m y) x0) =
            RESTRICTION (congruence_subgroup_0 (n * m EXP 2))
             (\y:int^2^2.
                 Cx(&m) *
                 eperiod fw y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC MG_S_B_SHAPIRO THEN ASM_REWRITE_TAC[]);;

(* The class of the cocycle in the cohomology of all functions.              *)
let MGSC_CLASS_IN = prove
 (`!m n (xs:P->bool) a x0 fw.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw
        ==> hcoh_h1pi
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h n
                 (group_carrier(unit_group(integer_mod_ring n)))))
             (product_module xs (\x:P. ring_module complex_ring))
             (ml_red_act m (mgs_fun_act m a xs))
             (mgs_cocycle m n xs a x0 fw) IN
            group_carrier
             (FST(ml_h1_coeff n
                   (group_carrier(unit_group(integer_mod_ring n))) m
                   (product_module xs (\x:P. ring_module complex_ring))
                   (mgs_fun_act m a xs)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_h1_coeff] THEN
  MATCH_MP_TAC MLCOEFF_H1PI_IN THEN EXISTS_TAC `complex_ring` THEN
  ASM_SIMP_TAC[MGSC_COCYCLE_ALL] THEN
  MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN REWRITE_TAC[ml_coeff_module] THEN
  MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
  ASM_REWRITE_TAC[]);;

let MGSC_HECKE_ALL = prove
 (`!m n (xs:P->bool) a x0 fw l.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        prime l /\ ~(l divides n * m)
        ==> ml_hecke_coeff n (group_carrier(unit_group(integer_mod_ring n))) m
              (product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs) l
              (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (product_module xs (\x:P. ring_module complex_ring))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 fw)) =
            hcoh_h1pi
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h n
                 (group_carrier(unit_group(integer_mod_ring n)))))
             (product_module xs (\x:P. ring_module complex_ring))
             (ml_red_act m (mgs_fun_act m a xs))
             (mgs_cocycle m n xs a x0 (hecke l 2 fw))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n * m EXP 2 = 0) /\ ~(l divides n * m EXP 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
      (hecke l 2 fw)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`] MGSC_CLASS_IN) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `hecke l 2 fw`] MGSC_CLASS_IN) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`] MGSC_COCYCLE_ALL) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `hecke l 2 fw`] MGSC_COCYCLE_ALL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `complex_ring`] MLSHAP_TORUS_SET_SHAPIRO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ph:((int^2^2->P->complex)->bool)->int^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "iso")
     (CONJUNCTS_THEN2 (LABEL_TAC "map") (LABEL_TAC "hk")))) THEN
  USE_THEN "iso" (MATCH_MP_TAC o last o CONJUNCTS o
    REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `n:num`;
      `group_carrier(unit_group(integer_mod_ring n))`; `m:num`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->P->complex`;
      `l:num`] MLCOEFF_HECKE_ENDO) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ml_coeff_module] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o
        MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "hk" (MP_TAC o SPECL
   [`l:num`;
    `hcoh_h1pi
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (product_module xs (\x:P. ring_module complex_ring))
      (ml_red_act m (mgs_fun_act m a xs))
      (mgs_cocycle m n xs a x0 fw)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "map" (MP_TAC o SPEC `mgs_cocycle m n (xs:P->bool) a x0 fw`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "map" (MP_TAC o SPEC
   `mgs_cocycle m n (xs:P->bool) a x0 (hecke l 2 fw)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[MGSC_SHAPIRO_VALUE] THEN
  MATCH_MP_TAC MGSC_PERIOD_HECKE_SCALED THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 7. The functions PHI of T_l fw lie again in the submodule. For an         *)
(* equivariant endomorphism e of the functions on the torus set and a cusp   *)
(* form f, g(z) = e(PHI_f(m z)) at the base point is a cusp form of level    *)
(* n m^2 (the statement MGSA_G_FORM of the file of Proposition A, for a      *)
(* cusp form in the place of a newform; the proof is the same). If the       *)
(* cocycle s |-> e(c(s)) of a cusp form of weight 2 is principal, the        *)
(* periods of g vanish, so g = 0 and e(PHI(z)) = 0 for all z.                *)
(* ========================================================================= *)

let MGSC_G_FORM = prove
 (`!m n k c (xs:P->bool) a x0 f e.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN cusp_forms k (congruence_subgroup_1 (n * m EXP 2)) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e
        ==> (\z. e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0) IN
            cusp_forms k (congruence_subgroup_1 (n * m EXP 2)) /\
            (!y z. y IN congruence_subgroup_0 (n * m EXP 2) /\
                   z IN upper_halfplane
                   ==> modular_slash k y
                         (\z. e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0)
                         z =
                       c(num_of_int(y$2$2 rem &n)) *
                       e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (LABEL_TAC "ehom")))))))) THEN
  SUBGOAL_THEN
   `!y z. y IN congruence_subgroup_0 (n * m EXP 2) /\ z IN upper_halfplane
          ==> modular_slash k y
                (\z. e (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z))
                       x0) z =
              c(num_of_int(y$2$2 rem &n)) *
              e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0`
  (LABEL_TAC "glaw") THENL
   [MAP_EVERY X_GEN_TAC [`y:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n * m:num`; `m:num`; `y:int^2^2`] MGSA_DILATION_CONJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_0 (n * m EXP 2)` THEN
      REWRITE_TAC[EXP_2; MULT_ASSOC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "y22")
       (CONJUNCTS_THEN2 (LABEL_TAC "mat")
         (MP_TAC o ISPECL
           [`k:int`;
            `\w. (e:(P->complex)->(P->complex))
                   (mgs_phi m n k c (xs:P->bool) a x0 f w) x0`;
            `z:complex`])))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `Cx(&m) * z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(y':int^2^2) IN congruence_subgroup_0 n /\
      &m divides y'$1$2 /\ &m divides y'$2$1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `(y':int^2^2) IN congruence_subgroup_0 (n * m)` THEN
        REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; GSYM INT_OF_NUM_MUL] THEN
        MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
        CONV_TAC INTEGER_RULE;
        USE_THEN "mat" (SUBST1_TAC o MATCH_MP MGSA_DIAG_CONJ_12) THEN
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `(y':int^2^2) IN congruence_subgroup_0 (n * m)` THEN
        REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; GSYM INT_OF_NUM_MUL] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
      `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
      `e:(P->complex)->(P->complex)`; `y':int^2^2`; `Cx(&m) * z`]
     MGSA_H_LAW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "y22" SUBST1_TAC THEN
    SUBGOAL_THEN
     `~(complex_zpow (automorphy_factor y' (Cx(&m) * z)) k = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[COMPLEX_ZPOW_EQ_0; DE_MORGAN_THM] THEN DISJ1_TAC THEN
      MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
      UNDISCH_TAC `(y':int^2^2) IN congruence_subgroup_0 n` THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP; INT_OF_NUM_EQ;
               ARITH];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  USE_THEN "tor" (ASSUME_TAC o el 0 o CONJUNCTS o
    REWRITE_RULE[mgs_torus_set]) THEN
  USE_THEN "ehom" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[group_module_homomorphism]) THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
  SUBGOAL_THEN
   `(\z. e (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z)) (x0:P)) IN
    cusp_forms k {}`
  (LABEL_TAC "c0") THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC
     `\z. vsum (xs:P->bool)
           (\x. (e (RESTRICTION xs (\w:P. if w = x then Cx(&1) else Cx(&0)))
                   (x0:P) *
                 c(num_of_int((mgs_lift m n a x0 x)$2$2 rem &n))) *
                modular_slash k
                  (group_inv modular_group (mgs_lift m n a x0 x))
                  (\t. f(t / Cx(&m))) (Cx(&m) * z))` THEN
    REWRITE_TAC[EMPTY_SUBSET] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:int`; `{}:int^2^2->bool`;
        `\(x:P) (z:complex).
             (e (RESTRICTION xs (\w:P. if w = x then Cx(&1) else Cx(&0)))
                (x0:P) *
              c(num_of_int((mgs_lift m n a x0 x)$2$2 rem &n))) *
             modular_slash k
               (group_inv modular_group (mgs_lift m n a x0 x))
               (\t. f(t / Cx(&m))) (Cx(&m) * z)`;
        `xs:P->bool`] CUSP_FORMS_VSUM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      MATCH_MP_TAC CUSP_FORMS_CMUL THEN
      MATCH_MP_TAC MGSA_SLASH_CUSP THEN
      EXISTS_TAC `congruence_subgroup_1 (n * m EXP 2)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_INV THEN
      MP_TAC(ISPECL
       [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `x:P`]
       MGSP_LIFT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`xs:P->bool`; `e:(P->complex)->(P->complex)`;
      `mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z)`; `x0:P`]
     MGSA_HOM_EXPAND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MGSA_PHI_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    REWRITE_TAC[mgs_phi] THEN
    ASM_REWRITE_TAC[RESTRICTION; GSYM modular_group] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "glaw" ACCEPT_TAC] THEN
  USE_THEN "c0" (STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_CUSP_FORMS; NOT_IN_EMPTY]) THEN
  ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN
  MAP_EVERY X_GEN_TAC [`y:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "glaw" (MP_TAC o SPECL [`y:int^2^2`; `z:complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_1 (n * m EXP 2)` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1; IN_CONGRUENCE_SUBGROUP_0];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `c(num_of_int((y:int^2^2)$2$2 rem &n)) = Cx(&1)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(c:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_1 (n * m EXP 2)` THEN
      REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1; GSYM INT_OF_NUM_MUL] THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_1]];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* Between the cusp forms of weight 2 on Gamma_0(N) and the forms on         *)
(* Gamma_1(N) that are invariant under Gamma_0(N).                           *)
let MGSC_LEVEL_SUBSET = prove
 (`!m n (y:int^2^2).
        y IN congruence_subgroup_0 (n * m EXP 2)
        ==> y IN congruence_subgroup_0 n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[GSYM SUBSET] THEN
  REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET] THEN CONV_TAC NUMBER_RULE);;

let MGSC_FORM_GAMMA1 = prove
 (`!N fw. cusp_form 2 (congruence_subgroup_0 N) fw
          ==> fw IN cusp_forms (&2) (congruence_subgroup_1 N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0; IN_CUSP_FORMS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`u:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(u:int^2^2) IN congruence_subgroup_1 N` THEN
  SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1; IN_CONGRUENCE_SUBGROUP_0]);;

let MGSC_GAMMA0_FORM = prove
 (`!N f. f IN cusp_forms (&2) (congruence_subgroup_1 N) /\
         (!y z. y IN congruence_subgroup_0 N /\ z IN upper_halfplane
                ==> modular_slash (&2) y f z = f z)
         ==> cusp_form 2 (congruence_subgroup_0 N) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0; IN_CUSP_FORMS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* If the cocycle s |-> e(c(s)) is principal, then e(PHI(z)) = 0.            *)
let MGSC_PHI_ZERO = prove
 (`!m n (xs:P->bool) a x0 fw e v.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e /\
        (!s. s IN congruence_subgroup_0 n
             ==> e (mgs_cocycle m n xs a x0 fw s) =
                 group_div
                  (FST(product_module xs (\x:P. ring_module complex_ring)))
                  (ml_red_act m (mgs_fun_act m a xs) s v) v)
        ==> !z x. z IN upper_halfplane /\ x IN xs
                  ==> e (mgs_phi m n (&2) (chi_0 n) xs a x0 fw z) x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ehom")
      (LABEL_TAC "pr"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_FORM) THEN
  USE_THEN "ehom" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[group_module_homomorphism]) THEN
  SUBGOAL_THEN `~(n * m EXP 2 = 0) /\ ~(Cx(&m) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `fw:complex->complex`] MGSC_FORM_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "law") THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `&2:int`; `chi_0 n`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `fw:complex->complex`;
    `e:(P->complex)->(P->complex)`] MGSC_G_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
    MATCH_MP_TAC MGSC_FORM_GAMMA1 THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "glaw"))] THEN
  USE_THEN "g1" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[IN_CUSP_FORMS]) THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
      (\z. (e:(P->complex)->(P->complex))
             (mgs_phi m n (&2) (chi_0 n) xs a x0 fw (Cx(&m) * z)) x0)`
  (LABEL_TAC "gcusp") THENL
   [MATCH_MP_TAC MGSC_GAMMA0_FORM THEN
    CONJ_TAC THENL [USE_THEN "g1" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    REMOVE_THEN "glaw" (MP_TAC o SPECL [`y:int^2^2`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGSC_LEVEL_SUBSET) THEN
    ASM_SIMP_TAC[ZCHAR_CHI_0_GAMMA0; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:int^2^2.
        y IN congruence_subgroup_0 (n * m EXP 2)
        ==> eperiod
             (\z. (e:(P->complex)->(P->complex))
                    (mgs_phi m n (&2) (chi_0 n) xs a x0 fw (Cx(&m) * z)) x0)
             y = Cx(&0)`
  (LABEL_TAC "per") THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `y:int^2^2`] MGSC_CONJ_LOWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`n:num`; `cohcarrier_conj_lower m y`] MGSC_GAMMA0_II) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`;
      `\z. (e:(P->complex)->(P->complex))
             (mgs_phi m n (&2) (chi_0 n) xs a x0 fw (Cx(&m) * z)) x0`;
      `y:int^2^2`] MGSC_PERIOD_DILATE_CONJ) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\z. (e:(P->complex)->(P->complex))
             (mgs_phi m n (&2) (chi_0 n) xs a x0 fw
                (Cx(&m) * z / Cx(&m))) x0`;
      `\z. (e:(P->complex)->(P->complex))
             (mgs_phi m n (&2) (chi_0 n) xs a x0 fw z) x0`;
      `cohcarrier_conj_lower m y`] MGSC_EPERIOD_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`m:num`;
          `\z. (e:(P->complex)->(P->complex))
                 (mgs_phi m n (&2) (chi_0 n) xs a x0 fw (Cx(&m) * z)) x0`]
         MGSC_DILATE_HOLOMORPHIC) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_DIV_LMUL];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `fw:complex->complex`; `e:(P->complex)->(P->complex)`;
      `cohcarrier_conj_lower m y`; `x0:P`] MGSC_COCYCLE_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "pr" (MP_TAC o SPEC `cohcarrier_conj_lower m y`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `v:P->complex`; `y:int^2^2`] MGSC_COBOUNDARY_BASE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~(Cx(&m) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (e:(P->complex)->(P->complex))
              (mgs_phi m n (&2) (chi_0 n) xs a x0 fw (Cx(&m) * z)) x0 =
            Cx(&0)`
  (LABEL_TAC "gz") THENL
   [MP_TAC(SPECL
     [`n * m EXP 2`;
      `\z. (e:(P->complex)->(P->complex))
             (mgs_phi m n (&2) (chi_0 n) xs a x0 fw (Cx(&m) * z)) x0`]
     MLPT_PERIOD_CLASS_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(q ==> F) ==> (~p ==> q) ==> p`) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[] THEN USE_THEN "per" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `x:P`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `x:P`]
   MGSP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(SPECL [`n:num`; `s:int^2^2`] MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `fractional_linear (group_inv modular_group (s:int^2^2)) z IN
    upper_halfplane /\
    fractional_linear s (fractional_linear (group_inv modular_group s) z) =
    z`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_INV; GROUP_INV;
                 FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `&2:int`; `chi_0 n`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `fw:complex->complex`;
    `e:(P->complex)->(P->complex)`; `s:int^2^2`;
    `fractional_linear (group_inv modular_group (s:int^2^2)) z`]
   MGSA_HOM_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(e:(P->complex)->(P->complex))
      (mgs_phi m n (&2) (chi_0 n) xs a x0 fw
        (fractional_linear (group_inv modular_group (s:int^2^2)) z)) x0 =
    Cx(&0)`
  SUBST1_TAC THENL
   [REMOVE_THEN "gz" (MP_TAC o SPEC
     `fractional_linear (group_inv modular_group (s:int^2^2)) z /
      Cx(&m)`) THEN
    ASM_SIMP_TAC[MGSP_DIV_IN_UPPER_HALFPLANE; COMPLEX_DIV_LMUL];
    REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* Two general facts on the map of the first cohomology induced by an        *)
(* equivariant endomorphism e: if e kills the values of a crossed            *)
(* homomorphism, it kills its class; and if it kills the class of f, then e  *)
(* o f is principal.                                                         *)
let MGSC_MAP_KILL = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) (e:B->B) f.
        group_module r G M act /\
        group_module_homomorphism r G (M,M) (act,act) e /\
        f IN crossed_homomorphisms G M act /\
        (!s. s IN group_carrier G ==> e (f s) = group_id(FST M))
        ==> hcoh_h1_map G M act e (hcoh_h1pi G M act f) =
            group_id(FST(hcoh_h1_space G M act))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `act:K->B->B`; `e:B->B`; `f:K->B`]
   MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `RESTRICTION (group_carrier G) (\s:K. (e:B->B) (f s))`]
   MLCOEFF_H1PI_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `group_id(FST(M:B group#(A->B->B)))` THEN
  REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `(act:K->B->B) s (group_id(FST(M:B group#(A->B->B)))) = group_id(FST M)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `s:K` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP MODULE_HOMOMORPHISM_CLAUSES);
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
    REWRITE_TAC[GROUP_ID]]);;

let MGSC_MAP_PRINCIPAL = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) (e:B->B) f.
        group_module r G M act /\
        group_module_homomorphism r G (M,M) (act,act) e /\
        f IN crossed_homomorphisms G M act /\
        hcoh_h1_map G M act e (hcoh_h1pi G M act f) =
        group_id(FST(hcoh_h1_space G M act))
        ==> ?v. v IN group_carrier(FST M) /\
                !s. s IN group_carrier G
                    ==> e (f s) = group_div (FST M) (act s v) v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `act:K->B->B`; `e:B->B`; `f:K->B`]
   MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `RESTRICTION (group_carrier G) (\s:K. (e:B->B) (f s))`]
   MLCOEFF_H1PI_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:K`) THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* An equivariant endomorphism of the functions that vanishes exactly on a   *)
(* given submodule: u |-> u - r(u), r an equivariant retraction (Maschke).   *)
let MGSC_KILL = prove
 (`!m (xs:P->bool) a x0 wt.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt
        ==> ?e. group_module_homomorphism complex_ring
                  (general_linear_group (integer_mod_ring m))
                  (product_module xs (\x:P. ring_module complex_ring),
                   product_module xs (\x:P. ring_module complex_ring))
                  (mgs_fun_act m a xs,mgs_fun_act m a xs) e /\
                (!u. u IN wt
                     ==> e u =
                         group_id
                          (FST(product_module xs
                                (\x:P. ring_module complex_ring)))) /\
                (!u. u IN group_carrier
                           (FST(product_module xs
                                 (\x:P. ring_module complex_ring))) /\
                     (!x. x IN xs ==> e u x = Cx(&0))
                     ==> u IN wt)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`] MGSA_RETRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(P->complex)->(P->complex)`
   (CONJUNCTS_THEN2 (LABEL_TAC "rhom")
     (CONJUNCTS_THEN2 (LABEL_TAC "rin") (LABEL_TAC "rid")))) THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSA_FUN_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `\u. group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
          u
          (SND(product_module xs (\x:P. ring_module complex_ring))
             (--Cx(&1)) ((r:(P->complex)->(P->complex)) u))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_GROUP_MUL THEN
    ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
    SUBGOAL_THEN
     `(\u. SND(product_module xs (\x:P. ring_module complex_ring))
            (--Cx(&1)) ((r:(P->complex)->(P->complex)) u)) =
      SND(product_module xs (\x:P. ring_module complex_ring)) (--Cx(&1)) o r`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`product_module xs (\x:P. ring_module complex_ring)`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->P->complex`]
    THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_SMUL THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    X_GEN_TAC `u:P->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `u:P->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `u = (r:(P->complex)->(P->complex)) u` SUBST1_TAC THENL
     [ALL_TAC; USE_THEN "rin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
      PERMUTATION_MODULE_EQ) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "rhom" (MP_TAC o SPEC `u:P->complex` o CONJUNCT1 o
        MATCH_MP MODULE_HOMOMORPHISM_CLAUSES o CONJUNCT1 o
        REWRITE_RULE[group_module_homomorphism]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:P`) THEN
    ASM_REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN CONV_TAC COMPLEX_RING]);;

let MGSC_HECKE_PHI = prove
 (`!m n (xs:P->bool) a x0 fw wt l.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
     cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
     group_submodule complex_ring (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module complex_ring))
       (mgs_fun_act m a xs) wt /\
     (!z. z IN upper_halfplane
          ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt) /\
     prime l /\ ~(l divides n * m)
     ==> !z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 (hecke l 2 fw) z IN wt`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`] MGSC_KILL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(P->complex)->(P->complex)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ehom")
     (CONJUNCTS_THEN2 (LABEL_TAC "ekill") (LABEL_TAC "ein")))) THEN
  USE_THEN "ein" MATCH_MP_TAC THEN REWRITE_TAC[MGSA_PHI_IN_CARRIER] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l divides n * m EXP 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_DIVPROD; PRIME_DIVEXP]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
      (hecke l 2 fw)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n * m EXP 2`; `fw:complex->complex`] MGSC_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSA_FUN_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[GSYM ml_coeff_module] th) THEN
    ASSUME_TAC(MATCH_MP MLCOEFF_GROUP_MODULE
     (REWRITE_RULE[GSYM ml_coeff_module] th))) THEN
  USE_THEN "ehom" (ASSUME_TAC o MATCH_MP MLCOEFF_GROUP_MODULE_HOMOMORPHISM)
  THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`] MGSC_COCYCLE_ALL) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `hecke l 2 fw`] MGSC_COCYCLE_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `hcoh_h1_map
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (product_module xs (\x:P. ring_module complex_ring))
      (ml_red_act m (mgs_fun_act m a xs)) e
      (hcoh_h1pi
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n)))))
        (product_module xs (\x:P. ring_module complex_ring))
        (ml_red_act m (mgs_fun_act m a xs))
        (mgs_cocycle m n xs a x0 fw)) =
    group_id
     (FST(hcoh_h1_space
       (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h n
           (group_carrier(unit_group(integer_mod_ring n)))))
       (product_module xs (\x:P. ring_module complex_ring))
       (ml_red_act m (mgs_fun_act m a xs))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MGSC_MAP_KILL THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[MGSC_GAMMA] THEN
    X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "ekill" MATCH_MP_TAC THEN
    MATCH_MP_TAC MGSC_COCYCLE_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hcoh_h1_map
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (product_module xs (\x:P. ring_module complex_ring))
      (ml_red_act m (mgs_fun_act m a xs)) e
      (hcoh_h1pi
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n)))))
        (product_module xs (\x:P. ring_module complex_ring))
        (ml_red_act m (mgs_fun_act m a xs))
        (mgs_cocycle m n xs a x0 (hecke l 2 fw))) =
    group_id
     (FST(hcoh_h1_space
       (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h n
           (group_carrier(unit_group(integer_mod_ring n)))))
       (product_module xs (\x:P. ring_module complex_ring))
       (ml_red_act m (mgs_fun_act m a xs))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `fw:complex->complex`; `l:num`] MGSC_HECKE_ALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`complex_ring`; `n:num`;
      `group_carrier(unit_group(integer_mod_ring n))`; `m:num`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->P->complex`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->P->complex`;
      `e:(P->complex)->(P->complex)`; `l:num`;
      `hcoh_h1pi
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n)))))
        (product_module xs (\x:P. ring_module complex_ring))
        (ml_red_act m (mgs_fun_act m a xs))
        (mgs_cocycle m n xs a x0 fw)`] MLCOEFF_HECKE_NATURAL) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MGSC_CLASS_IN THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `n:num`;
      `group_carrier(unit_group(integer_mod_ring n))`; `m:num`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->P->complex`;
      `l:num`] MLCOEFF_HECKE_ENDO) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
    REWRITE_TAC[ml_h1_coeff];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h n
        (group_carrier(unit_group(integer_mod_ring n))))`;
    `product_module xs (\x:P. ring_module complex_ring)`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `e:(P->complex)->(P->complex)`;
    `mgs_cocycle m n (xs:P->bool) a x0 (hecke l 2 fw)`]
   MGSC_MAP_PRINCIPAL) THEN
  ASM_REWRITE_TAC[MGSC_GAMMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:P->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pr"))) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `hecke l 2 fw`; `e:(P->complex)->(P->complex)`; `v:P->complex`]
   MGSC_PHI_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 8. The first cohomology of a direct summand. For a submodule s of a       *)
(* G-module M with an equivariant retraction q, the map from H^1(G,s) to     *)
(* H^1(G,M) is injective (MGSC_SUB_INJECTIVE); so a Hecke relation between   *)
(* two classes with values in s that holds in H^1 of the whole module        *)
(* holds in H^1 of the submodule (MGSC_HECKE_SUB, for the coefficient        *)
(* modules of FLT/ml_aut_defs.ml).                                           *)
(* ========================================================================= *)

(* The class of a crossed homomorphism with values in a submodule, read in   *)
(* the whole module.                                                         *)
let MGSC_INCL_CLASS = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (N:B group#(A->B->B))
    (act:K->B->B) c.
        group_module r G M act /\ group_module r G N act /\
        group_module_homomorphism r G (N,M) (act,act) (\y. y) /\
        c IN crossed_homomorphisms G N act
        ==> hcoh_h1_map G M act (\y. y) (hcoh_h1pi G N act c) =
            hcoh_h1pi G M act c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `act:K->B->B`; `\y:B. y`; `c:K->B`]
   MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  AP_TERM_TAC THEN REWRITE_TAC[ETA_AX; RESTRICTION_FIXPOINT] THEN
  UNDISCH_TAC
   `(c:K->B) IN crossed_homomorphisms G (N:B group#(A->B->B)) act` THEN
  SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM]);;

let MGSC_SUB_INJECTIVE = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) s (q:B->B) f f'.
        group_module r G M act /\ s subgroup_of FST M /\
        group_module r G (subgroup_generated (FST M) s,SND M) act /\
        group_module_homomorphism r G (M,M) (act,act) q /\
        (!x. x IN group_carrier(FST M) ==> q x IN s) /\
        (!x. x IN s ==> q x = x) /\
        f IN crossed_homomorphisms G (subgroup_generated (FST M) s,SND M)
                                   act /\
        f' IN crossed_homomorphisms G (subgroup_generated (FST M) s,SND M)
                                    act /\
        hcoh_h1pi G M act f = hcoh_h1pi G M act f'
        ==> hcoh_h1pi G (subgroup_generated (FST M) s,SND M) act f =
            hcoh_h1pi G (subgroup_generated (FST M) s,SND M) act f'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qhom")
    (CONJUNCTS_THEN2 (LABEL_TAC "qin") (CONJUNCTS_THEN2 (LABEL_TAC "qid")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eq"))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!c. c IN crossed_homomorphisms G
              (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
              (act:K->B->B)
        ==> c IN crossed_homomorphisms G M act /\
            !t. t IN group_carrier G ==> c t IN s`
  (LABEL_TAC "cr") THENL
   [GEN_TAC THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; FST;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  USE_THEN "cr" (MP_TAC o SPEC `f':K->B`) THEN
  USE_THEN "cr" (MP_TAC o SPEC `f:K->B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `f:K->B`; `f':K->B`] MLCOEFF_H1PI_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dv"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
    `act:K->B->B`; `f:K->B`; `f':K->B`] MLCOEFF_H1PI_EQ) THEN
  ASM_REWRITE_TAC[FST; GROUP_DIV_SUBGROUP_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `(q:B->B) v` THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    USE_THEN "qin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:K` THEN DISCH_TAC THEN
  USE_THEN "qhom" (MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "qdiv" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "qeq" (el 6 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(act:K->B->B) t v IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`]
     GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (FST(M:B group#(A->B->B))) ((f:K->B) t) (f' t) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(q:B->B) (group_div (FST(M:B group#(A->B->B))) ((f:K->B) t) (f' t))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "qid" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "dv" (MP_TAC o SPEC `t:K`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "qdiv" (MP_TAC o SPECL [`(act:K->B->B) t v`; `v:B`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "qeq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MGSC_HECKE_SUB = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) s (q:B->B) l c c'.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ~(l = 0) /\ coprime(l,m) /\
        ml_coeff_module r m vm rho /\
        group_submodule r (general_linear_group (integer_mod_ring m))
                        vm rho s /\
        group_module_homomorphism r
          (general_linear_group (integer_mod_ring m))
          (vm,vm) (rho,rho) q /\
        (!x. x IN group_carrier(FST vm) ==> q x IN s) /\
        (!x. x IN s ==> q x = x) /\
        c IN crossed_homomorphisms
              (subgroup_generated (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N H))
              (subgroup_generated (FST vm) s,SND vm) (ml_red_act m rho) /\
        c' IN crossed_homomorphisms
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (subgroup_generated (FST vm) s,SND vm) (ml_red_act m rho) /\
        ml_hecke_coeff N H m vm rho l
         (hcoh_h1pi
           (subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H))
           vm (ml_red_act m rho) c) =
        hcoh_h1pi
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         vm (ml_red_act m rho) c'
        ==> ml_hecke_coeff N H m (subgroup_generated (FST vm) s,SND vm) rho l
             (hcoh_h1pi
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (subgroup_generated (FST vm) s,SND vm) (ml_red_act m rho) c) =
            hcoh_h1pi
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (subgroup_generated (FST vm) s,SND vm) (ml_red_act m rho) c'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qhom")
     (CONJUNCTS_THEN2 (LABEL_TAC "qin") (CONJUNCTS_THEN2 (LABEL_TAC "qid")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "hk"))))))))))) THEN
  SUBGOAL_THEN
   `ml_coeff_module (r:A ring) m
      (subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)
      (rho:int^2^2->B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN
    ASM_REWRITE_TAC[GSYM ml_coeff_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:num`; `H:int->bool`; `m:num`; `vm:B group#(A->B->B)`;
    `rho:int^2^2->B->B`] MLCOEFF_GROUP_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
    `(subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)`;
    `rho:int^2^2->B->B`] MLCOEFF_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module_homomorphism (r:A ring)
      (general_linear_group (integer_mod_ring m))
      ((subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm),vm)
      ((rho:int^2^2->B->B),rho) (\y:B. y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`N:num`; `H:int->bool`] o
    MATCH_MP MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  USE_THEN "qhom" (ASSUME_TAC o SPECL [`N:num`; `H:int->bool`] o
    MATCH_MP MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `hcoh_h1pi
      (subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H))
      (subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)
      (ml_red_act m (rho:int^2^2->B->B)) c IN
    group_carrier
     (FST(ml_h1_coeff N H m
           (subgroup_generated (FST vm) s,SND vm) rho))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ml_h1_coeff] THEN MATCH_MP_TAC MLCOEFF_H1PI_IN THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c2. c2 IN crossed_homomorphisms
                (subgroup_generated (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h N H))
                (subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)
                (ml_red_act m (rho:int^2^2->B->B)) /\
         ml_hecke_coeff N H m (subgroup_generated (FST vm) s,SND vm) rho l
          (hcoh_h1pi
            (subgroup_generated (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H))
            (subgroup_generated (FST vm) s,SND vm) (ml_red_act m rho) c) =
         hcoh_h1pi
          (subgroup_generated (special_linear_group integer_ring)
                              (cohcarrier_gamma_h N H))
          (subgroup_generated (FST vm) s,SND vm) (ml_red_act m rho) c2`
  (X_CHOOSE_THEN `c2:int^2^2->B` (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
     SUBST1_TAC th THEN LABEL_TAC "x2" th))) THENL
   [MATCH_MP_TAC MLCOEFF_H1_CASES THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
      `(subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)`;
      `rho:int^2^2->B->B`; `l:num`] MLCOEFF_HECKE_ENDO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `hcoh_h1pi
       (subgroup_generated (special_linear_group integer_ring)
                           (cohcarrier_gamma_h N H))
       (subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)
       (ml_red_act m (rho:int^2^2->B->B)) c` o CONJUNCT1 o
      MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ml_h1_coeff];
    ALL_TAC] THEN
  MATCH_MP_TAC MGSC_SUB_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `q:B->B`] THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "hk" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `vm:B group#(A->B->B)`;
    `(subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)`;
    `ml_red_act m (rho:int^2^2->B->B)`; `c:int^2^2->B`]
   MGSC_INCL_CLASS) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `vm:B group#(A->B->B)`;
    `(subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)`;
    `ml_red_act m (rho:int^2^2->B->B)`; `c2:int^2^2->B`]
   MGSC_INCL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
    `(subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)`;
    `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`; `rho:int^2^2->B->B`;
    `\y:B. y`; `l:num`;
    `hcoh_h1pi
      (subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H))
      (subgroup_generated (FST(vm:B group#(A->B->B))) s,SND vm)
      (ml_red_act m (rho:int^2^2->B->B)) c`] MLCOEFF_HECKE_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 9. The Hecke operators on the class with values in the submodule.         *)
(* ========================================================================= *)

let MG_S_B_HECKE = prove
 (`!m n (xs:P->bool) a x0 fw wt l.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
     group_submodule complex_ring (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module complex_ring))
       (mgs_fun_act m a xs) wt /\
     (!z. z IN upper_halfplane
          ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt) /\
     prime l /\ ~(l divides n * m)
     ==> (!z. z IN upper_halfplane
              ==> mgs_phi m n (&2) (chi_0 n) xs a x0 (hecke l 2 fw) z IN wt) /\
         ml_hecke_coeff n (group_carrier(unit_group(integer_mod_ring (n)))) m
           (subgroup_generated (FST(product_module xs (\x:P. ring_module
           complex_ring))) wt,SND(product_module xs (\x:P. ring_module
           complex_ring))) (mgs_fun_act m a xs) l
           (hcoh_h1pi (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h (n) (group_carrier(unit_group(integer_mod_ring
             (n)))))) (subgroup_generated (FST(product_module xs (\x:P.
             ring_module complex_ring))) wt,SND(product_module xs (\x:P.
             ring_module complex_ring)))
              (ml_red_act m (mgs_fun_act m a xs))
              (mgs_cocycle m n xs a x0 fw)) =
         hcoh_h1pi (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h (n) (group_carrier(unit_group(integer_mod_ring
           (n)))))) (subgroup_generated (FST(product_module xs (\x:P.
           ring_module complex_ring))) wt,SND(product_module xs (\x:P.
           ring_module complex_ring)))
           (ml_red_act m (mgs_fun_act m a xs))
           (mgs_cocycle m n xs a x0 (hecke l 2 fw))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`; `wt:(P->complex)->bool`; `l:num`]
   MGSC_HECKE_PHI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l divides n * m EXP 2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
      (hecke l 2 fw)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`] MGSA_RETRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(P->complex)->(P->complex)`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MGSC_HECKE_SUB THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `q:(P->complex)->(P->complex)`] THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ml_coeff_module] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_S_B_COCYCLE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_S_B_COCYCLE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MGSC_HECKE_ALL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention setting as they were.                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_s_class_saved_interface;;
type_invention_error := mg_s_class_saved_tie;;
