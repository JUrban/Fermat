(* ========================================================================= *)
(* The period lattice of Gamma0(N) inside the dual of the cusp forms of      *)
(* weight 2, and the common eigenspaces of the Hecke operators on its        *)
(* complexification at the eigenvalues of a newform.                         *)
(*                                                                           *)
(* 1. gamma0_cusp_dual N: the complex vector space of the linear functionals *)
(*    on the cusp forms of weight 2 and level N (functions on all functions, *)
(*    zero off the cusp forms, linear on them and depending only on the      *)
(*    values on the upper half plane), with the pointwise operations of      *)
(*    gamma0_period_lattice_group N; sums in both groups are pointwise.      *)
(* 2. The period lattice group is a subgroup of it with a basis over the     *)
(*    integers that is a basis of the dual over the reals                    *)
(*    (GAMMA0_PERIOD_LATTICE_GROUP_REAL_BASIS, from                          *)
(*    MODULAR_EXISTS_BASIS_PERIOD_LATTICE_LINEAR_INDEPENDENT_REAL_SPAN_EQ_   *)
(*    TOP): the hypotheses of COMPLEX_LATTICE_STRUCTURE.                     *)
(*                                                                           *)
(* One new definition, gamma0_cusp_dual. Numeral priority: num, pinned after *)
(* the needs; the interface is restored at the end.                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_e_jzero3.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ribbon.ml";;
prioritize_real();; prioritize_complex();;
prioritize_int();; prioritize_num();;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_newformnotions.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/cohperiodlattice.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_tatehecke.ml";;
type_invention_error := false;;
needs "FLT/mg_newform_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_eigenplane_lin.ml";;
type_invention_error := false;;
needs "FLT/modcurve_periodbasis.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeempty.ml";;

let mg_eigenplane_lat_saved_interface = !the_interface;;
let mg_eigenplane_lat_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* 1. Sums in a group of complex functions with the pointwise operations.    *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_POINTWISE_COMPLEX = prove
 (`!(Gp:((complex->complex)->complex)group) (k:K->bool) fam.
        abelian_group Gp /\
        group_id Gp = (\f. Cx(&0)) /\
        group_mul Gp = (\x y f. x f + y f) /\
        FINITE k /\ (!i. i IN k ==> fam i IN group_carrier Gp)
        ==> group_sum Gp k fam = \f. vsum k (\i. fam i f)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `abelian_group (Gp:((complex->complex)->complex)group)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `group_id (Gp:((complex->complex)->complex)group) = (\f. Cx(&0))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `group_mul (Gp:((complex->complex)->complex)group) =
    (\x y f. x f + y f)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; VSUM_CLAUSES] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dual of the cusp forms of weight 2 and level N.                       *)
(* ------------------------------------------------------------------------- *)

let gamma0_cusp_dual = new_definition
 `gamma0_cusp_dual N =
    group({x | (!f. ~cusp_form 2 (congruence_subgroup_0 N) f ==> x f = Cx(&0))
           /\
               (!f f2. cusp_form 2 (congruence_subgroup_0 N) f /\
                cusp_form 2 (congruence_subgroup_0 N) f2
                      ==> x (\z. f z + f2 z) = x f + x f2) /\
               (!a f. cusp_form 2 (congruence_subgroup_0 N) f
                      ==> x (\z. a * f z) = a * x f) /\
               (!f f2. cusp_form 2 (congruence_subgroup_0 N) f /\
                cusp_form 2 (congruence_subgroup_0 N) f2 /\
                      (!z. z IN upper_halfplane ==> f z = f2 z)
                      ==> x f = x f2)},
          (\f:complex->complex. Cx(&0)),
          (\x:(complex->complex)->complex. \f. --(x f)),
          (\x y:(complex->complex)->complex. \f. x f + y f))`;;

let GAMMA0_CUSP_DUAL = prove
 (`!N. abelian_group(gamma0_cusp_dual N) /\
       group_carrier(gamma0_cusp_dual N) =
        {x | (!f. ~cusp_form 2 (congruence_subgroup_0 N) f ==> x f = Cx(&0)) /\
             (!f f2. cusp_form 2 (congruence_subgroup_0 N) f /\
              cusp_form 2 (congruence_subgroup_0 N) f2
                    ==> x (\z. f z + f2 z) = x f + x f2) /\
             (!a f. cusp_form 2 (congruence_subgroup_0 N) f
                    ==> x (\z. a * f z) = a * x f) /\
             (!f f2. cusp_form 2 (congruence_subgroup_0 N) f /\
              cusp_form 2 (congruence_subgroup_0 N) f2 /\
                    (!z. z IN upper_halfplane ==> f z = f2 z)
                    ==> x f = x f2)} /\
       group_id(gamma0_cusp_dual N) = (\f. Cx(&0)) /\
       group_inv(gamma0_cusp_dual N) = (\x f. --(x f)) /\
       group_mul(gamma0_cusp_dual N) = (\x y f. x f + y f)`,
  GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl gamma0_cusp_dual)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM gamma0_cusp_dual] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RZERO; COMPLEX_NEG_0] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
    ASM_SIMP_TAC[FUN_EQ_THM; COMPLEX_NEG_0] THEN
    TRY(CONV_TAC COMPLEX_RING) THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NEG_0] THEN TRY(CONV_TAC COMPLEX_RING) THEN
    TRY(BINOP_TAC ORELSE AP_TERM_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[abelian_group; group_carrier; group_id; group_inv;
                    group_mul] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN SMT_TAC[COMPLEX_ADD_SYM]]);;

let MODULE_GAMMA0_CUSP_DUAL = prove
 (`!N. module complex_ring (gamma0_cusp_dual N,(\a x f. a * x f))`,
  GEN_TAC THEN
  REWRITE_TAC[module_def; GAMMA0_CUSP_DUAL; COMPLEX_RING_CLAUSES; IN_UNIV;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; COMPLEX_MUL_RZERO] THEN
  TRY(CONV_TAC COMPLEX_RING) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN TRY(CONV_TAC COMPLEX_RING) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2. The period lattice group inside the dual.                              *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_GROUP_SUBSET_CUSP_DUAL = prove
 (`!N. group_carrier(gamma0_period_lattice_group N) SUBSET
       group_carrier(gamma0_cusp_dual N) /\
       group_homomorphism
        (gamma0_period_lattice_group N,gamma0_cusp_dual N) (\x. x)`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; GAMMA0_PERIOD_LATTICE_GROUP; GAMMA0_CUSP_DUAL;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:(complex->complex)->complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GAMMA0_PERIOD_LATTICE_LINEAR_UHP) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN ASM_REWRITE_TAC[group_homomorphism; IMAGE_ID] THEN
    REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; GAMMA0_CUSP_DUAL]]);;

let GAMMA0_PERIOD_LATTICE_GROUP_ZPOW = prove
 (`!N x n. x IN group_carrier(gamma0_period_lattice_group N)
           ==> group_zpow (gamma0_period_lattice_group N) x n =
               (\f. Cx(real_of_int n) * x f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gamma0_period_lattice_group N`; `gamma0_cusp_dual N`;
    `\x:(complex->complex)->complex. x`] GROUP_HOMOMORPHISM_ZPOW) THEN
  REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP_SUBSET_CUSP_DUAL] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:(complex->complex)->complex`; `n:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `gamma0_cusp_dual N`;
    `\a (x:(complex->complex)->complex) (f:complex->complex). a * x f`]
   MODULE_OF_INT_SMUL) THEN
  REWRITE_TAC[MODULE_GAMMA0_CUSP_DUAL] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:int`; `x:(complex->complex)->complex`]) THEN
  ANTS_TAC THENL
   [MP_TAC(CONJUNCT1(SPEC `N:num`
      GAMMA0_PERIOD_LATTICE_GROUP_SUBSET_CUSP_DUAL)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_RING_OF_INT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]]);;

let GAMMA0_CUSP_DUAL_GROUP_SUM = prove
 (`!N (k:K->bool) fam.
        FINITE k /\ (!i. i IN k ==> fam i IN group_carrier(gamma0_cusp_dual N))
        ==> group_sum (gamma0_cusp_dual N) k fam = \f. vsum k (\i. fam i f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_POINTWISE_COMPLEX THEN
  ASM_REWRITE_TAC[GAMMA0_CUSP_DUAL]);;

let GAMMA0_PERIOD_LATTICE_GROUP_SUM = prove
 (`!N (k:K->bool) fam.
        FINITE k /\
        (!i. i IN k ==> fam i IN group_carrier(gamma0_period_lattice_group N))
        ==> group_sum (gamma0_period_lattice_group N) k fam =
            \f. vsum k (\i. fam i f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_POINTWISE_COMPLEX THEN
  ASM_REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP]);;

(* A basis of the period lattice group over the integers that is a basis of *)
(* the dual over the reals: the basis of the period basis theorem, cut down  *)
(* to the cusp forms.                                                        *)

let GAMMA0_PERIOD_LATTICE_GROUP_REAL_BASIS = prove
 (`!N. ~(N = 0)
       ==> ?bs. FINITE bs /\
                module_basis integer_ring
                 (gamma0_period_lattice_group N,
                  (\a x. group_zpow (gamma0_period_lattice_group N) x a)) bs /\
                (!r. group_sum (gamma0_cusp_dual N) bs (\x f. Cx(r x) * x f) =
                     group_id(gamma0_cusp_dual N)
                     ==> !x. x IN bs ==> r x = &0) /\
                (!v. v IN group_carrier(gamma0_cusp_dual N)
                     ==> ?r. v = group_sum (gamma0_cusp_dual N) bs
                                   (\x f. Cx(r x) * x f))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num`
   MODULAR_EXISTS_BASIS_PERIOD_LATTICE_LINEAR_INDEPENDENT_REAL_SPAN_EQ_TOP)
  THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bas0:((complex->complex)->complex)->bool`
   (DESTRUCT_TAC "fb bsub bint bind bspan")) THEN
  ABBREV_TAC
   `nb = \(b:(complex->complex)->complex) (f:complex->complex).
            if cusp_form 2 (congruence_subgroup_0 N) f then b f else Cx(&0)`
            THEN
  SUBGOAL_THEN
   `(!b f. cusp_form 2 (congruence_subgroup_0 N) f
           ==> (nb:((complex->complex)->complex)->(complex->complex)->complex)
               b f = b f) /\
    (!b f. ~cusp_form 2 (congruence_subgroup_0 N) f
           ==> (nb:((complex->complex)->complex)->(complex->complex)->complex)
               b f = Cx(&0))`
  (DESTRUCT_TAC "nbc nbn") THENL
   [EXPAND_TAC "nb" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN bas0
        ==> (nb:((complex->complex)->complex)->(complex->complex)->complex) b
            IN group_carrier(gamma0_period_lattice_group N)`
  (LABEL_TAC "nbl") THENL
   [X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "bsub" (MP_TAC o SPEC `b:(complex->complex)->complex` o
      REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN bas0
        ==> (nb:((complex->complex)->complex)->(complex->complex)->complex) b
            IN group_carrier(gamma0_cusp_dual N)`
  (LABEL_TAC "nbv") THENL
   [MP_TAC(CONJUNCT1(SPEC `N:num`
      GAMMA0_PERIOD_LATTICE_GROUP_SUBSET_CUSP_DUAL)) THEN
    REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b1 b2. b1 IN bas0 /\ b2 IN bas0 /\
            (nb:((complex->complex)->complex)->(complex->complex)->complex)
            b1 = nb b2
            ==> b1 = b2`
  (LABEL_TAC "nbi") THENL
   [MAP_EVERY X_GEN_TAC
     [`b1:(complex->complex)->complex`; `b2:(complex->complex)->complex`] THEN
    INTRO_TAC "b1 b2 eq" THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "bind" (MP_TAC o SPEC
     `\b:(complex->complex)->complex.
         if b = b1 then (&1:real) else if b = b2 then -- &1 else &0`) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!b:(complex->complex)->complex.
          Cx(if b = b1 then &1 else if b = b2 then -- &1 else &0) * b f =
          (if b = b1 then b1 f else vec 0) +
          (if b = b2 then --(b2 f) else vec 0)`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        ASM_CASES_TAC `(b:(complex->complex)->complex) = b1` THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0] THENL
         [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
        ASM_CASES_TAC `(b:(complex->complex)->complex) = b2` THEN
        ASM_REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_ADD; VSUM_DELTA] THEN
      SUBGOAL_THEN
       `(b1:(complex->complex)->complex) f = b2 f` SUBST1_TAC THENL
       [USE_THEN "eq" (MP_TAC o C AP_THM `f:complex->complex`) THEN
        ASM_SIMP_TAC[];
        CONV_TAC COMPLEX_RING];
      DISCH_THEN(MP_TAC o SPEC `b1:(complex->complex)->complex`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:((complex->complex)->complex)->int.
      group_sum (gamma0_period_lattice_group N) bas0
       (\b. group_zpow (gamma0_period_lattice_group N)
              ((nb:((complex->complex)->complex)->(complex->complex)->complex)
               b) (c b)) =
      \f. vsum bas0 (\b. Cx(real_of_int(c b)) * nb b f)`
  (LABEL_TAC "zs") THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GAMMA0_PERIOD_LATTICE_GROUP_SUM o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:((complex->complex)->complex)->real.
      group_sum (gamma0_cusp_dual N)
       (IMAGE
         (nb:((complex->complex)->complex)->(complex->complex)->complex)
         bas0)
       (\x f. Cx(r x) * x f) =
      \f. vsum bas0 (\b. Cx(r (nb b)) * nb b f)`
  (LABEL_TAC "vs") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`gamma0_cusp_dual N`;
      `nb:((complex->complex)->complex)->(complex->complex)->complex`;
      `\(x:(complex->complex)->complex) (f:complex->complex).
          Cx(r x) * x f`;
      `bas0:((complex->complex)->complex)->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GAMMA0_CUSP_DUAL]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GAMMA0_CUSP_DUAL_GROUP_SUM o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL
       [`Cx((r:((complex->complex)->complex)->real)
            ((nb:((complex->complex)->complex)->
                 (complex->complex)->complex) b))`;
        `(nb:((complex->complex)->complex)->(complex->complex)->complex)
         b`]
       (MATCH_MP MODULE_SMUL (SPEC `N:num` MODULE_GAMMA0_CUSP_DUAL))) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (nb:((complex->complex)->complex)->(complex->complex)->complex)
          bas0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[module_basis] THEN
    SUBGOAL_THEN
     `module integer_ring
       (gamma0_period_lattice_group N,
        (\a x. group_zpow (gamma0_period_lattice_group N) x a))`
    (LABEL_TAC "ml") THENL
     [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
      REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `c:((complex->complex)->complex)->int` THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; FUN_EQ_THM; INTEGER_RING] THEN
      DISCH_TAC THEN
      USE_THEN "bind" (MP_TAC o SPEC
       `\b:(complex->complex)->complex.
           real_of_int((c:((complex->complex)->complex)->int) b)`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `f:complex->complex`) THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
        REWRITE_TAC[int_eq; int_of_num_th]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:(complex->complex)->complex` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM]) THEN
    USE_THEN "bint" (fun th ->
      X_CHOOSE_THEN `c:((complex->complex)->complex)->int` (LABEL_TAC "xc")
       (MATCH_MP th
         (ASSUME `(x:(complex->complex)->complex) IN
                  gamma0_period_lattice N`))) THEN
    SUBGOAL_THEN
     `x = group_sum (gamma0_period_lattice_group N) bas0
           (\b. (\a x. group_zpow (gamma0_period_lattice_group N) x a)
                  ((c:((complex->complex)->complex)->int) b)
                  ((nb:((complex->complex)->complex)->
                       (complex->complex)->complex) b))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `f:complex->complex` THEN
      ASM_CASES_TAC `cusp_form 2 (congruence_subgroup_0 N) f` THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]];
      MATCH_MP_TAC MODULE_GROUP_SUM_SMUL_IN_SPAN THEN
      ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    X_GEN_TAC `r:((complex->complex)->complex)->real` THEN
    REWRITE_TAC[GAMMA0_CUSP_DUAL; FUN_EQ_THM; FORALL_IN_IMAGE] THEN
    DISCH_TAC THEN
    USE_THEN "bind" (MP_TAC o SPEC
     `\b:(complex->complex)->complex.
         (r:((complex->complex)->complex)->real)
         ((nb:((complex->complex)->complex)->(complex->complex)->complex)
          b)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:complex->complex`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
    X_GEN_TAC `v:(complex->complex)->complex` THEN
    REWRITE_TAC[GAMMA0_CUSP_DUAL; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "bspan" (MP_TAC o SPEC `v:(complex->complex)->complex`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((complex->complex)->complex)->real`
     (LABEL_TAC "vc")) THEN
    USE_THEN "nbi" (MP_TAC o
      GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `gi:((complex->complex)->complex)->(complex->complex)->complex`
     (LABEL_TAC "gi")) THEN
    EXISTS_TAC
     `\x:(complex->complex)->complex.
         (c:((complex->complex)->complex)->real)
         ((gi:((complex->complex)->complex)->(complex->complex)->complex)
          x)` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f:complex->complex` THEN
    ASM_CASES_TAC `cusp_form 2 (congruence_subgroup_0 N) f` THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]]);;

(* ------------------------------------------------------------------------- *)
(* 3. The Hecke operators on the dual: for t in the Hecke algebra of the     *)
(* cusp forms, gamma0_period_lattice_hecke_end N t (x -> x o t) is an        *)
(* endomorphism of the complex vector space gamma0_cusp_dual N; on the       *)
(* period lattice it is the endomorphism of cohperiodlattice.ml.             *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_APPLY = prove
 (`!N t. t IN ring_carrier(gamma0_hecke_algebra N {})
         ==> (!f. cusp_form 2 (congruence_subgroup_0 N) (t f)) /\
             (!f f2 z. cusp_form 2 (congruence_subgroup_0 N) f /\
                       cusp_form 2 (congruence_subgroup_0 N) f2 /\
                           z IN upper_halfplane
                       ==> t (\w. f w + f2 w) z = t f z + t f2 z) /\
             (!a f z. cusp_form 2 (congruence_subgroup_0 N) f /\
              z IN upper_halfplane
                      ==> t (\w. a * f w) z = a * t f z) /\
             (!f f2 z. cusp_form 2 (congruence_subgroup_0 N) f /\
                       cusp_form 2 (congruence_subgroup_0 N) f2 /\
                       (!w. w IN upper_halfplane ==> f w = f2 w) /\
                           z IN upper_halfplane
                       ==> t f z = t f2 z)`,
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HECKEREST_CUSP];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKEREST_UHP; CUSP_FORM_ADD] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP HECKEOPS_ADD_LINEAR th]);
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKEREST_UHP; CUSP_FORM_CMUL] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`a:complex`; `Cx(&0)`; `f:complex->complex`; `f:complex->complex`;
      `z:complex`] o MATCH_MP HECKEOPS_LINEAR) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKEREST_UHP] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP HECKEOPS_UHP_EQ) THEN
    ASM_REWRITE_TAC[]]);;

let GAMMA0_CUSP_DUAL_HECKE_END_IN = prove
 (`!N t x. t IN ring_carrier(gamma0_hecke_algebra N {}) /\
           x IN group_carrier(gamma0_cusp_dual N)
           ==> gamma0_period_lattice_hecke_end N t x IN
               group_carrier(gamma0_cusp_dual N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP GAMMA0_HECKE_ALGEBRA_APPLY) MP_TAC) THEN
  REWRITE_TAC[GAMMA0_CUSP_DUAL; IN_ELIM_THM;
              gamma0_period_lattice_hecke_end] THEN
  INTRO_TAC "van add hom wd" THEN SIMP_TAC[CUSP_FORM_ADD; CUSP_FORM_CMUL] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f2:complex->complex`] THEN
    STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(x:(complex->complex)->complex)
      (\z. (t:(complex->complex)->complex->complex) f z + t f2 z)` THEN
    CONJ_TAC THENL
     [USE_THEN "wd" MATCH_MP_TAC THEN ASM_SIMP_TAC[CUSP_FORM_ADD; ETA_AX];
      USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:complex`; `f:complex->complex`] THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(x:(complex->complex)->complex)
      (\z. a * (t:(complex->complex)->complex->complex) f z)` THEN
    CONJ_TAC THENL
     [USE_THEN "wd" MATCH_MP_TAC THEN ASM_SIMP_TAC[CUSP_FORM_CMUL; ETA_AX];
      USE_THEN "hom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f2:complex->complex`] THEN
    STRIP_TAC THEN USE_THEN "wd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;

let GAMMA0_CUSP_DUAL_HECKE_END = prove
 (`!N t. t IN ring_carrier(gamma0_hecke_algebra N {})
         ==> module_homomorphism complex_ring
              ((gamma0_cusp_dual N,(\a x f. a * x f)),
               (gamma0_cusp_dual N,(\a x f. a * x f)))
              (gamma0_period_lattice_hecke_end N t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ASM_SIMP_TAC[GAMMA0_CUSP_DUAL_HECKE_END_IN] THEN
  REWRITE_TAC[GAMMA0_CUSP_DUAL; gamma0_period_lattice_hecke_end;
              FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let GAMMA0_CUSP_DUAL_HECKE_END_COMMUTE = prove
 (`!N t1 t2 x.
        t1 IN ring_carrier(gamma0_hecke_algebra N {}) /\
        t2 IN ring_carrier(gamma0_hecke_algebra N {})
        ==> gamma0_period_lattice_hecke_end N t1
             (gamma0_period_lattice_hecke_end N t2 x) =
            gamma0_period_lattice_hecke_end N t2
             (gamma0_period_lattice_hecke_end N t1 x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[gamma0_period_lattice_hecke_end; FUN_EQ_THM] THEN
  X_GEN_TAC `f:complex->complex` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_APPLY] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra N {}`;
    `t1:(complex->complex)->complex->complex`;
    `t2:(complex->complex)->complex->complex`] RING_MUL_SYM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]] THEN
  DISCH_THEN(MP_TAC o C AP_THM `f:complex->complex`) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* 4. A newform fm of level M with first coefficient 1. Its coefficients at  *)
(* the primes not dividing M are real (the Hecke operators are self-adjoint  *)
(* for the Petersson product).                                               *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_QCOEFF_PRIME_REAL = prove
 (`!M fm l. ~(M = 0) /\ normnew M 2 fm /\ prime l /\ ~(l divides M)
            ==> cnj(qcoefficient (&1) fm l) = qcoefficient (&1) fm l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[normnew; newform; IN_NEWSPACE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `coprime(l,M) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> hecke l 2 fm z = qcoefficient (&1) fm l * fm z`
  (LABEL_TAC "eig") THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MP_TAC(SPECL [`M:num`; `2`; `fm:complex->complex`; `l:num`; `c:complex`]
      HECKE_EIGEN_QCOEFF_GAMMA0) THEN
    ASM_REWRITE_TAC[ARITH; COMPLEX_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 M) (hecke l 2 fm)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKEOPS_CUSP) THEN
    ASM_SIMP_TAC[HECKEOPS_HECKE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `l:num`; `2`; `fm:complex->complex`;
                `fm:complex->complex`] HECKE_PRIME_SELF_ADJOINT_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `petersson0 M 2 (hecke l 2 fm) fm =
    petersson0 M 2 (\z. qcoefficient (&1) fm l * fm z) (\z. Cx(&1) * fm z) /\
    petersson0 M 2 fm (hecke l 2 fm) =
    petersson0 M 2 (\z. Cx(&1) * fm z) (\z. qcoefficient (&1) fm l * fm z)`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON0_EQ THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON0_SCALE; CNJ_CX] THEN
  MP_TAC(SPECL [`M:num`; `2`; `fm:complex->complex`]
    PETERSSON0_SELF_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

(* The Petersson product with a cusp form is an element of the dual.         *)

let GAMMA0_CUSP_DUAL_PETERSSON = prove
 (`!N g0. ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) g0
          ==>
          (\f. if cusp_form 2 (congruence_subgroup_0 N) f then petersson0 N 2 f
           g0
                   else Cx(&0)) IN
              group_carrier(gamma0_cusp_dual N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GAMMA0_CUSP_DUAL; IN_ELIM_THM] THEN
  SIMP_TAC[CUSP_FORM_ADD; CUSP_FORM_CMUL] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f2:complex->complex`] THEN
    STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson0 N 2 (\z. Cx(&1) * f z + Cx(&1) * f2 z) g0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON0_EQ THEN
      REWRITE_TAC[COMPLEX_MUL_LID];
      ASM_SIMP_TAC[PETERSSON0_LINEAR; COMPLEX_MUL_LID]];
    MAP_EVERY X_GEN_TAC [`a:complex`; `f:complex->complex`] THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson0 N 2 (\z. a * f z + Cx(&0) * f z) g0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON0_EQ THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
      ASM_SIMP_TAC[PETERSSON0_LINEAR; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f2:complex->complex`] THEN
    STRIP_TAC THEN MATCH_MP_TAC PETERSSON0_EQ THEN ASM_SIMP_TAC[]]);;

(* The eigenspace of the dual at the eigenvalues of the newform fm (the     *)
(* primes not dividing M and outside a finite set ps) is the line of ph0 =   *)
(* the Petersson product with fm, and every t of the Hecke algebra acts on   *)
(* ph0 by its eigenvalue on fm.                                              *)

let NEWFORM_DUAL_EIGENSPACE = prove
 (`!M fm ps.
     ~(M = 0) /\ normnew M 2 fm /\ FINITE ps
     ==> ?ph0. ph0 IN group_carrier(gamma0_cusp_dual M) /\
               ~(ph0 = group_id(gamma0_cusp_dual M)) /\
               (!t. t IN ring_carrier(gamma0_hecke_algebra M {})
                    ==> gamma0_period_lattice_hecke_end M t ph0 =
                        (\f. hecke_eigenvalue t fm * ph0 f)) /\
               (!fl. fl IN group_carrier(gamma0_cusp_dual M) /\
                     (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
                          ==> gamma0_period_lattice_hecke_end M
                               (heckerest M (hecke l 2)) fl =
                              (\f. qcoefficient (&1) fm l * fl f))
                     ==> ?c. fl = (\f. c * ph0 f))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mz nn fps" THEN
  USE_THEN "nn" (STRIP_ASSUME_TAC o
    REWRITE_RULE[normnew; newform; IN_NEWSPACE]) THEN
  SUBGOAL_THEN `gamma0_normalized_eigenform M 2 fm` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMNEW_GAMMA0_NORMALIZED_EIGENFORM THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `fm:complex->complex`]
    GAMMA0_HECKE_RING_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_RING_ALGEBRA_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "xe") (CONJUNCTS_THEN2 (LABEL_TAC "tl") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `~(petersson0 M 2 fm fm = Cx(&0))` (LABEL_TAC "pnz") THENL
   [MP_TAC(SPECL [`M:num`; `2`; `fm:complex->complex`]
      PETERSSON0_SELF_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M)
        ==> coprime(l,M) /\ ~(l = 0) /\
            heckerest M (hecke l 2) IN
            ring_carrier(gamma0_hecke_algebra M {}) /\
            hecke_eigenvalue (heckerest M (hecke l 2)) fm =
            qcoefficient (&1) fm l /\
            cnj(qcoefficient (&1) fm l) = qcoefficient (&1) fm l /\
            (!f. cusp_form 2 (congruence_subgroup_0 M) f
                 ==> cusp_form 2 (congruence_subgroup_0 M) (hecke l 2 f))`
  (LABEL_TAC "good") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(l,M) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ; PRIME_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_T; NOT_IN_EMPTY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NEWFORM_QCOEFF_PRIME_REAL THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_CUSP) THEN
      ASM_SIMP_TAC[HECKEOPS_HECKE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ph0 =
       \f. if cusp_form 2 (congruence_subgroup_0 M) f then petersson0 M 2 f fm
              else Cx(&0)` THEN
  SUBGOAL_THEN
   `(ph0:(complex->complex)->complex) IN group_carrier(gamma0_cusp_dual M)`
  (LABEL_TAC "p0in") THENL
   [EXPAND_TAC "ph0" THEN MATCH_MP_TAC GAMMA0_CUSP_DUAL_PETERSSON THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f. cusp_form 2 (congruence_subgroup_0 M) f
         ==> (ph0:(complex->complex)->complex) f = petersson0 M 2 f fm) /\
    (!f. ~cusp_form 2 (congruence_subgroup_0 M) f
         ==> (ph0:(complex->complex)->complex) f = Cx(&0))`
  (DESTRUCT_TAC "p0c p0n") THENL
   [EXPAND_TAC "ph0" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M)
        ==> gamma0_period_lattice_hecke_end M (heckerest M (hecke l 2))
             (ph0:(complex->complex)->complex) =
            (\f. qcoefficient (&1) fm l * ph0 f)`
  (LABEL_TAC "p0e") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "good" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `prime l`) (ASSUME `~(l divides M)`)))) THEN
    REWRITE_TAC[gamma0_period_lattice_hecke_end; FUN_EQ_THM] THEN
    X_GEN_TAC `f:complex->complex` THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_APPLY] THEN
    TRANS_TAC EQ_TRANS `petersson0 M 2 (hecke l 2 f) fm` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON0_EQ THEN ASM_SIMP_TAC[HECKEREST_UHP];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `2`; `f:complex->complex`;
                  `fm:complex->complex`] HECKE_PRIME_SELF_ADJOINT_GAMMA0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson0 M 2 (\z. Cx(&1) * f z)
                     (\z. qcoefficient (&1) fm l * fm z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON0_EQ THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "xe" (MP_TAC o SPECL
       [`heckerest M (hecke l 2)`; `z:complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `heckerest M (hecke l 2) fm z = hecke l 2 fm z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC HECKEREST_UHP THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[PETERSSON0_SCALE; COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fl. fl IN group_carrier(gamma0_cusp_dual M) /\
         (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
              ==> gamma0_period_lattice_hecke_end M
                   (heckerest M (hecke l 2)) fl =
                  (\f. qcoefficient (&1) fm l * fl f))
         ==> ?c. fl = (\f. c * (ph0:(complex->complex)->complex) f)`
  (LABEL_TAC "line") THENL
   [X_GEN_TAC `fl:(complex->complex)->complex` THEN
    REWRITE_TAC[GAMMA0_CUSP_DUAL; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DESTRUCT_TAC "van add hom wd")
                               (LABEL_TAC "eig")) THEN
    MP_TAC(SPECL
     [`M:num`; `fm:complex->complex`; `ps:num->bool`;
      `fl:(complex->complex)->complex`] NORMNEW_DUAL_EIGENSPACE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[newform; IN_NEWSPACE] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`l:num`; `f1:complex->complex`] THEN
      STRIP_TAC THEN
      USE_THEN "good" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (CONJ (ASSUME `prime l`) (ASSUME `~(l divides M)`)))) THEN
      USE_THEN "eig" (fun th ->
        MP_TAC(C AP_THM `f1:complex->complex` (MATCH_MP th
         (CONJ (ASSUME `prime l`) (CONJ (ASSUME `~(l divides M)`)
           (ASSUME `~((l:num) IN ps)`)))))) THEN
      ASM_REWRITE_TAC[gamma0_period_lattice_hecke_end] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "wd" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HECKEREST_UHP; GAMMA0_HECKE_ALGEBRA_APPLY];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f:complex->complex` THEN
    ASM_CASES_TAC `cusp_form 2 (congruence_subgroup_0 M) f` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC `ph0:(complex->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GAMMA0_CUSP_DUAL] THEN
    DISCH_THEN(MP_TAC o C AP_THM `fm:complex->complex`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
  USE_THEN "line" (MP_TAC o SPEC
   `gamma0_period_lattice_hecke_end M t
     (ph0:(complex->complex)->complex)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GAMMA0_CUSP_DUAL_HECKE_END_IN] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "good" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `prime l`) (ASSUME `~(l divides M)`)))) THEN
    MP_TAC(SPECL
     [`M:num`; `heckerest M (hecke l 2)`;
      `t:(complex->complex)->complex->complex`;
      `ph0:(complex->complex)->complex`]
     GAMMA0_CUSP_DUAL_HECKE_END_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "p0e" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `prime l`) (ASSUME `~(l divides M)`))]) THEN
    REWRITE_TAC[gamma0_period_lattice_hecke_end; FUN_EQ_THM] THEN
    X_GEN_TAC `f:complex->complex` THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "dc")) THEN
  SUBGOAL_THEN `c = hecke_eigenvalue t fm`
  (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
  USE_THEN "dc" (MP_TAC o C AP_THM `fm:complex->complex`) THEN
  REWRITE_TAC[gamma0_period_lattice_hecke_end] THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_APPLY] THEN
  SUBGOAL_THEN
   `petersson0 M 2 ((t:(complex->complex)->complex->complex) fm) fm =
    petersson0 M 2 (\z. hecke_eigenvalue t fm * fm z) (\z. Cx(&1) * fm z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PETERSSON0_EQ THEN ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON0_SCALE; CNJ_CX; COMPLEX_MUL_RID] THEN
  USE_THEN "pnz" MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* The eigenvalue on fm of the Hecke operator of a polynomial t in the      *)
(* Hecke variables is the value of t at the coefficients of fm.              *)

let NEWFORM_HECKE_EIGENVALUE_PROJ = prove
 (`!M fm t. ~(M = 0) /\ normnew M 2 fm /\ t IN ring_carrier hecke_alg
            ==> hecke_eigenvalue (gamma0_hecke_proj M t) fm =
                poly_extend (integer_ring,complex_ring)
                 (ring_of_int complex_ring) (\l. qcoefficient (&1) fm l) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gamma0_normalized_eigenform M 2 fm` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMNEW_GAMMA0_NORMALIZED_EIGENFORM THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `fm:complex->complex`]
    GAMMA0_HECKE_RING_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_RING_ALGEBRA_EMPTY]
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "chi") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "tl") (LABEL_TAC "ul")))) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `{l | prime l}`;
    `ring_of_int complex_ring`; `\l. qcoefficient (&1) fm l`;
    `\t. hecke_eigenvalue (gamma0_hecke_proj M t) fm`;
    `t:(num->num)->int`] POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; GSYM hecke_alg;
                  IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `gamma0_hecke_algebra M {}`; `complex_ring`;
    `gamma0_hecke_proj M`;
    `\x:(complex->complex)->complex->complex. hecke_eigenvalue x fm`]
   RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_PROJ_HOMOMORPHISM; o_DEF] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:int` THEN DISCH_TAC THEN
    REWRITE_TAC[gamma0_hecke_proj] THEN
    SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
             INTEGER_RING; IN_UNIV] THEN
    USE_THEN "chi" (fun th ->
      REWRITE_TAC[REWRITE_RULE[]
       (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]);
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `gamma0_hecke_proj M (poly_var integer_ring l) =
      gamma0_hecke_proj_gen M l`
    SUBST1_TAC THENL
     [REWRITE_TAC[gamma0_hecke_proj] THEN MATCH_MP_TAC POLY_EXTEND_VAR THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  gamma0_hecke_proj_gen] THEN
      COND_CASES_TAC THENL
       [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_U;
        MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T] THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      ALL_TAC] THEN
    REWRITE_TAC[gamma0_hecke_proj_gen] THEN COND_CASES_TAC THENL
     [USE_THEN "ul" MATCH_MP_TAC THEN ASM_MESON_TAC[PRIME_0];
      USE_THEN "tl" MATCH_MP_TAC THEN
      ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]]]);;

let NEWFORM_GOOD_PRIME = prove
 (`!M fm l. ~(M = 0) /\ normnew M 2 fm /\ prime l /\ ~(l divides M)
            ==> heckerest M (hecke l 2) IN
                ring_carrier(gamma0_hecke_algebra M {}) /\
                gamma0_hecke_proj M (poly_var integer_ring l) =
                heckerest M (hecke l 2) /\
                hecke_eigenvalue (heckerest M (hecke l 2)) fm =
                qcoefficient (&1) fm l /\
                cnj(qcoefficient (&1) fm l) = qcoefficient (&1) fm l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `heckerest M (hecke l 2) IN ring_carrier(gamma0_hecke_algebra M {})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[gamma0_hecke_proj] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_VAR o lhand o snd) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                    gamma0_hecke_proj_gen];
    SUBGOAL_THEN `gamma0_normalized_eigenform M 2 fm` ASSUME_TAC THENL
     [MATCH_MP_TAC NORMNEW_GAMMA0_NORMALIZED_EIGENFORM THEN
      ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `fm:complex->complex`]
      GAMMA0_HECKE_RING_NORMALIZED_EIGENFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ];
    MATCH_MP_TAC NEWFORM_QCOEFF_PRIME_REAL THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[]]);;

(* The eigenspace of the dual at the eigenvalues of fm, with gl the set of  *)
(* the primes not dividing M and outside ps: it has dimension 1, it is also  *)
(* the eigenspace at the conjugate eigenvalues, and the Hecke operators of   *)
(* the eigen-ideal of fm kill it.                                            *)

let NEWFORM_DUAL_EIGENSPACE_LINE = prove
 (`!M fm ps gl.
     ~(M = 0) /\ normnew M 2 fm /\ FINITE ps /\
     gl = {l | prime l /\ ~(l divides M) /\ ~(l IN ps)}
     ==> module_dimension complex_ring
          (subgroup_generated (gamma0_cusp_dual M)
            {v | v IN group_carrier(gamma0_cusp_dual M) /\
                 !l. l IN gl
                     ==> gamma0_period_lattice_hecke_end M
                          (heckerest M (hecke l 2)) v =
                         (\f. qcoefficient (&1) fm l * v f)},
           (\a x f. a * x f)) = 1 /\
         {v | v IN group_carrier(gamma0_cusp_dual M) /\
              !l. l IN gl
                  ==> gamma0_period_lattice_hecke_end M
                       (heckerest M (hecke l 2)) v =
                      (\f. cnj(qcoefficient (&1) fm l) * v f)} =
         {v | v IN group_carrier(gamma0_cusp_dual M) /\
              !l. l IN gl
                  ==> gamma0_period_lattice_hecke_end M
                       (heckerest M (hecke l 2)) v =
                      (\f. qcoefficient (&1) fm l * v f)} /\
         (!t v. t IN ring_carrier hecke_alg /\
                t IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
                v IN group_carrier(gamma0_cusp_dual M) /\
                (!l. l IN gl
                     ==> gamma0_period_lattice_hecke_end M
                          (heckerest M (hecke l 2)) v =
                         (\f. qcoefficient (&1) fm l * v f))
                ==> gamma0_period_lattice_hecke_end M
                     (gamma0_hecke_proj M t) v =
                    group_id(gamma0_cusp_dual M))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mz nn fps gl" THEN
  MP_TAC(SPECL [`M:num`; `fm:complex->complex`; `ps:num->bool`]
    NEWFORM_DUAL_EIGENSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph0:(complex->complex)->complex`
   (DESTRUCT_TAC "p0in p0nz p0t line")) THEN
  SUBGOAL_THEN
   `(!l. l IN gl
         ==> heckerest M (hecke l 2) IN
             ring_carrier(gamma0_hecke_algebra M {}) /\
             hecke_eigenvalue (heckerest M (hecke l 2)) fm =
             qcoefficient (&1) fm l /\
             cnj(qcoefficient (&1) fm l) = qcoefficient (&1) fm l) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN ps) ==> l IN gl)`
  (DESTRUCT_TAC "good glin") THENL
   [USE_THEN "gl" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `fm:complex->complex`; `l:num`]
      NEWFORM_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "gl" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(gamma0_cusp_dual M) /\
        (!l. l IN gl
             ==> gamma0_period_lattice_hecke_end M
                  (heckerest M (hecke l 2)) v =
                 (\f. qcoefficient (&1) fm l * v f))
        ==> ?c. v = (\f. c * (ph0:(complex->complex)->complex) f)`
  (LABEL_TAC "e1line") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "line" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN gl
        ==> gamma0_period_lattice_hecke_end M (heckerest M (hecke l 2))
             (ph0:(complex->complex)->complex) =
            (\f. qcoefficient (&1) fm l * ph0 f)`
  (LABEL_TAC "p0e") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "good" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(l:num) IN gl`))) THEN
    USE_THEN "p0t" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `heckerest M (hecke l 2) IN
      ring_carrier(gamma0_hecke_algebra M {})`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `evs = {v | v IN group_carrier(gamma0_cusp_dual M) /\
               !l. l IN gl
                   ==> gamma0_period_lattice_hecke_end M
                        (heckerest M (hecke l 2)) v =
                       (\f. qcoefficient (&1) fm l * v f)}` THEN
  SUBGOAL_THEN
   `submodule complex_ring (gamma0_cusp_dual M,(\a x f. a * x f)) evs /\
    (ph0:(complex->complex)->complex) IN evs`
  (DESTRUCT_TAC "sub p0ev") THENL
   [EXPAND_TAC "evs" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`; `gamma0_cusp_dual M`;
        `\a (x:(complex->complex)->complex) (f:complex->complex).
            a * x f`;
        `gl:num->bool`;
        `\l. gamma0_period_lattice_hecke_end M (heckerest M (hecke l 2))`;
        `\l. qcoefficient (&1) fm l`] SUBMODULE_COMMON_EIGENSPACE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[MODULE_GAMMA0_CUSP_DUAL; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_CUSP_DUAL_HECKE_END THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_UNIQUE THEN
    EXISTS_TAC `{ph0:(complex->complex)->complex}` THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; HAS_SIZE; FINITE_SING; CARD_SING] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN
      ASM_REWRITE_TAC[MODULE_GAMMA0_CUSP_DUAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `gamma0_cusp_dual M`;
      `\a (x:(complex->complex)->complex) (f:complex->complex). a * x f`;
      `evs:((complex->complex)->complex)->bool`;
      `{ph0:(complex->complex)->complex}`]
     MODULE_BASIS_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[MODULE_GAMMA0_CUSP_DUAL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN
      ASM_REWRITE_TAC[MODULE_GAMMA0_CUSP_DUAL; MODULE_INDEPENDENT_EMPTY] THEN
      SIMP_TAC[MODULE_SPAN_EMPTY; MODULE_GAMMA0_CUSP_DUAL; IN_SING;
               COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [`k:complex`; `m:(complex->complex)->complex`] THEN
      STRIP_TAC THEN
      ASM_REWRITE_TAC[GAMMA0_CUSP_DUAL; FUN_EQ_THM; COMPLEX_ADD_RID] THEN
      USE_THEN "p0nz" MP_TAC THEN
      REWRITE_TAC[GAMMA0_CUSP_DUAL; FUN_EQ_THM; CONTRAPOS_THM] THEN
      MATCH_MP_TAC MONO_FORALL THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING; MODULE_GAMMA0_CUSP_DUAL] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `a:complex` THEN
      DISCH_TAC THEN
      USE_THEN "sub" (MP_TAC o CONJUNCT2 o REWRITE_RULE[submodule]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `v:(complex->complex)->complex` THEN EXPAND_TAC "evs" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(fun hyp -> USE_THEN "e1line" (fun th ->
        X_CHOOSE_THEN `c:complex` SUBST1_TAC (MATCH_MP th hyp))) THEN
      EXISTS_TAC `c:complex` THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]];
    EXPAND_TAC "evs" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`t:(num->num)->int`; `v:(complex->complex)->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "th") (CONJUNCTS_THEN2
     (LABEL_TAC "te") (fun hyp -> USE_THEN "e1line" (fun th ->
        X_CHOOSE_THEN `c:complex` SUBST1_TAC (MATCH_MP th hyp))))) THEN
    SUBGOAL_THEN
     `gamma0_hecke_proj M t IN ring_carrier(gamma0_hecke_algebra M {}) /\
      hecke_eigenvalue (gamma0_hecke_proj M t) fm = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPEC `M:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[NEWFORM_HECKE_EIGENVALUE_PROJ] THEN
        REMOVE_THEN "te" MP_TAC THEN
        ASM_SIMP_TAC[MEM_EIGEN_IDEAL_IFF; COMPLEX_RING_CLAUSES]];
      ALL_TAC] THEN
    REWRITE_TAC[GAMMA0_CUSP_DUAL; gamma0_period_lattice_hecke_end;
                FUN_EQ_THM] THEN
    X_GEN_TAC `f:complex->complex` THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "p0t" (fun th -> MP_TAC(C AP_THM `f:complex->complex`
     (MATCH_MP th (ASSUME
       `gamma0_hecke_proj M t IN
        ring_carrier(gamma0_hecke_algebra M {})`)))) THEN
    ASM_REWRITE_TAC[gamma0_period_lattice_hecke_end] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* 5. The complexified period lattice C (x) Lam at the eigenvalues of the    *)
(* newform fm: the common eigenspace of the Hecke operators at the primes of *)
(* gl has dimension 2, and the Hecke operators of the eigen-ideal of fm kill *)
(* it.                                                                       *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_LATTICE_EIGENSPACE_COMPLEX = prove
 (`!M fm ps gl.
     ~(M = 0) /\ normnew M 2 fm /\ FINITE ps /\
     gl = {l | prime l /\ ~(l divides M) /\ ~(l IN ps)}
     ==> module_dimension complex_ring
          (subgroup_generated
            (FST(base_change_module (integer_ring,complex_ring)
                  (ring_of_int complex_ring)
                  (gamma0_period_lattice_group M,
                   (\a x. group_zpow (gamma0_period_lattice_group M) x a))))
            {y | y IN group_carrier
                       (FST(base_change_module (integer_ring,complex_ring)
                             (ring_of_int complex_ring)
                             (gamma0_period_lattice_group M,
                              (\a x. group_zpow
                                       (gamma0_period_lattice_group M) x
                                       a)))) /\
                 !l. l IN gl
                     ==> base_change_map (integer_ring,complex_ring)
                          (ring_of_int complex_ring)
                          ((gamma0_period_lattice_group M,
                            (\a x. group_zpow
                                     (gamma0_period_lattice_group M) x a)),
                           (gamma0_period_lattice_group M,
                            (\a x. group_zpow
                                     (gamma0_period_lattice_group M) x a)))
                          (gamma0_period_lattice_hecke_end M
                            (heckerest M (hecke l 2))) y =
                         SND(base_change_module (integer_ring,complex_ring)
                              (ring_of_int complex_ring)
                              (gamma0_period_lattice_group M,
                               (\a x. group_zpow
                                        (gamma0_period_lattice_group M) x a)))
                            (qcoefficient (&1) fm l) y},
           SND(base_change_module (integer_ring,complex_ring)
                (ring_of_int complex_ring)
                (gamma0_period_lattice_group M,
                 (\a x. group_zpow (gamma0_period_lattice_group M) x a)))) =
         2 /\
         (!t y.
            t IN ring_carrier hecke_alg /\
            t IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
            y IN group_carrier
                  (FST(base_change_module (integer_ring,complex_ring)
                        (ring_of_int complex_ring)
                        (gamma0_period_lattice_group M,
                         (\a x. group_zpow
                                  (gamma0_period_lattice_group M) x a)))) /\
            (!l. l IN gl
                 ==> base_change_map (integer_ring,complex_ring)
                      (ring_of_int complex_ring)
                      ((gamma0_period_lattice_group M,
                        (\a x. group_zpow
                                 (gamma0_period_lattice_group M) x a)),
                       (gamma0_period_lattice_group M,
                        (\a x. group_zpow
                                 (gamma0_period_lattice_group M) x a)))
                      (gamma0_period_lattice_hecke_end M
                        (heckerest M (hecke l 2))) y =
                     SND(base_change_module (integer_ring,complex_ring)
                          (ring_of_int complex_ring)
                          (gamma0_period_lattice_group M,
                           (\a x. group_zpow
                                    (gamma0_period_lattice_group M) x a)))
                        (qcoefficient (&1) fm l) y)
            ==> base_change_map (integer_ring,complex_ring)
                 (ring_of_int complex_ring)
                 ((gamma0_period_lattice_group M,
                   (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
                  (gamma0_period_lattice_group M,
                   (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
                 (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t))
                 y =
                group_id
                 (FST(base_change_module (integer_ring,complex_ring)
                       (ring_of_int complex_ring)
                       (gamma0_period_lattice_group M,
                        (\a x. group_zpow
                                 (gamma0_period_lattice_group M) x a)))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mz nn fps gl" THEN
  MP_TAC(SPECL
   [`M:num`; `fm:complex->complex`; `ps:num->bool`; `gl:num->bool`]
   NEWFORM_DUAL_EIGENSPACE_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DESTRUCT_TAC "d1 eqs kill1") THEN
  SUBGOAL_THEN
   `!l. l IN gl
        ==> heckerest M (hecke l 2) IN
            ring_carrier(gamma0_hecke_algebra M {}) /\
            cnj(qcoefficient (&1) fm l) = qcoefficient (&1) fm l`
  (LABEL_TAC "good") THENL
   [USE_THEN "gl" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `fm:complex->complex`; `l:num`]
      NEWFORM_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "gl" (K ALL_TAC) THEN
  MP_TAC(SPEC `M:num` GAMMA0_PERIOD_LATTICE_GROUP_REAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:((complex->complex)->complex)->bool`
   (DESTRUCT_TAC "fb zb hli hsp")) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(gamma0_hecke_algebra M {})
        ==> group_homomorphism
             (gamma0_period_lattice_group M,gamma0_period_lattice_group M)
             (gamma0_period_lattice_hecke_end M t) /\
            module_homomorphism integer_ring
             ((gamma0_period_lattice_group M,
               (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
              (gamma0_period_lattice_group M,
               (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
             (gamma0_period_lattice_hecke_end M t) /\
            (!x. x IN group_carrier(gamma0_period_lattice_group M)
                 ==> gamma0_period_lattice_hecke_end M t x IN
                     group_carrier(gamma0_period_lattice_group M))`
  (LABEL_TAC "tt") THENL
   [X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `t:(complex->complex)->complex->complex`]
      GAMMA0_PERIOD_LATTICE_HECKE_END) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_REWRITE_TAC[FST] THEN MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
      REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gamma0_cusp_dual M`;
    `\a (x:(complex->complex)->complex) (f:complex->complex). a * x f`;
    `gamma0_period_lattice_group M`; `\x:(complex->complex)->complex. x`;
    `bs:((complex->complex)->complex)->bool`]
   COMPLEX_LATTICE_STRUCTURE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_GAMMA0_CUSP_DUAL;
                    GAMMA0_PERIOD_LATTICE_GROUP_SUBSET_CUSP_DUAL] THEN
    REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `pm:((complex#((complex->complex)->complex)->int)->bool)->
         (complex->complex)->complex`
   (X_CHOOSE_THEN
     `qm:((complex#((complex->complex)->complex)->int)->bool)->
           (complex->complex)->complex`
     (DESTRUCT_TAC "pmh qmh pq1 pinj psur"))) THEN
  USE_THEN "pmh" (STRIP_ASSUME_TAC o REWRITE_RULE
   [MODULE_HOMOMORPHISM_GEN; FST; SND; COMPLEX_RING_CLAUSES; IN_UNIV;
    group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  USE_THEN "qmh" (STRIP_ASSUME_TAC o REWRITE_RULE
   [MODULE_HOMOMORPHISM_GEN; FST; SND; COMPLEX_RING_CLAUSES; IN_UNIV;
    group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `module integer_ring
     (gamma0_period_lattice_group M,
      (\a x. group_zpow (gamma0_period_lattice_group M) x a)) /\
    module complex_ring (gamma0_cusp_dual M,(\a x f. cnj a * x f)) /\
    (!t. t IN ring_carrier(gamma0_hecke_algebra M {})
         ==> module_homomorphism complex_ring
              ((gamma0_cusp_dual M,(\a x f. cnj a * x f)),
               (gamma0_cusp_dual M,(\a x f. cnj a * x f)))
              (gamma0_period_lattice_hecke_end M t))`
  (DESTRUCT_TAC "mlz mvc dtc") THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
      REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP];
      MP_TAC(ISPECL
       [`complex_ring`; `complex_ring`; `cnj`; `gamma0_cusp_dual M`;
        `\a (x:(complex->complex)->complex) (f:complex->complex).
            a * x f`] MODULE_RESTRICT_SCALARS) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_CNJ; MODULE_GAMMA0_CUSP_DUAL];
      X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CONJUGATE_SCALARS o
        MATCH_MP GAMMA0_CUSP_DUAL_HECKE_END) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN ring_carrier(gamma0_hecke_algebra M {}) /\
          y IN group_carrier
                (FST(base_change_module (integer_ring,complex_ring)
                      (ring_of_int complex_ring)
                      (gamma0_period_lattice_group M,
                       (\a x. group_zpow
                                (gamma0_period_lattice_group M) x a))))
          ==> (pm:((complex#((complex->complex)->complex)->int)->bool)->
                   (complex->complex)->complex)
              (base_change_map (integer_ring,complex_ring)
                  (ring_of_int complex_ring)
                  ((gamma0_period_lattice_group M,
                    (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
                   (gamma0_period_lattice_group M,
                    (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
                  (gamma0_period_lattice_hecke_end M t) y) =
              gamma0_period_lattice_hecke_end M t (pm y) /\
              (qm:((complex#((complex->complex)->complex)->int)->bool)->
                   (complex->complex)->complex)
              (base_change_map (integer_ring,complex_ring)
                  (ring_of_int complex_ring)
                  ((gamma0_period_lattice_group M,
                    (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
                   (gamma0_period_lattice_group M,
                    (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
                  (gamma0_period_lattice_hecke_end M t) y) =
              gamma0_period_lattice_hecke_end M t (qm y)`
  (LABEL_TAC "pqi") THENL
   [MAP_EVERY X_GEN_TAC
     [`t:(complex->complex)->complex->complex`;
      `y:(complex#((complex->complex)->complex)->int)->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "tt" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `t IN ring_carrier(gamma0_hecke_algebra M {})`))) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
        `gamma0_period_lattice_group M`;
        `\a (x:(complex->complex)->complex).
            group_zpow (gamma0_period_lattice_group M) x a`;
        `gamma0_cusp_dual M`;
        `\a (x:(complex->complex)->complex) (f:complex->complex).
            a * x f`;
        `pm:((complex#((complex->complex)->complex)->int)->bool)->
            (complex->complex)->complex`;
        `gamma0_period_lattice_hecke_end M t`;
        `gamma0_period_lattice_hecke_end M t`]
       BASE_CHANGE_MAP_INTERTWINE);
      MP_TAC(ISPECL
       [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
        `gamma0_period_lattice_group M`;
        `\a (x:(complex->complex)->complex).
            group_zpow (gamma0_period_lattice_group M) x a`;
        `gamma0_cusp_dual M`;
        `\a (x:(complex->complex)->complex) (f:complex->complex).
            cnj a * x f`;
        `qm:((complex#((complex->complex)->complex)->int)->bool)->
            (complex->complex)->complex`;
        `gamma0_period_lattice_hecke_end M t`;
        `gamma0_period_lattice_hecke_end M t`]
       BASE_CHANGE_MAP_INTERTWINE)] THEN
    REWRITE_TAC[] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                    MODULE_GAMMA0_CUSP_DUAL; GAMMA0_CUSP_DUAL_HECKE_END];
       DISCH_THEN(MP_TAC o SPEC
        `y:(complex#((complex->complex)->complex)->int)->bool`) THEN
       ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`gamma0_cusp_dual M`;
      `\a (x:(complex->complex)->complex) (f:complex->complex). a * x f`;
      `gamma0_period_lattice_group M`; `\x:(complex->complex)->complex. x`;
      `bs:((complex->complex)->complex)->bool`; `gl:num->bool`;
      `\l. gamma0_period_lattice_hecke_end M (heckerest M (hecke l 2))`;
      `\l. gamma0_period_lattice_hecke_end M (heckerest M (hecke l 2))`;
      `\l. qcoefficient (&1) fm l`]
     COMPLEX_LATTICE_COMMON_EIGENSPACE_DIMENSION) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_GAMMA0_CUSP_DUAL;
                      GAMMA0_PERIOD_LATTICE_GROUP_SUBSET_CUSP_DUAL] THEN
      REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      USE_THEN "good" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(l:num) IN gl`))) THEN
      USE_THEN "tt" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `heckerest M (hecke l 2) IN
        ring_carrier(gamma0_hecke_algebra M {})`))) THEN
      ASM_SIMP_TAC[GAMMA0_CUSP_DUAL_HECKE_END];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`t:(num->num)->int`;
    `y:(complex#((complex->complex)->complex)->int)->bool`] THEN
  INTRO_TAC "th te yin yeig" THEN
  SUBGOAL_THEN
   `gamma0_hecke_proj M t IN ring_carrier(gamma0_hecke_algebra M {})`
  (LABEL_TAC "tp") THENL
   [MP_TAC(SPEC `M:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "pinj" MATCH_MP_TAC THEN
  USE_THEN "tp" (fun tp -> USE_THEN "yin" (fun yin ->
    USE_THEN "pqi" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ tp yin)]))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "tt" (fun th -> USE_THEN "tp" (fun tp ->
      STRIP_ASSUME_TAC(MATCH_MP th tp))) THEN
    MP_TAC(ISPECL
     [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
      `gamma0_period_lattice_group M`;
      `\a (x:(complex->complex)->complex).
          group_zpow (gamma0_period_lattice_group M) x a`;
      `gamma0_period_lattice_group M`;
      `\a (x:(complex->complex)->complex).
          group_zpow (gamma0_period_lattice_group M) x a`;
      `gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t)`]
     BASE_CHANGE_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    USE_THEN "kill1" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "good" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(l:num) IN gl`))) THEN
    USE_THEN "yin" (fun yin -> USE_THEN "pqi" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (CONJ (ASSUME
       `heckerest M (hecke l 2) IN
        ring_carrier(gamma0_hecke_algebra M {})`) yin))])) THEN
    USE_THEN "yeig" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(l:num) IN gl`)]) THEN
    ASM_SIMP_TAC[];
    USE_THEN "kill1" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "good" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(l:num) IN gl`))) THEN
    USE_THEN "yin" (fun yin -> USE_THEN "pqi" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (CONJ (ASSUME
       `heckerest M (hecke l 2) IN
        ring_carrier(gamma0_hecke_algebra M {})`) yin))])) THEN
    USE_THEN "yeig" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(l:num) IN gl`)]) THEN
    ASM_SIMP_TAC[]]);;

the_interface := mg_eigenplane_lat_saved_interface;;
type_invention_error := mg_eigenplane_lat_saved_tie;;
