(* ========================================================================= *)
(* The Jacobian J_0(N) over an algebraic closure of the rationals as a       *)
(* Galois module over the Hecke algebra, and maximal ideals of its Hecke     *)
(* algebras.                                                                 *)
(*                                                                           *)
(* Setting: k an algebraically closed field of characteristic 0 that is      *)
(* Galois over its prime field (qbar_setting k), h a ring homomorphism of    *)
(* the rational field into k; jzero k h N is J_0(N) over k with the action   *)
(* hecke_module_bar k h N of hecke_alg and the action mg_jzero_act k of the  *)
(* automorphisms of k (FLT/mg_ribet_jzero.ml). Here:                         *)
(*                                                                           *)
(*  - QBAR_SETTING_RATIONAL_FACTS: what the setting gives over the rational  *)
(*    field;                                                                 *)
(*  - JZERO_TORSION_FINITE: the classes of J_0(N) killed by n > 0 are        *)
(*    finitely many (the torsion of the Picard group of a curve);            *)
(*  - JZERO_GALOIS_GROUP_MODULE: J_0(N) is a module over hecke_alg on which  *)
(*    the automorphisms of k act by module homomorphisms, when the Hecke     *)
(*    operators commute;                                                     *)
(*  - JZERO_HECKE_TORSION_FINITE_LEVEL: the torsion of J_0(N) at a set of    *)
(*    elements of hecke_alg that holds p is fixed by the automorphisms that  *)
(*    fix a finite Galois subfield;                                          *)
(*  - GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_LIFT: a maximal ideal of the Hecke  *)
(*    algebra of the cusp forms away from a set of primes lies under a       *)
(*    maximal ideal of the full Hecke algebra (lying over, the extension     *)
(*    being integral);                                                       *)
(*  - HECKE_ALG_MAXIMAL_IDEAL_PREIMAGE, GAMMA0_HECKE_PROJ_OF_NUM,            *)
(*    GAMMA0_HECKE_PROJ_GEN_SUB_OF_INT: the preimage in hecke_alg of a       *)
(*    maximal ideal, and the images of n and of X_l - c, l not in the level. *)
(*  - GAMMA0_PERIOD_LATTICE_HECKE_FINITELY_GENERATED,                        *)
(*    GAMMA0_PERIOD_LATTICE_MAXIMAL_IDEAL_PRODUCT: the period lattice is     *)
(*    finitely generated over the Hecke algebra of the cusp forms, and it is *)
(*    not m times itself for a maximal ideal m.                              *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs lines;  *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_rb_jzero_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/sunits.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/inertia_generators.ml";;
needs "ANT/discriminant_compositum.ml";;
needs "ANT/hermite.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/quadratic_units.ml";;
needs "ANT/stickelberger.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/sunit_rank.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/representations.ml";;
needs "Library/rational_field.ml";;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/green.ml";;
needs "FLT/jonetorsion.ml";;
needs "FLT/modcurve_coeffaut.ml";;
needs "FLT/jzeroopenstab.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_lib.ml";;
type_invention_error := false;;
needs "FLT/jzeromtorsionlevel.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/eisquotient.ml";;
type_invention_error := false;;
needs "FLT/rds_residual.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecresmodexit.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_hecke_tsq_regular.ml";;

let mg_rb_jzero_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The setting over the rational field.                                      *)
(* ------------------------------------------------------------------------- *)

let QBAR_SETTING_RATIONAL_FACTS = prove
 (`!(k:A ring) (h:real->A).
        qbar_setting k /\ ring_homomorphism (rational_field,k) h
        ==> field k /\ algebraically_closed_field k /\ ring_char k = 0 /\
            galois_extension (subfield_generated k {},k) I /\
            algebraic_extension (rational_field,k) h /\
            galois_group (rational_field,k) h =
            galois_group (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL] THEN
  MATCH_MP_TAC ALGEBRAIC_EXTENSION_RATIONAL_OF_PRIME_SUBFIELD THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The classes of J_0(N) killed by n are finitely many, by                   *)
(* CURVE_PIC0_TORSION_FINITE for the function field of X_0(N) over k (as in  *)
(* the proof of JZERO_EXISTS_FINITE_DIMENSIONAL_SMUL_EQ_SELF_OF_TORSION of   *)
(* FLT/jzerotorsionfixed.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_FINITE = prove
 (`!(k:A ring) (h:real->A) N n.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ ~(n = 0)
        ==> FINITE {y | y IN group_carrier (jzero k h N) /\
                        group_pow (jzero k h N) y n =
                        group_id (jzero k h N)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field_extension (k,modular_function_field_bar k h N)
                    (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k,modular_function_field_bar k h N)
               (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) (h:real->A) N`;
    `laurent_const (k:A ring)`; `x:((1->num)->A)#((1->num)->A)->bool`;
    `n:num`] CURVE_PIC0_TORSION_FINITE) THEN
  ASM_REWRITE_TAC[GSYM jzero]);;

(* ------------------------------------------------------------------------- *)
(* J_0(N) as a module over hecke_alg with the automorphisms of k acting by   *)
(* module homomorphisms: MODULE_HECKE_MODULE_BAR, JZERO_GALOIS_ACTION        *)
(* (FLT/jzeromtorsionlevel.ml), GALOIS_GROUP_JZERO_HOMOMORPHISM              *)
(* (FLT/eisquotient.ml) and, for the commutation with the Hecke              *)
(* operators, SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR           *)
(* (FLT/jzerohecke.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let JZERO_GALOIS_GROUP_MODULE = prove
 (`!(k:A ring) (h:real->A) N.
        field k /\ ring_homomorphism (rational_field,k) h /\
        hecke_operators_commute_bar k h N
        ==> group_module hecke_alg
              (galois_group (subfield_generated k {},k) I)
              (jzero k h N,hecke_module_bar k h N) (mg_jzero_act k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_module; FST] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HECKE_MODULE_BAR THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`] JZERO_GALOIS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; mg_jzero_act];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[module_homomorphism; mg_jzero_act] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The torsion of J_0(N) at a set m of elements of hecke_alg that holds p is *)
(* fixed by the automorphisms of k that fix a finite Galois subfield: the    *)
(* torsion is finite, so MTORSION_GALOIS_REP_JZERO_FINITE_LEVEL (FLT/        *)
(* jzeromtorsionlevel.ml) gives a finite set of elements of k, which lies in *)
(* a finite Galois subfield.                                                 *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_TORSION_FINITE_LEVEL = prove
 (`!(k:A ring) (h:real->A) N p m.
        qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
        ~(N = 0) /\ ~(p = 0) /\ ring_of_num hecke_alg p IN m
        ==> ?F0. F0 IN finite_galois_subfields (subfield_generated k {},k) I /\
                 !g. g IN group_carrier
                            (galois_group (subfield_generated k {},k) I) /\
                     (!x. x IN F0 ==> g x = x)
                     ==> !y. y IN hecke_torsion
                                   (jzero k h N,hecke_module_bar k h N) m
                             ==> mg_jzero_act k g y = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`;
                 `m:((num->num)->int)->bool`]
    MTORSION_GALOIS_REP_JZERO_FINITE_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{y | y IN group_carrier (jzero (k:A ring) h N) /\
           group_pow (jzero k h N) y p = group_id (jzero k h N)}` THEN
    ASM_SIMP_TAC[JZERO_TORSION_FINITE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num hecke_alg p`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
      MODULE_HECKE_MODULE_BAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `F0:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
  REWRITE_TAC[hecke_torsion; IN_ELIM_THM; mg_jzero_act] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(s:A->bool) SUBSET F0` THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A maximal ideal of the Hecke algebra away from a set of primes lies under *)
(* a maximal ideal of the full Hecke algebra; the preimage in hecke_alg of a *)
(* maximal ideal; the images of the integers and of X_l - c for a prime l    *)
(* that does not divide the level.                                           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_LIFT = prove
 (`!N sp mS.
        ~(N = 0) /\ maximal_ideal (gamma0_hecke_algebra N sp) mS
        ==> ?mA. maximal_ideal (gamma0_hecke_algebra N {}) mA /\
                 !a. a IN ring_carrier (gamma0_hecke_algebra N sp)
                     ==> (a IN mA <=> a IN mS)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `{}:num->bool`]
    GAMMA0_HECKE_ALGEBRA_INTEGRAL_EXTENSION_MONO) THEN
  ASM_REWRITE_TAC[EMPTY_SUBSET] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra N sp`; `gamma0_hecke_algebra N {}`;
    `I:((complex->complex)->complex->complex)->
       (complex->complex)->complex->complex`;
    `mS:((complex->complex)->complex->complex)->bool`]
    LYING_OVER_INTEGRAL_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM; I_THM] THEN
    X_GEN_TAC `a:(complex->complex)->complex->complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_0 (gamma0_hecke_algebra N {}) = ring_0 (gamma0_hecke_algebra N sp)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `mA:((complex->complex)->complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `mA:((complex->complex)->complex->complex)->bool` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`gamma0_hecke_algebra N sp`; `gamma0_hecke_algebra N {}`;
      `I:((complex->complex)->complex->complex)->
         (complex->complex)->complex->complex`;
      `mA:((complex->complex)->complex->complex)->bool`]
      MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; I_THM] THEN MESON_TAC[]]);;

let HECKE_ALG_MAXIMAL_IDEAL_PREIMAGE = prove
 (`!N mA. maximal_ideal (gamma0_hecke_algebra N {}) mA
          ==> maximal_ideal hecke_alg
                {t | t IN ring_carrier hecke_alg /\
                     gamma0_hecke_proj N t IN mA}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE THEN
  EXISTS_TAC `gamma0_hecke_algebra N {}` THEN
  ASM_REWRITE_TAC[ETA_AX; ring_epimorphism; GAMMA0_HECKE_PROJ_HOMOMORPHISM;
                  GAMMA0_HECKE_PROJ_IMAGE]);;

let GAMMA0_HECKE_PROJ_OF_NUM = prove
 (`!N sp n. gamma0_hecke_proj N (ring_of_num hecke_alg n) =
            ring_of_num (gamma0_hecke_algebra N sp) n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
   (SPEC_ALL GAMMA0_HECKE_PROJ_HOMOMORPHISM)] THEN
  REWRITE_TAC[gamma0_hecke_algebra] THEN
  SIMP_TAC[GAMMA0_HECKE_SUBRING_OF_NUM; GAMMA0_HECKE_ALGEBRA_OPS_FAMILY]);;

let GAMMA0_HECKE_PROJ_GEN_SUB_OF_INT = prove
 (`!N sp l c.
        prime l /\ ~(l divides N)
        ==> gamma0_hecke_proj N
              (ring_sub hecke_alg (hecke_gen l) (ring_of_int hecke_alg c)) =
            ring_sub (gamma0_hecke_algebra N sp) (heckerest N (hecke l 2))
              (ring_of_int (gamma0_hecke_algebra N sp) c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  ASSUME_TAC(SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT]) THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_PROJ_HECKE_GEN; gamma0_hecke_proj_gen] THEN
  REWRITE_TAC[ring_sub; GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
  REWRITE_TAC[gamma0_hecke_algebra] THEN
  SIMP_TAC[GAMMA0_HECKE_SUBRING_OF_INT; GAMMA0_HECKE_ALGEBRA_OPS_FAMILY]);;

(* ------------------------------------------------------------------------- *)
(* The period lattice of Gamma_0(N) is finitely generated over the Hecke     *)
(* algebra of the cusp forms (it has a finite basis over the integers), and  *)
(* it is not m times itself for a maximal ideal m of that algebra (the       *)
(* determinant trick, and the action being faithful).                        *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_HECKE_FINITELY_GENERATED = prove
 (`!N. ~(N = 0)
       ==> finitely_generated_module (gamma0_hecke_algebra N {})
             (gamma0_period_lattice_group N,
              gamma0_period_lattice_hecke_end N)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_MODULE) THEN
  ASM_REWRITE_TAC[gamma0_period_lattice_module] THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_GROUP_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((complex->complex)->complex)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `b:((complex->complex)->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra N {}`;
    `(gamma0_period_lattice_group N,gamma0_period_lattice_hecke_end N)`;
    `b:((complex->complex)->complex)->bool`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[submodule] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[]);;

let GAMMA0_PERIOD_LATTICE_MAXIMAL_IDEAL_PRODUCT = prove
 (`!N mA. ~(N = 0) /\ maximal_ideal (gamma0_hecke_algebra N {}) mA
          ==> ~(module_ideal_product (gamma0_hecke_algebra N {})
                  (gamma0_period_lattice_group N,
                   gamma0_period_lattice_hecke_end N)
                  mA (group_carrier (gamma0_period_lattice_group N)) =
                group_carrier (gamma0_period_lattice_group N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_MODULE) THEN
  ASM_REWRITE_TAC[gamma0_period_lattice_module] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra N {}`; `gamma0_period_lattice_group N`;
    `gamma0_period_lattice_hecke_end N`;
    `mA:((complex->complex)->complex->complex)->bool`]
    MODULE_DETERMINANT_TRICK) THEN
  ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_HECKE_FINITELY_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex->complex`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `c:(complex->complex)->complex->complex`]
    GAMMA0_PERIOD_LATTICE_HECKE_END_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
  ASM_REWRITE_TAC[PROPER_IDEAL] THEN
  SUBGOAL_THEN
   `ring_1 (gamma0_hecke_algebra N {}) =
    ring_neg (gamma0_hecke_algebra N {})
     (ring_sub (gamma0_hecke_algebra N {})
        (ring_0 (gamma0_hecke_algebra N {}))
        (ring_1 (gamma0_hecke_algebra N {})))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN SIMP_TAC[RING_RULE
     `ring_neg r (ring_sub r (ring_0 r) (ring_1 r)):A = ring_1 r`];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[]);;

the_interface := mg_rb_jzero_saved_interface;;
type_invention_error := mg_rb_jzero_saved_tie;;
