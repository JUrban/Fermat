(* ========================================================================== *)
(* Chart rings of a base change of a subfield of Q((q)) to the algebraic     *)
(* closure of Q lie in the span of the coefficient images of the chart       *)
(* algebras over Z localized at p, proved by descent of integrality through  *)
(* traces of a finite separable coefficient field; the Igusa case for        *)
(* X_0(N). No new constants; with general lemmas on extensions into          *)
(* algebraically closed fields, trace dual bases and integrality.            *)
(* Theorems:                                                                 *)
(*   CHART_RING_LAURENT_BASE_CHANGE_LE_SPAN_COEFF_EMB_CHART_ALG              *)
(*   IGUSA_SCHEME_CHART_RING_LE_SPAN_COEFF_EMB_CHART_ALG                     *)
(* ========================================================================== *)
(* Pruned for this repository: 4 of the 18 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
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
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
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
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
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
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "FLT/modcurve_integraldescent.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/qbar.ml";;
needs "FLT/twochart.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curvefundid.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := true;;

let chartringspan_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* General lemma: an element of the subring generated over Q by a set s has a *)
(* nonzero integer multiple in the subring generated over Z by s.             *)
(* -------------------------------------------------------------------------- *)

let SUBRING_GENERATED_RATIONAL_IMAGE_NUM_MUL = prove
 (`!(f:A ring) (h:real->A) s a.
        ring_homomorphism(rational_field,f) h /\ s SUBSET ring_carrier f /\
        a IN ring_carrier
              (subring_generated f (IMAGE h (ring_carrier rational_field)
                UNION s))
        ==> ?n. ~(n = 0) /\
                ring_mul f (ring_of_num f n) a IN
                ring_carrier
                 (subring_generated f (IMAGE (ring_of_int f) (:int) UNION s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `z = ring_carrier
    (subring_generated (f:A ring) (IMAGE (ring_of_int f) (:int) UNION s))` THEN
  SUBGOAL_THEN `(z:A->bool) subring_of f` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_of_int (f:A ring) m IN z` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "z" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[RING_OF_INT; IN_UNION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x. x IN z ==> ring_mul (f:A ring) (ring_of_num f n) x IN z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [subring_of]) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `\a:A. a IN ring_carrier f /\
           ?n. ~(n = 0) /\ ring_mul f (ring_of_num f n) a IN z`;
    `IMAGE (h:real->A) (ring_carrier rational_field) UNION s`]
   SUBRING_GENERATED_INDUCT) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c /\ d /\ e /\ f
                     ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
   [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]]]] THENL
   [X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_RATIONAL_FIELD] o
        check (fun th -> can (term_match [] `x IN ring_carrier rational_field`)
                              (concl th))) THEN
      REWRITE_TAC[RATIONAL_ALT] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `?m:int. &q * (x':real) = real_of_int m` STRIP_ASSUME_TAC
      THENL
       [FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
          `abs(x:real) = y ==> x = y \/ x = --y`)) THENL
         [EXISTS_TAC `&p:int`; EXISTS_TAC `-- &p:int`] THEN
        ASM_REWRITE_TAC[int_neg_th; int_of_num_th] THEN
        UNDISCH_TAC `~(q = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (f:A ring) (ring_of_num f q) (h(x':real)) =
        h(ring_mul rational_field (ring_of_num rational_field q) x')`
      SUBST1_TAC THENL
       [FIRST_ASSUM(fun th -> REWRITE_TAC
          [GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
        CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[RING_OF_NUM];
        ALL_TAC] THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; GSYM RING_OF_INT_OF_NUM;
                  RATIONAL_FIELD_OF_INT; int_of_num_th] THEN
      ASM_REWRITE_TAC[GSYM RATIONAL_FIELD_OF_INT] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT];
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[ARITH_EQ; RING_OF_NUM_1; RING_MUL_LID; SET_RULE
        `(s:A->bool) SUBSET t /\ (x:A) IN s ==> x IN t`] THEN
      EXPAND_TAC "z" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM SET_TAC[]];
    REWRITE_TAC[RING_0] THEN EXISTS_TAC `1` THEN
    REWRITE_TAC[ARITH_EQ; RING_MUL_RZERO; RING_OF_NUM] THEN
    ASM_SMT_TAC[subring_of];
    REWRITE_TAC[RING_1] THEN EXISTS_TAC `1` THEN
    REWRITE_TAC[ARITH_EQ; RING_MUL_RID; RING_OF_NUM; RING_OF_NUM_1] THEN
    ASM_SMT_TAC[subring_of];
    X_GEN_TAC `x:A` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[RING_MUL_RNEG; RING_OF_NUM] THEN ASM_SMT_TAC[subring_of];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)))
    THEN ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `m * n:num` THEN
    ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    SUBGOAL_THEN
     `ring_mul (f:A ring) (ring_of_num f (m * n)) (ring_add f x y) =
      ring_add f (ring_mul f (ring_of_num f n)
                   (ring_mul f (ring_of_num f m) x))
                 (ring_mul f (ring_of_num f m)
                   (ring_mul f (ring_of_num f n) y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_MUL] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPECL [`f:A ring`; t] RING_OF_NUM))
        [`m:num`; `n:num`] THEN
      UNDISCH_TAC `(x:A) IN ring_carrier f` THEN
      UNDISCH_TAC `(y:A) IN ring_carrier f` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      SPEC_TAC(`ring_of_num (f:A ring) m`,`a:A`) THEN
      SPEC_TAC(`ring_of_num (f:A ring) n`,`b:A`) THEN RING_TAC;
      ASM_SMT_TAC[subring_of]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)))
    THEN ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `m * n:num` THEN
    ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    SUBGOAL_THEN
     `ring_mul (f:A ring) (ring_of_num f (m * n)) (ring_mul f x y) =
      ring_mul f (ring_mul f (ring_of_num f m) x)
                 (ring_mul f (ring_of_num f n) y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_MUL] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPECL [`f:A ring`; t] RING_OF_NUM))
        [`m:num`; `n:num`] THEN
      UNDISCH_TAC `(x:A) IN ring_carrier f` THEN
      UNDISCH_TAC `(y:A) IN ring_carrier f` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      SPEC_TAC(`ring_of_num (f:A ring) m`,`a:A`) THEN
      SPEC_TAC(`ring_of_num (f:A ring) n`,`b:A`) THEN RING_TAC;
      ASM_SMT_TAC[subring_of]]]);;

(* -------------------------------------------------------------------------- *)
(* General lemma: an element integral over Q[s] has a nonzero integer         *)
(* multiple integral over Z[s].                                               *)
(* -------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_EXISTS_INT_MUL_SUBRING = prove
 (`!(f:A ring) (h:real->A) s x.
        ring_homomorphism(rational_field,f) h /\ s SUBSET ring_carrier f /\
        integral_element
         (subring_generated f (IMAGE h (ring_carrier rational_field) UNION s),f)
         I x
        ==> ?n. ~(n = 0) /\
                integral_element
                 (subring_generated f (IMAGE (ring_of_int f) (:int) UNION
                   s),f) I
                 (ring_mul f (ring_of_num f n) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `z = ring_carrier
    (subring_generated (f:A ring) (IMAGE (ring_of_int f) (:int) UNION s))` THEN
  SUBGOAL_THEN `(z:A->bool) subring_of f` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!n y. y IN z ==> ring_mul (f:A ring) (ring_of_num f n) y IN z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [subring_of]) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    EXPAND_TAC "z" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[RING_OF_INT; IN_UNION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (f:A ring)
      (IMAGE (h:real->A) (ring_carrier rational_field) UNION s)`;
    `f:A ring`; `I:A->A`; `x:A`] INTEGRAL_ELEMENT_EXPLICIT) THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `c:num->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!i. i < d ==> (c:num->A) i IN ring_carrier f` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)
      THEN
    EXISTS_TAC `IMAGE (h:real->A) (ring_carrier rational_field) UNION s` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num. k <= d ==> ?n. ~(n = 0) /\
                       !i. i < k ==> ring_mul (f:A ring) (ring_of_num f n) (c
                         i) IN z`
  (MP_TAC o SPEC `d:num`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `1:num` THEN REWRITE_TAC[LT; ARITH_EQ];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`f:A ring`; `h:real->A`; `s:A->bool`; `(c:num->A) k`]
        SUBRING_GENERATED_RATIONAL_IMAGE_NUM_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `m * n:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:num->A) i IN ring_carrier f` ASSUME_TAC THENL
       [SUBGOAL_THEN `(i:num) < d` (fun th -> ASM_SIMP_TAC[th]) THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[RING_OF_NUM_MUL] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[LT] o
        check (fun th -> concl th = `i < SUC k`)) THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN
         `ring_mul (f:A ring) (ring_mul f (ring_of_num f m) (ring_of_num f n))
            ((c:num->A) k) =
          ring_mul f (ring_of_num f n) (ring_mul f (ring_of_num f m) (c k))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_OF_NUM; RING_MUL_ASSOC] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN
          ASM_SMT_TAC[RING_OF_NUM; RING_MUL_SYM];
          ASM_SIMP_TAC[]];
        SUBGOAL_THEN
         `ring_mul (f:A ring) (ring_mul f (ring_of_num f m) (ring_of_num f n))
            ((c:num->A) i) =
          ring_mul f (ring_of_num f m) (ring_mul f (ring_of_num f n) (c i))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_OF_NUM; RING_MUL_ASSOC]; ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`;
    `\i. ring_mul (f:A ring) (ring_of_num f (n EXP (d - i))) (c i)`] THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION; I_THM] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d - i = SUC(d - i - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP; RING_OF_NUM_MUL]] THEN
    SUBGOAL_THEN `(c:num->A) i IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (f:A ring)
        (ring_mul f (ring_of_num f n) (ring_of_num f (n EXP (d - i - 1))))
        ((c:num->A) i) =
      ring_mul f (ring_of_num f (n EXP (d - i - 1)))
        (ring_mul f (ring_of_num f n) (c i))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM; RING_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[RING_OF_NUM; RING_MUL_SYM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `N = ring_of_num (f:A ring) n` THEN
  SUBGOAL_THEN `(N:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_EXP] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum (f:A ring) {i | i < d}
      (\i. ring_mul f (ring_mul f (ring_pow f N (d - i)) (c i))
                      (ring_pow f (ring_mul f N x) i)) =
    ring_mul f (ring_pow f N d)
     (ring_sum f {i | i < d} (\i. ring_mul f (c i) (ring_pow f x i)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT; RING_MUL; RING_POW;
                 IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:num) = (d - i) + i` (fun th -> GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_POW] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_pow (f:A ring) N (d - i)`;
                   `ring_pow (f:A ring) N i`; `(c:num->A) i`;
                   `ring_pow (f:A ring) x i`] (RING_RULE
     `!r a b c d:A. ring_mul r (ring_mul r a c) (ring_mul r b d) =
                    ring_mul r (ring_mul r a b) (ring_mul r c d)`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  ASM_SIMP_TAC[GSYM RING_ADD_LDISTRIB; RING_POW; RING_SUM; RING_MUL] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]);;

(* -------------------------------------------------------------------------- *)
(* General lemma: the carrier of a chart algebra is the set of integral       *)
(* elements (it is a subring).                                                *)
(* -------------------------------------------------------------------------- *)

let TWO_CHART_CHART_ALG_CARRIER_INTEGRAL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) s.
        ring_carrier(two_chart_chart_alg (r,f) h s) =
        {x | integral_element
              (subring_generated f (IMAGE h (ring_carrier r) UNION s),f)
              I x}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
  MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION]);;

(* -------------------------------------------------------------------------- *)
(* General lemma: integrality over a subring generated, inside a subring s of *)
(* r or inside r itself, is the same for elements of s.                       *)
(* -------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_SUBRING_GENERATED_SUBRING_TRANSFER = prove
 (`!(r:A ring) s t x.
        s subring_of r /\ t SUBSET s /\ x IN s
        ==> (integral_element
              (subring_generated (subring_generated r s) t,
               subring_generated r s) I x <=>
             integral_element (subring_generated r t,r) I x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUBRING_GENERATED_IDEMPOT] THEN
  MP_TAC(ISPECL [`subring_generated r (t:A->bool)`; `r:A ring`; `I:A->A`;
                 `s:A->bool`; `x:A`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION;
                    IMAGE_I] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* The same for the Igusa model: F0 = x0_function_field_full rational_field  *)
(* N, j = modular_jq rational_field, Fb = laurent_base_change                *)
(* (rational_field,kb) h F0 (the same term as modular_function_field_bar kb  *)
(* h N of FLT/jzerohecke.ml, not loaded here).                               *)
(* -------------------------------------------------------------------------- *)

the_interface := chartringspan_saved_interface;;
