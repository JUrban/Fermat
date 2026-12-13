(* ========================================================================= *)
(* Separability over k(j) of subfields of k((q)): over a perfect field       *)
(* k, every subfield of the Laurent field k((q)) that contains the           *)
(* constants and j and is algebraic over k(j) is separable over k(j).        *)
(* In characteristic p, each element y lies in the finite extension          *)
(* k(j,y), where j (of order -1) is not a p-th power.                        *)
(* No new definitions, overloads or infix. Numeral priority: num,            *)
(* pinned after the needs; prioritize_real at the end, then the              *)
(* interface is restored.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

let modcurve_laurentsep_saved_interface = !the_interface;;

type_invention_error := false;;

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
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
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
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
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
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
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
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
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/curveseparating.ml";;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/modcurve_heckefinite.ml";;

type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* LAURENT_CONST_FIELD_EXTENSION: k((q)) is a field extension of k by the    *)
(* constant embedding.                                                       *)
(* ------------------------------------------------------------------------- *)

let LAURENT_CONST_FIELD_EXTENSION = prove
 (`!k:A ring.
        field k ==> field_extension (k,laurent_field k) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[field_extension; ring_monomorphism] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0:int)`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* RING_MONOMORPHISM_SUBFIELD_INCLUSION: the inclusion of a generated        *)
(* subfield is a ring monomorphism.                                          *)
(* ------------------------------------------------------------------------- *)

let RING_MONOMORPHISM_SUBFIELD_INCLUSION = prove
 (`!r s:A->bool. ring_monomorphism(subfield_generated r s,r) I`,
  SIMP_TAC[ring_monomorphism; RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* TRANSCENDENTAL_OVER_SUBFIELD_GENERATED: an element transcendental over    *)
(* k stays transcendental in a generated subfield containing it and k.       *)
(* ------------------------------------------------------------------------- *)

let TRANSCENDENTAL_OVER_SUBFIELD_GENERATED = prove
 (`!k l (h:A->B) s x.
        field_extension (k,l) h /\ IMAGE h (ring_carrier k) SUBSET s /\
        x IN s /\ transcendental_over (k,l) h x
        ==> transcendental_over (k,subfield_generated l s) h x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier(subfield_generated l s)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_homomorphism(k,subfield_generated l s) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
                 `subfield_generated l (s:B->bool)`; `l:B ring`; `x:B`]
    ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM; RING_MONOMORPHISM_SUBFIELD_INCLUSION]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic and separable elements over a generated subfield of r do not    *)
(* depend on the intermediate generated subfield used as ambient field.      *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_OVER_SUBFIELD_GENERATED_AMBIENT = prove
 (`!(r:A ring) s t x.
        t SUBSET ring_carrier(subfield_generated r s) /\
        x IN ring_carrier(subfield_generated r s)
        ==> (algebraic_over (subfield_generated r t,subfield_generated r s) I x
             <=> algebraic_over (subfield_generated r t,r) I x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `subfield_generated r (t:A->bool)`;
                 `subfield_generated r (s:A->bool)`; `r:A ring`; `x:A`]
    ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[I_O_ID; I_THM; RING_MONOMORPHISM_SUBFIELD_INCLUSION] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION]);;

let SEPARABLE_ELEMENT_SUBFIELD_GENERATED_AMBIENT = prove
 (`!(r:A ring) s t x.
        t SUBSET ring_carrier(subfield_generated r s) /\
        x IN ring_carrier(subfield_generated r s)
        ==> (separable_element (subfield_generated r t,subfield_generated r s)
               I x <=>
             separable_element (subfield_generated r t,r) I x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `subfield_generated r (t:A->bool)`;
                 `subfield_generated r (s:A->bool)`; `r:A ring`; `x:A`]
    SEPARABLE_ELEMENT_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[I_O_ID; I_THM; RING_MONOMORPHISM_SUBFIELD_INCLUSION] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_JQ_NE_LAURENT_POW: j (of order -1) is not an n-th power in        *)
(* k((q)) for n <> 0, 1.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_JQ_NE_LAURENT_POW = prove
 (`!(k:A ring) y n.
        field k /\ ~(n = 0) /\ ~(n = 1) /\ y IN ring_carrier(laurent_field k)
        ==> ~(ring_pow (laurent_field k) y n = modular_jq k)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_ORD_MODULAR_JQ) THEN
  ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`;
                 `n:num`] LAURENT_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (INTEGER_RULE `-- &1:int = a * b ==> a divides &1`)) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ;
                  INT_ARITH `!n. ~(&n:int = -- &1)`]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_SUBFIELD_SEPARABLE_OVER_JQ: over a perfect field k, a             *)
(* subfield of k((q)) containing the constants and j that is algebraic       *)
(* over k(j) is separable over k(j).                                         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_SUBFIELD_SEPARABLE_OVER_JQ = prove
 (`!(k:A ring) s.
    perfect_field k /\
    IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
    modular_jq k IN s /\
    algebraic_extension
     (subfield_generated (subfield_generated (laurent_field k) s)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      subfield_generated (laurent_field k) s) I
    ==> separable_extension
         (subfield_generated (subfield_generated (laurent_field k) s)
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          subfield_generated (laurent_field k) s) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `t = modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier(k:A ring))`
  THEN
  SUBGOAL_THEN `t SUBSET ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[transcendental_over];
      UNDISCH_TAC
       `field_extension (k,laurent_field k) (laurent_const(k:A ring))` THEN
      SIMP_TAC[field_extension; ring_monomorphism; ring_homomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t SUBSET ring_carrier(subfield_generated
                  (laurent_field(k:A ring)) s)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    UNDISCH_TAC `t SUBSET ring_carrier(laurent_field(k:A ring))` THEN
    UNDISCH_TAC `IMAGE (laurent_const k) (ring_carrier(k:A ring)) SUBSET s` THEN
    UNDISCH_TAC `modular_jq(k:A ring) IN s` THEN EXPAND_TAC "t" THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let eq = MATCH_MP SUBFIELD_GENERATED_IDEMPOT_GEN th in
    RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN REWRITE_TAC[eq]) THEN
  ASM_CASES_TAC `ring_char(k:A ring) = 0` THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_CHAR_EQ_0_FIELD_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const(k:A ring)`] THEN
    ASM_SIMP_TAC[LAURENT_CONST; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) = 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  REWRITE_TAC[separable_extension] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `y IN ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SEPARABLE_ELEMENT_SUBFIELD_GENERATED_AMBIENT] THEN
  SUBGOAL_THEN `t SUBSET ring_carrier(subfield_generated
                  (laurent_field(k:A ring)) t)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field(k:A ring)`; `t:(((1->num)->A)#
                   ((1->num)->A)->bool)->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    UNDISCH_TAC `t SUBSET ring_carrier(laurent_field(k:A ring))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `y INSERT t SUBSET ring_carrier(subfield_generated
                  (laurent_field(k:A ring)) (y INSERT t))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field(k:A ring)`; `y INSERT t:(((1->num)->A)#
                   ((1->num)->A)->bool)->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    UNDISCH_TAC `t SUBSET ring_carrier(laurent_field(k:A ring))` THEN
    UNDISCH_TAC `y IN ring_carrier(laurent_field(k:A ring))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`; `y INSERT t:(((1->num)->A)#
                 ((1->num)->A)->bool)->bool`; `t:(((1->num)->A)#
                 ((1->num)->A)->bool)->bool`; `y:((1->num)->A)#
                 ((1->num)->A)->bool`]
    SEPARABLE_ELEMENT_SUBFIELD_GENERATED_AMBIENT) THEN
  ANTS_TAC THENL [POP_ASSUM MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `algebraic_over (subfield_generated (laurent_field k) t,laurent_field k) I
                   (y:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `y:((1->num)->A)#((1->num)->A)->bool`]
      ALGEBRAIC_OVER_SUBFIELD_GENERATED_AMBIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (subfield_generated (laurent_field(k:A ring)) t,
                      subfield_generated (laurent_field k) (y INSERT t)) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_SUBFIELD_GENERATED_ALGEBRAIC_GENS THEN
    EXISTS_TAC `{y:((1->num)->A)#((1->num)->A)->bool}` THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
      UNDISCH_TAC `t SUBSET ring_carrier(subfield_generated
                     (laurent_field(k:A ring)) t)` THEN SET_TAC[];
      UNDISCH_TAC `y INSERT t SUBSET ring_carrier(subfield_generated
                     (laurent_field(k:A ring)) (y INSERT t))` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,subfield_generated (laurent_field k) (y INSERT t))
                    (laurent_const(k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over
     (k,subfield_generated (laurent_field k) (y INSERT t))
     (laurent_const k) (modular_jq(k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSCENDENTAL_OVER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k IN ring_carrier(subfield_generated (laurent_field(k:A ring))
                                   (y INSERT t))` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq k IN
      IMAGE (\z. ring_pow (subfield_generated (laurent_field k) (y INSERT t))
                          z (ring_char k))
            (ring_carrier(subfield_generated (laurent_field(k:A ring))
                            (y INSERT t))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; RING_POW_SUBFIELD_GENERATED; NOT_EXISTS_THM] THEN
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                   `ring_char(k:A ring)`] MODULAR_JQ_NE_LAURENT_POW) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (laurent_field k) (y INSERT t)) t =
    subfield_generated (laurent_field(k:A ring)) t` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    UNDISCH_TAC `y INSERT t SUBSET ring_carrier(subfield_generated
                   (laurent_field(k:A ring)) (y INSERT t))` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field(k:A ring)) (y INSERT t)`;
    `laurent_const(k:A ring)`; `modular_jq(k:A ring)`;
    `modular_jq(k:A ring)`] FUNCTION_FIELD_SEPARATING_NOT_POWER) THEN
  ASM_REWRITE_TAC[separable_extension] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `y INSERT t SUBSET ring_carrier(subfield_generated
                 (laurent_field(k:A ring)) (y INSERT t))` THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_ONE_ADJOIN_JQ: the full modular function field of level 1 is      *)
(* generated over k by j.                                                    *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_laurentsep_saved_interface;;
