(* ========================================================================= *)
(* FLT/modcurve_prolongself.ml: the valuation of the base field kb below     *)
(* the Gauss prolongation extends to a regular prolongation of the modular   *)
(* function field modular_function_field_bar kb h N whose residue field is   *)
(* the function field x0_function_field_full k N of level N over the residue *)
(* field k of characteristic N. Route: the Gauss valuation ring W and its    *)
(* reduction r come from FLT/laurentprimitive.ml                             *)
(* (MODULAR_FUNCTION_FIELD_BAR_GAUSS_REGULAR_PROLONGATION,                   *)
(* X0_FUNCTION_FIELD_FULL_SUBSET_GAUSS_RESIDUES); the opposite inclusion     *)
(* IMAGE r W SUBSET x0_function_field_full k N is proved here by a degree    *)
(* count over the reduction of j and the Fricke involution                   *)
(* (MODULAR_FUNCTION_FIELD_BAR_GAUSS_RESIDUES_SUBSET_X0_FULL). No new        *)
(* definitions. Numeral priority: num, pinned after the needs;               *)
(* prioritize_real at the end.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)


needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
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
needs "100/green.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_charpred.ml";;
needs "FLT/modcurve_frickefull.ml";;
needs "FLT/modcurve_sumordjbar.ml";;
needs "FLT/laurentprimitive.ml";;
let modcurve_prolongself_saved_interface = !the_interface;;
prioritize_complex();;

prioritize_num();;

(* General lemma of the Fricke/degree part of the main theorem below. *)
let LAURENT_QEXPAND_MODULAR_JQ_POW_SUM_EQ_0 = prove
 (`!(k:A ring) N c.
   field k /\ ~(N = 0) /\
   (!i. i < N ==> ?y. y IN ring_carrier(laurent_field k) /\
                      c i = laurent_qexpand k N y) /\
   ring_sum (laurent_field k) {i | i < N}
    (\i. ring_mul (laurent_field k) (c i)
          (ring_pow (laurent_field k) (modular_jq k) i)) =
   ring_0(laurent_field k)
   ==> !i. i < N ==> c i = ring_0(laurent_field k)`,
  let ilemma = prove
   (`!N a a0 i i0. i < N /\ i0 < N /\ &N * a - &i:int = &N * a0 - &i0
                   ==> i = i0`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT]) THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC
     (INT_ARITH `a:int = a0 \/ a0 + &1 <= a \/ a + &1 <= a0`) THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [MP_TAC(ISPECL [`&N:int`; `a0 + &1:int`; `a:int`] INT_LE_LMUL);
      MP_TAC(ISPECL [`&N:int`; `a + &1:int`; `a0:int`] INT_LE_LMUL)] THEN
    ASM_REWRITE_TAC[INT_POS; INT_ADD_LDISTRIB; INT_MUL_RID] THEN
    ASM_INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `y:num->((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_ORD_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `t = \i. ring_mul (laurent_field k) (c i)
             (ring_pow (laurent_field k) (modular_jq (k:A ring)) i)` THEN
  SUBGOAL_THEN
   `!i. i < N
        ==> (t:num->((1->num)->A)#((1->num)->A)->bool) i IN
            ring_carrier(laurent_field k) /\
            (c i = ring_0(laurent_field k) ==> t i = ring_0(laurent_field k)) /\
            (~(c i = ring_0(laurent_field k))
             ==> ~(t i = ring_0(laurent_field k)) /\
                 laurent_ord k (t i) = &N * laurent_ord k (y i) - &i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN EXPAND_TAC "t" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) (modular_jq k) i IN
      ring_carrier(laurent_field (k:A ring)) /\
      ~(ring_pow (laurent_field k) (modular_jq k) i = ring_0(laurent_field k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; RING_MUL; RING_MUL_LZERO] THEN
    ASM_CASES_TAC `(y:num->((1->num)->A)#((1->num)->A)->bool) i =
                   ring_0(laurent_field k)` THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_ZERO_IFF; RING_0; RING_MUL_LZERO;
                 RING_POW] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 LAURENT_QEXPAND; LAURENT_QEXPAND_EQ_ZERO_IFF; LAURENT_ORD_MUL;
                 LAURENT_ORD_POW; LAURENT_ORD_QEXPAND] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `i1:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\i. laurent_ord k ((t:num->((1->num)->A)#((1->num)->A)->bool) i)`;
    `{i | i < (N:num) /\ ~(c i = ring_0(laurent_field (k:A ring)))}`]
   FINITE_INT_MIN_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < N}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `{i:num | i < N} = 0..N-1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `laurent_ord k
                   ((t:num->((1->num)->A)#((1->num)->A)->bool) i0)`;
                 `t:num->((1->num)->A)#((1->num)->A)->bool`; `N - 1`]
   LAURENT_COEFF_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < (N:num)` ASSUME_TAC THENL [ASM_ARITH_TAC;
        ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (laurent_field k) (0..N-1)
     (t:num->((1->num)->A)#((1->num)->A)->bool) =
    ring_0(laurent_field (k:A ring))`
  SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SIMP_TAC[LRF_COEFF_0; ASSUME `field (k:A ring)`] THEN
  SUBGOAL_THEN
   `ring_sum k (0..N-1)
     (\j. laurent_coeff k
           (laurent_ord k ((t:num->((1->num)->A)#((1->num)->A)->bool) i0))
           (t j)) =
    ring_sum k (0..N-1)
     (\j. if j = i0 then laurent_coeff k (laurent_ord k (t i0)) (t i0)
          else ring_0 (k:A ring))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `j < (N:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `c (j:num) = ring_0(laurent_field (k:A ring))` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[LRF_COEFF_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(t:num->((1->num)->A)#((1->num)->A)->bool) j`] LAURENT_ORD) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(INT_ARITH `a:int <= b /\ ~(a = b) ==> a < b`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(j:num = i0)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ilemma THEN
    MAP_EVERY EXISTS_TAC
     [`N:num`;
      `laurent_ord k ((y:num->((1->num)->A)#((1->num)->A)->bool) j)`;
      `laurent_ord k ((y:num->((1->num)->A)#((1->num)->A)->bool) i0)`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(t:num->((1->num)->A)#((1->num)->A)->bool) i0`] LAURENT_ORD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_coeff k
     (laurent_ord k ((t:num->((1->num)->A)#((1->num)->A)->bool) i0))
     (t i0) IN ring_carrier k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `0 <= i0 /\ i0 <= N - 1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* The residue field of a valuation lying over the prime N has
   characteristic N. *)
let VALUATION_LIES_OVER_RESIDUE_FIELD_CHAR = prove
 (`!(k0:B ring) v m N (kr:C ring) (res:B->C).
   field k0 /\ prime N /\ valuation_lies_over k0 (v,m) N /\ field kr /\
   ring_homomorphism(subring_generated k0 v,kr) res /\
   (!a. a IN v ==> (res a = ring_0 kr <=> a IN m))
   ==> ring_char kr = N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k0:B ring) N IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k0:B ring) v`; `N:num`] RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_OF_NUM_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (kr:C ring) N = ring_0 kr` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `N:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  ASM_MESON_TAC[prime; RING_CHAR_EQ_1; TRIVIAL_RING_10; FIELD_NONTRIVIAL]);;

(* General lemma. *)
let TRANSCENDENTAL_OVER_SUBFIELD_RANGE_SUBRING_GENERATED = prove
 (`!(h:A->B) k l X x.
     field_extension (k,l) h /\ X SUBSET ring_carrier l /\
     field(subring_generated l X) /\ IMAGE h (ring_carrier k) SUBSET X /\
     x IN X /\ transcendental_over (k,l) h x
     ==> transcendental_over
          (subfield_generated (subring_generated l X)
             (IMAGE h (ring_carrier k)),
           subring_generated l X) I x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SUBRING_GENERATED_INC]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) x` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) subfield_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) subring_of subring_generated l X`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subfield_of]) THEN
    REWRITE_TAC[subring_of; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SMT_TAC[SUBRING_GENERATED_INC; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) subfield_of subring_generated l X`
  ASSUME_TAC THENL
   [REWRITE_TAC[subfield_of] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `subring_generated (subring_generated l X) (IMAGE (h:A->B)
        (ring_carrier k)) = subring_generated l (IMAGE h (ring_carrier k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBRING_GENERATED] THEN
      ASM_MESON_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                    SUBFIELD_IMP_SUBRING_OF];
      ASM_MESON_TAC[subfield_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated (subring_generated l X)
      (IMAGE (h:A->B) (ring_carrier k)),subring_generated l X) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subring_generated l X) (IMAGE (h:A->B)
      (ring_carrier k)) = subfield_generated l (IMAGE h (ring_carrier k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBFIELD_GENERATED;
                CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ALGEBRAIC_OVER_RANGE th]) THEN
  MP_TAC(ISPECL [`I:B->B`; `l:B ring`; `l:B ring`;
                 `IMAGE (h:A->B) (ring_carrier k)`; `x:B`]
    ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ALGEBRAIC_FROM_SUBRING_GENERATED THEN
  EXISTS_TAC `X:B->bool` THEN ASM_REWRITE_TAC[]);;

(* General lemma: the residue ring of a regular
   prolongation of a valuation of a field is a field. *)
let REGULAR_PROLONGATION_FIELD_RESIDUE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
     field l /\ regular_prolongation (k,l) h v (fb,s) (w,r) ==> field fb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l (w:B->bool)) = w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC]
      THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_1 l IN (w:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  REWRITE_TAC[field] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `~((r:B->C)(ring_1 l) = ring_0 fb)` MP_TAC THENL
     [ASM_SMT_TAC[RING_INV_1; field]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x:B. x IN w /\ r x = (y:C)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `~(x:B = ring_0 l) /\ ring_inv l x IN w` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(r:B->C)(ring_inv l x)` THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`x:B`; `ring_inv l x:B`] th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN `ring_mul l x (ring_inv l x) = ring_1 (l:B ring)` SUBST1_TAC
      THENL
   [MATCH_MP_TAC RING_MUL_RINV THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ASM_REWRITE_TAC[]]);;

prioritize_real();;

the_interface := modcurve_prolongself_saved_interface;;
