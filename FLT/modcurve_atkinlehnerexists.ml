(* ========================================================================= *)
(* FLT/modcurve_atkinlehnerexists.ml: for N nonzero and a prime p not        *)
(* dividing N there is an Atkin-Lehner automorphism of                       *)
(* x0_function_field_full rational_field (N * p): an element of its Galois   *)
(* group over the constants swapping j(q^d) and j(q^(d * p)) for every       *)
(* divisor d of N; its base change to modular_function_field_bar l h         *)
(* (N * p). Route: the full field of level N * p is F(N)(j(q^p))             *)
(* (FULL_EQ_ADJOIN_FULL_DIV_PRIME) with minimal polynomial Phi_p(j, X) over  *)
(* F(N) (JQN_PRIME_MINPOLY_OF_NOT_MEM with                                   *)
(* JQN_PRIME_NOT_MEM_X0_FUNCTION_FIELD_FULL), so the substitution q -> q^p   *)
(* on F(N) extends by j(q^p) -> j (Phi_p is symmetric). That lift s sends    *)
(* j(q^d) to j(q^(d * p)); s(j(q^(d * p))) is a common root of Phi_d(j, Y)   *)
(* and Phi_p(j(q^(d * p)), Y), hence j(q^d) by the general root lemma        *)
(* LAURENT_ZPOLY2_MODULAR_COMMON_ROOT_EQ_QEXPAND_JQ (the coset step of       *)
(* FRICKE_AUT_QEXPAND_EQ, made top-level); then s is an involution of the    *)
(* field (X0_FUNCTION_FIELD_FULL_HOM_EXT). Three general lemmas and a        *)
(* helper. No new definitions, overloads or infixes.                         *)
(* Numeral priority: num, pinned after the needs; prioritize_real at the     *)
(* end, then the interface restored.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)


type_invention_error := false;;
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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
needs "100/perfect.ml";;
needs "Algebra/hopf.ml";;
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
needs "FLT/jqnprimenotmemfull.ml";;
needs "FLT/modcurve_prolongtuple.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_fulldivprime.ml";;
needs "FLT/modcurve_jqsqdeg.ml";;
needs "FLT/modcurve_eqfulldeg.ml";;
needs "FLT/modcurve_lambdafullfour_state.ml";;
let modcurve_atkinlehnerexists_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_complex();;
prioritize_real();;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma: a Laurent series over Q that is a root of                  *)
(* Phi_b(j, Y) and of Phi_a(j(q^(a * b)), Y) is j(q^b).                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ZPOLY2_MODULAR_COMMON_ROOT_EQ_QEXPAND_JQ = prove
 (`!a b (ca:num->num->int) ma (cb:num->num->int) mb y.
     ~(a = 0) /\ ~(b = 0) /\
     (!i j. ma < i \/ ma < j ==> ca i j = &0) /\
     (!j. ca (dedekind_psi a) j = if j = 0 then &1 else &0) /\
     (!i j. dedekind_psi a < i ==> ca i j = &0) /\
     laurent_zpoly2 rational_field ca ma (modular_jq rational_field)
      (laurent_qexpand rational_field a (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field) /\
     (!i j. mb < i \/ mb < j ==> cb i j = &0) /\
     (!j. cb (dedekind_psi b) j = if j = 0 then &1 else &0) /\
     (!i j. dedekind_psi b < i ==> cb i j = &0) /\
     laurent_zpoly2 rational_field cb mb (modular_jq rational_field)
      (laurent_qexpand rational_field b (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field) /\
     y IN ring_carrier(laurent_field rational_field) /\
     laurent_zpoly2 rational_field cb mb (modular_jq rational_field) y =
     ring_0 (laurent_field rational_field) /\
     laurent_zpoly2 rational_field ca ma
      (laurent_qexpand rational_field (a * b) (modular_jq rational_field)) y =
     ring_0 (laurent_field rational_field)
     ==> y = laurent_qexpand rational_field b (modular_jq rational_field)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N = (a:num) * b` THEN
  SUBGOAL_THEN `~((N:num) = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `E = laurent_coeffmap (rational_field,complex_ring) Cx` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
          num)->complex)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
       num)->complex)->bool)) (modular_jq rational_field) = modular_jq
           complex_ring /\
    !n z. ~(n = 0) /\ z IN ring_carrier(laurent_field rational_field)
          ==> (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
              complex)#((1->num)->complex)->bool)) (laurent_qexpand
                  rational_field n z) =
              laurent_qexpand complex_ring n (E z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    SIMP_TAC[MODULAR_JQ_COEFFMAP; LAURENT_COEFFMAP_QEXPAND;
             FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
             RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    ALL_TAC] THEN
  ABBREV_TAC
   `Y = (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
       num)->complex)->bool)) y` THEN
  SUBGOAL_THEN `Y IN ring_carrier(laurent_field complex_ring)` ASSUME_TAC
  THENL
   [EXPAND_TAC "Y" THEN UNDISCH_TAC
     `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
          num)->complex)->bool))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_zpoly2 complex_ring cb mb (modular_jq complex_ring) Y =
    ring_0 (laurent_field complex_ring) /\
    laurent_zpoly2 complex_ring ca ma
     (laurent_qexpand complex_ring N (modular_jq complex_ring)) Y =
    ring_0 (laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `E:(((1->num)->real)#
         ((1->num)->real)->bool)->(((1->num)->complex)#((1->num)->complex)->
             bool)`;
        `cb:num->num->int`; `mb:num`; `modular_jq rational_field`;
        `y:((1->num)->real)#((1->num)->real)->bool`]
        RING_HOMOMORPHISM_LAURENT_ZPOLY2);
      MP_TAC(ISPECL [`rational_field`; `complex_ring`; `E:(((1->num)->real)#
          ((1->num)->real)->bool)->(((1->num)->complex)#((1->num)->complex)->
              bool)`;
        `ca:num->num->int`; `ma:num`;
        `laurent_qexpand rational_field N (modular_jq rational_field)`;
        `y:((1->num)->real)#((1->num)->real)->bool`]
        RING_HOMOMORPHISM_LAURENT_ZPOLY2)] THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; LAURENT_QEXPAND] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN ring_carrier complex_ring /\
     ring_order complex_ring z = b ==> ~(z = ring_0 complex_ring)` ASSUME_TAC
  THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `z:complex`; `b:num`] RING_ORDER_EQ_LEAST)
        THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL;
        FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN ring_carrier complex_ring /\
     ring_order complex_ring z = a ==> ~(z = ring_0 complex_ring)` ASSUME_TAC
  THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `z:complex`; `a:num`] RING_ORDER_EQ_LEAST)
        THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL;
        FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:num`; `cb:num->num->int`; `mb:num`]
    MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zb:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`complex_ring`; `b:num`; `cb:num->num->int`; `mb:num`;
    `zb:complex`; `I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool)`; `laurent_qexpand
            complex_ring b Y`]
    MODULAR_POLYNOMIAL_DATA_ROOT_COSETCONJ) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_I; I_THM;
               LAURENT_QEXPAND] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `cb:num->num->int`; `mb:num`; `b:num`;
      `modular_jq complex_ring`; `Y:(((1->num)->complex)#((1->num)->complex)->
          bool)`] LAURENT_QEXPAND_ZPOLY2) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num` MP_TAC) THEN
  SPEC_TAC(`t:num#num#num`,`t:num#num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`al:num`; `be:num`; `de:num`] THEN
  ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((al:num) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `ca:num->num->int`; `ma:num`]
    MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `za:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`complex_ring`; `a:num`; `ca:num->num->int`; `ma:num`;
    `za:complex`; `laurent_qexpand complex_ring b`; `Y:(((1->num)->complex)#
        ((1->num)->complex)->bool)`]
    MODULAR_POLYNOMIAL_DATA_ROOT_COSETCONJ) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_LAURENT_QEXPAND;
               LAURENT_QEXPAND_QEXPAND] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`complex_ring`; `b:num`] THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':num#num#num` MP_TAC) THEN
  SPEC_TAC(`t':num#num#num`,`t':num#num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`al':num`; `be':num`; `de':num`] THEN
  ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((al':num) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `za:complex`; `zb:complex`; `b:num`;
    `al:num`; `be:num`; `de:num`; `al':num`; `be':num`; `Y:(((1->num)->complex)#
        ((1->num)->complex)->bool)`]
    LAURENT_QEXPAND_COSETSUBST_JQ_EQ) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LAURENT_COSETCONJ]) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "Y" THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `rational_field` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND] THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
              RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP th
   (ASSUME `y IN ring_carrier(laurent_field rational_field)`)))]) THEN
  MP_TAC(ISPECL [`rational_field`; `b:num`; `modular_jq rational_field`]
    LAURENT_QEXPAND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun th' ->
    REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP th' (CONJUNCT1 th)))])) THEN
  MP_TAC(ISPECL [`complex_ring`; `b:num`; `modular_jq complex_ring`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  COND_CASES_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `E (modular_jq rational_field) = modular_jq complex_ring`)) THEN
    EXPAND_TAC "E" THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_0
        THEN
    REWRITE_TAC[RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX]]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: the divisors of N * p for a prime p not dividing N         *)
(* are the divisors d of N and the products d * p.                           *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_MUL_PRIME_CASES = prove
 (`!N p e. prime p /\ ~(p divides N) /\ e divides N * p
           ==> e divides N \/ ?d. d divides N /\ e = d * p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`e:num`; `p:num`] PRIME_COPRIME_STRONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    EXISTS_TAC `d:num` THEN REWRITE_TAC[MULT_SYM] THEN
    MATCH_MP_TAC(fst(EQ_IMP_RULE(SPEC_ALL(UNDISCH(SPECL
      [`d:num`; `N:num`; `p:num`] DIVIDES_LMUL2_EQ))))) THEN
    UNDISCH_TAC `(p:num) * d divides N * p` THEN REWRITE_TAC[MULT_SYM];
    DISJ1_TAC THEN MATCH_MP_TAC COPRIME_DIVPROD THEN
    EXISTS_TAC `p:num` THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: a ring homomorphism from the full field of level n to      *)
(* the Laurent field carries laurent_zpoly2 relations.                       *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ZPOLY2_X0_FUNCTION_FIELD_FULL_HOMOMORPHIC_IMAGE = prove
 (`!n (s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)) (c:num->num->int) m x y.
     ring_homomorphism(x0_function_field_full rational_field n,
                       laurent_field rational_field) s /\
     x IN ring_carrier(x0_function_field_full rational_field n) /\
     y IN ring_carrier(x0_function_field_full rational_field n) /\
     laurent_zpoly2 rational_field c m x y =
     ring_0 (laurent_field rational_field)
     ==> laurent_zpoly2 rational_field c m (s x) (s y) =
         ring_0 (laurent_field rational_field)`,
  SUBGOAL_THEN
   `!n. laurent_const rational_field (ring_of_int rational_field n) =
        ring_of_int (laurent_field rational_field) n`
  ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rational_field`;
      `IMAGE (laurent_const rational_field) (ring_carrier rational_field)
       UNION
       {x | ?d. ~(d = 0) /\ d divides n /\
                x = laurent_qexpand rational_field d
                      (modular_jq rational_field)}`;
      `laurent_field rational_field`;
      `s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`;
      `c:num->num->int`; `m:num`;
      `x:((1->num)->real)#((1->num)->real)->bool`;
      `y:((1->num)->real)#((1->num)->real)->bool`]
     LAURENT_ZPOLY2_SUBFIELD_HOMOMORPHIC_IMAGE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[x0_function_field_full]) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
      is_comb(concl th) && fst(strip_comb(concl th)) = `ring_homomorphism:
       ((((1->num)->real)#((1->num)->real)->bool)ring#
        (((1->num)->real)#((1->num)->real)->bool)ring)->
       ((((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))->bool`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LAURENT_ZPOLY2] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helper: the substitution q -> q^p on the full field of level N lifts      *)
(* to the full field of level N * p with j(q^p) -> j, into itself.           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_X0_FUNCTION_FIELD_FULL_PRIME_QEXPAND_LIFT = prove
 (`!N p.
     ~(N = 0) /\ prime p /\ ~(p divides N)
     ==> ?s. ring_homomorphism
               (x0_function_field_full rational_field (N * p),
                laurent_field rational_field) s /\
             (!x. x IN ring_carrier(x0_function_field_full rational_field N)
                  ==> s x = laurent_qexpand rational_field p x) /\
             s (laurent_qexpand rational_field p (modular_jq rational_field)) =
             modular_jq rational_field /\
             (!x. x IN ring_carrier
                         (x0_function_field_full rational_field (N * p))
                  ==> s x IN ring_carrier
                               (x0_function_field_full rational_field
                                  (N * p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field rational_field)
      (ring_carrier(x0_function_field_full rational_field N)) =
    x0_function_field_full rational_field N`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full rational_field N) subfield_of
    laurent_field rational_field /\
    ring_carrier(x0_function_field_full rational_field (N * p)) subfield_of
    laurent_field rational_field`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n d. ~(d = 0) /\ d divides n
          ==> laurent_qexpand rational_field d (modular_jq rational_field) IN
              ring_carrier(x0_function_field_full rational_field n)`
  ASSUME_TAC THENL
   [MESON_TAC[X0_FULL_QEXPAND_MODULAR_JQ; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. modular_jq rational_field IN
        ring_carrier(x0_function_field_full rational_field n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `1`]) THEN
    SIMP_TAC[MODULAR_JQN_ONE; FIELD_RATIONAL_FIELD; DIVIDES_1; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand rational_field p (modular_jq rational_field) IN
      ring_carrier(x0_function_field_full rational_field N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC JQN_PRIME_NOT_MEM_X0_FUNCTION_FIELD_FULL THEN
    ASM_SIMP_TAC[FINRANK_ADJOIN_JQN_EQ_DEDEKIND_PSI;
                 X0_FUNCTION_FIELD_EQ_FULL];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL
   [`ring_carrier(x0_function_field_full rational_field N)`;
    `p:num`; `c:num->num->int`; `m:num`] JQN_PRIME_MINPOLY_OF_NOT_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = minimal_polynomial
         (x0_function_field_full rational_field N,
          laurent_field rational_field) I
         (laurent_qexpand rational_field p (modular_jq rational_field))` THEN
  SUBGOAL_THEN
   `!a. coeff a (P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) =
        ring_sum (laurent_field rational_field) (0..m)
         (\b. ring_mul (laurent_field rational_field)
               (laurent_const rational_field
                 (ring_of_int rational_field ((c:num->num->int) a b)))
               (ring_pow (laurent_field rational_field)
                 (modular_jq rational_field) b))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[coeff]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try lhs(concl th) =
        `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`
    with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `field_extension(x0_function_field_full rational_field N,
                    laurent_field rational_field) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x0_function_field_full; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`;
    `x0_function_field_full rational_field N`;
    `laurent_field rational_field`;
    `laurent_qexpand rational_field p (modular_jq rational_field)`]
   MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_deg (x0_function_field_full rational_field N)
     (P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) <= m`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DEDEKIND_PSI_PRIME) THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0` THEN
    DISCH_THEN(MP_TAC o SPECL [`dedekind_psi p`; `0`]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial (x0_function_field_full rational_field N)
     (P:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `P IN ring_carrier
           (poly_ring (x0_function_field_full rational_field N) (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field rational_field)
     (laurent_qexpand rational_field p) /\
    ring_homomorphism(x0_function_field_full rational_field N,
                      laurent_field rational_field)
     (laurent_qexpand rational_field p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    TRY(REWRITE_TAC[x0_function_field_full] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. laurent_qexpand rational_field p (coeff a P) =
        ring_sum (laurent_field rational_field) (0..m)
         (\b. ring_mul (laurent_field rational_field)
               (laurent_const rational_field
                 (ring_of_int rational_field ((c:num->num->int) a b)))
               (ring_pow (laurent_field rational_field)
                 (laurent_qexpand rational_field p (modular_jq rational_field))
                 b))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o
      PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      lhand o snd)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
        lhand o snd)) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW th)
        (ASSUME `modular_jq rational_field IN
                 ring_carrier(laurent_field rational_field)`)]) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field p (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (laurent_field rational_field)
     (laurent_qexpand rational_field p o
      minimal_polynomial
       (x0_function_field_full rational_field N,
        laurent_field rational_field) I
       (laurent_qexpand rational_field p (modular_jq rational_field)))
     (modular_jq rational_field) =
    ring_0 (laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`x0_function_field_full rational_field N`;
      `laurent_field rational_field`; `laurent_qexpand rational_field p`;
      `\v:1. modular_jq rational_field`;
      `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`]
     POLY_EXTEND_EVALUATE) THEN
    ASM_REWRITE_TAC[GSYM poly_eval] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`x0_function_field_full rational_field N`;
      `laurent_field rational_field`; `laurent_qexpand rational_field p`;
      `\v:1. modular_jq rational_field`;
      `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`; `m:num`]
     POLY_EXTEND_UNIVARIATE_LE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `laurent_zpoly2 rational_field c m
       (laurent_qexpand rational_field p (modular_jq rational_field))
       (modular_jq rational_field)` THEN
    CONJ_TAC THENL [REWRITE_TAC[LAURENT_ZPOLY2]; ALL_TAC] THEN
    UNDISCH_TAC
     `!x y. x IN ring_carrier(laurent_field rational_field) /\
            y IN ring_carrier(laurent_field rational_field)
            ==> laurent_zpoly2 rational_field c m x y =
                laurent_zpoly2 rational_field c m y x` THEN
    DISCH_THEN(MP_TAC o SPECL
     [`laurent_qexpand rational_field p (modular_jq rational_field)`;
      `modular_jq rational_field`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x0_function_field_full rational_field N`;
    `laurent_field rational_field`; `laurent_field rational_field`;
    `I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`;
    `laurent_qexpand rational_field p`;
    `laurent_qexpand rational_field p (modular_jq rational_field)`;
    `modular_jq rational_field`]
   SIMPLE_ALGEBRAIC_EXTEND_HOMOMORPHISM_ROOT) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `h:(((1->num)->real)#((1->num)->real)->bool)->
      (((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier rational_field
        ==> laurent_const rational_field c IN
            ring_carrier(x0_function_field_full rational_field N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (laurent_field rational_field)
     (laurent_qexpand rational_field p (modular_jq rational_field) INSERT
      IMAGE I (ring_carrier(x0_function_field_full rational_field N))) =
    x0_function_field_full rational_field (N * p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`;
      `x0_function_field_full rational_field N`;
      `laurent_field rational_field`;
      `laurent_qexpand rational_field p (modular_jq rational_field)`]
     SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`N:num`; `p:num`; `0`] FULL_EQ_ADJOIN_FULL_DIV_PRIME) THEN
    ASM_REWRITE_TAC[EXP; EXP_1; ADD_CLAUSES; MULT_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IMAGE_I] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `t SUBSET k ==> (a:A) INSERT k = t UNION (a INSERT k)`)
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_homomorphism
     (subring_generated (laurent_field rational_field)
       (laurent_qexpand rational_field p (modular_jq rational_field) INSERT
        IMAGE I (ring_carrier(x0_function_field_full rational_field N))),
      laurent_field rational_field) h` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(x0_function_field_full rational_field (N * p))
         ==> h x IN ring_carrier(laurent_field rational_field)) /\
    h (ring_0 (laurent_field rational_field)) =
    ring_0 (laurent_field rational_field) /\
    h (ring_1 (laurent_field rational_field)) =
    ring_1 (laurent_field rational_field) /\
    (!x. x IN ring_carrier(x0_function_field_full rational_field (N * p))
         ==> h (ring_neg (laurent_field rational_field) x) =
             ring_neg (laurent_field rational_field) (h x)) /\
    (!x y. x IN ring_carrier(x0_function_field_full rational_field (N * p)) /\
           y IN ring_carrier(x0_function_field_full rational_field (N * p))
           ==> h (ring_add (laurent_field rational_field) x y) =
               ring_add (laurent_field rational_field) (h x) (h y)) /\
    (!x y. x IN ring_carrier(x0_function_field_full rational_field (N * p)) /\
           y IN ring_carrier(x0_function_field_full rational_field (N * p))
           ==> h (ring_mul (laurent_field rational_field) x y) =
               ring_mul (laurent_field rational_field) (h x) (h y))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_homomorphism(x0_function_field_full rational_field (N * p),
                        laurent_field rational_field) h`) THEN
    REWRITE_TAC[x0_function_field_full; ring_homomorphism; SUBFIELD_GENERATED;
                SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `ring_carrier(x0_function_field_full rational_field (N * p)) subfield_of
    laurent_field rational_field`) THEN
  REWRITE_TAC[subfield_of; subring_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field_full rational_field N)
        ==> x IN ring_carrier(x0_function_field_full rational_field (N * p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET; x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field_full rational_field N)
        ==> laurent_qexpand rational_field p x IN
            ring_carrier(x0_function_field_full rational_field (N * p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field rational_field`; `laurent_field rational_field`;
      `laurent_qexpand rational_field p`;
      `IMAGE (laurent_const rational_field) (ring_carrier rational_field)
       UNION
       {x | ?d. ~(d = 0) /\ d divides N /\
                x = laurent_qexpand rational_field d
                      (modular_jq rational_field)}`]
     SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
        ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
        REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        CONJ_TAC THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
        ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM x0_function_field_full] THEN DISCH_TAC THEN
    X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field p x IN
      ring_carrier(subfield_generated (laurent_field rational_field)
       (IMAGE (laurent_qexpand rational_field p)
         (IMAGE (laurent_const rational_field) (ring_carrier rational_field)
          UNION
          {x | ?d. ~(d = 0) /\ d divides N /\
                   x = laurent_qexpand rational_field d
                         (modular_jq rational_field)})))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`laurent_qexpand rational_field p x`,
             `y:((1->num)->real)#((1->num)->real)->bool`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; FIELD_RATIONAL_FIELD] THEN
      MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; MULT_EQ_0] THEN
      GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
      MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (subring_generated (laurent_field rational_field)
                (laurent_qexpand rational_field p (modular_jq rational_field)
                 INSERT
                 IMAGE I
                  (ring_carrier(x0_function_field_full rational_field N))))
        ==> x IN ring_carrier(x0_function_field_full rational_field (N * p)) /\
            h x IN ring_carrier(x0_function_field_full rational_field (N * p))`
  MP_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
    REWRITE_TAC[IN_INSERT; IMAGE_I] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_THEN(DISJ_CASES_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL];
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  EXISTS_TAC
   `h:(((1->num)->real)#((1->num)->real)->bool)->
      (((1->num)->real)#((1->num)->real)->bool)` THEN
  ASM_SIMP_TAC[]);;

let EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD = prove
 (`!N p. ~(N = 0) /\ prime p /\ ~(p divides N)
        ==> ?s. s IN group_carrier
                      (galois_group
                        (rational_field,
                         x0_function_field_full rational_field (N * p))
                        (laurent_const rational_field)) /\
                is_atkin_lehner_aut_full N p s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`N:num`; `p:num`]
    EXISTS_X0_FUNCTION_FIELD_FULL_PRIME_QEXPAND_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `h:(((1->num)->real)#((1->num)->real)->bool)->
      (((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n d. ~(d = 0) /\ d divides n
          ==> laurent_qexpand rational_field d (modular_jq rational_field) IN
              ring_carrier(x0_function_field_full rational_field n)`
  ASSUME_TAC THENL
   [MESON_TAC[X0_FULL_QEXPAND_MODULAR_JQ; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0)
        ==> laurent_qexpand rational_field d (modular_jq rational_field) IN
            ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field_full rational_field N)
        ==> x IN ring_carrier(x0_function_field_full rational_field (N * p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET; x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0) /\ d divides N
        ==> h (laurent_qexpand rational_field d (modular_jq rational_field)) =
            laurent_qexpand rational_field (d * p) (modular_jq rational_field)`
  (LABEL_TAC "H1") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:num->num->int) m x y.
      x IN ring_carrier(x0_function_field_full rational_field (N * p)) /\
      y IN ring_carrier(x0_function_field_full rational_field (N * p)) /\
      laurent_zpoly2 rational_field c m x y =
      ring_0 (laurent_field rational_field)
      ==> laurent_zpoly2 rational_field c m (h x) (h y) =
          ring_0 (laurent_field rational_field)`
  (LABEL_TAC "S") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_ZPOLY2_X0_FUNCTION_FIELD_FULL_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(N:num) * p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0) /\ d divides N
        ==> h (laurent_qexpand rational_field (d * p)
                (modular_jq rational_field)) =
            laurent_qexpand rational_field d (modular_jq rational_field)`
  (LABEL_TAC "H2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `d:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cd:num->num->int`
     (X_CHOOSE_THEN `md:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC `p:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cp:num->num->int`
     (X_CHOOSE_THEN `mp:num` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field (d * p) (modular_jq rational_field) IN
      ring_carrier(x0_function_field_full rational_field (N * p)) /\
      laurent_qexpand rational_field p (modular_jq rational_field) IN
      ring_carrier(x0_function_field_full rational_field (N * p)) /\
      laurent_qexpand rational_field d (modular_jq rational_field) IN
      ring_carrier(x0_function_field_full rational_field (N * p))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
      ASM_REWRITE_TAC[MULT_EQ_0; FIELD_RATIONAL_FIELD] THEN
      MP_TAC(ASSUME `(d:num) divides N`) THEN
      MESON_TAC[DIVIDES_MUL2; DIVIDES_REFL; DIVIDES_LMUL; DIVIDES_RMUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `d:num`; `cp:num->num->int`; `mp:num`;
      `cd:num->num->int`; `md:num`;
      `(h:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool))
       (laurent_qexpand rational_field (d * p) (modular_jq rational_field))`]
      LAURENT_ZPOLY2_MODULAR_COMMON_ROOT_EQ_QEXPAND_JQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
   [MP_TAC(ASSUME
     `ring_homomorphism(x0_function_field_full rational_field (N * p),
                        laurent_field rational_field) h`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
     [SYM(ASSUME `h (laurent_qexpand rational_field p
                     (modular_jq rational_field)) =
                  modular_jq rational_field`)] THEN
    USE_THEN "S" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field (d * p) (modular_jq rational_field) =
      laurent_qexpand rational_field p
       (laurent_qexpand rational_field d (modular_jq rational_field))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `cd:num->num->int`; `md:num`; `p:num`;
      `modular_jq rational_field`;
      `laurent_qexpand rational_field d (modular_jq rational_field)`]
      LAURENT_QEXPAND_ZPOLY2) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
    SUBGOAL_THEN
     `laurent_qexpand rational_field (p * d) (modular_jq rational_field) =
      laurent_qexpand rational_field (d * p) (modular_jq rational_field)`
    SUBST1_TAC THENL [REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
    USE_THEN "H1" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [SYM th]) THEN
    USE_THEN "S" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field (d * p) (modular_jq rational_field) =
      laurent_qexpand rational_field d
       (laurent_qexpand rational_field p (modular_jq rational_field))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `cp:num->num->int`; `mp:num`; `d:num`;
      `modular_jq rational_field`;
      `laurent_qexpand rational_field p (modular_jq rational_field)`]
      LAURENT_QEXPAND_ZPOLY2) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e divides (N * p) ==> e divides N \/
        ?d. d divides N /\ e = (d:num) * p`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIVIDES_MUL_PRIME_CASES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full rational_field (N * p),
                      x0_function_field_full rational_field (N * p)) h`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_homomorphism(x0_function_field_full rational_field (N * p),
                        laurent_field rational_field) h`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field_full rational_field (N * p))
        ==> h(h x) = x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(N:num) * p`; `laurent_field rational_field`;
      `(h:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)) o h`;
      `I:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`]
     X0_FUNCTION_FIELD_FULL_HOM_EXT) THEN
    REWRITE_TAC[o_THM; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[x0_function_field_full;
                RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
    REWRITE_TAC[GSYM x0_function_field_full] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `x0_function_field_full rational_field (N * p)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[] THEN USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `~((d:num) = 0)` ASSUME_TAC THENL
       [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[MULT_SYM]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. if x IN ring_carrier(x0_function_field_full rational_field (N * p))
        then (h:(((1->num)->real)#((1->num)->real)->bool)->
                (((1->num)->real)#((1->num)->real)->bool)) x
        else x` THEN
  REWRITE_TAC[IN_GALOIS_GROUP; IS_ATKIN_LEHNER_AUT_FULL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_INVOLUTION THEN SIMP_TAC[] THEN GEN_TAC THEN
    ASM_CASES_TAC
     `x IN ring_carrier(x0_function_field_full rational_field (N * p))` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC
     `\x. if x IN ring_carrier(x0_function_field_full rational_field (N * p))
          then (h:(((1->num)->real)#((1->num)->real)->bool)->
                  (((1->num)->real)#((1->num)->real)->bool)) x
          else x` THEN
    SUBGOAL_THEN
     `ring_homomorphism(x0_function_field_full rational_field (N * p),
                        x0_function_field_full rational_field (N * p))
       (\x. if x IN ring_carrier(x0_function_field_full rational_field (N * p))
            then (h:(((1->num)->real)#((1->num)->real)->bool)->
                    (((1->num)->real)#((1->num)->real)->bool)) x
            else x)`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `h:(((1->num)->real)#((1->num)->real)->bool)->
                    (((1->num)->real)#((1->num)->real)->bool)` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `c:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_const rational_field c IN
      ring_carrier(x0_function_field_full rational_field N)`
    ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD; COND_ID];
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field (d * p) (modular_jq rational_field) IN
      ring_carrier(x0_function_field_full rational_field (N * p)) /\
      laurent_qexpand rational_field d (modular_jq rational_field) IN
      ring_carrier(x0_function_field_full rational_field (N * p))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
      ASM_REWRITE_TAC[MULT_EQ_0; FIELD_RATIONAL_FIELD] THEN
      MP_TAC(ASSUME `(d:num) divides N`) THEN
      MESON_TAC[DIVIDES_MUL2; DIVIDES_REFL; DIVIDES_LMUL; DIVIDES_RMUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* w is base_change_aut of atkin_lehner_involution_full N0 p.                *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_atkinlehnerexists_saved_interface;;
