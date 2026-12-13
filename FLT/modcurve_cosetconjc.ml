(* ========================================================================= *)
(* The modular polynomial at the coset conjugates of j over C: for           *)
(* modular polynomial data (c,m) of level N > 0, Phi(X, j(q^N)) has the      *)
(* coset conjugates of j at the primitive N-th root of unity                 *)
(* exp(2 pi i / N) as roots, as Laurent series over C. Route: the            *)
(* height-N q-sums of j(q^N) and of the coset substitution of j are          *)
(* j(z) and j((a z + b) / d), so Phi sums to Phi(j(M z), j(z)) = 0 (the      *)
(* modular polynomial vanishes at every M in hnf_prim N), and a Laurent      *)
(* series with zero sums is zero.                                            *)
(* No new definitions, overloads or infix. Numeral priority: num,            *)
(* pinned after the needs; prioritize_real at the end, then the              *)
(* interface is restored.                                                    *)
(* ========================================================================= *)

let modcurve_cosetconjc_saved_interface = !the_interface;;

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
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Library/floor.ml";;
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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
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
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/modcurve_phigensum.ml";;
needs "FLT/modcurve_jqintegral.ml";;
needs "FLT/modcurve_cosetqparam.ml";;
needs "FLT/modcurve_jqgamma0.ml";;
needs "FLT/modcurve_primcoset.ml";;
needs "FLT/modcurve_jqexp.ml";;
needs "FLT/modcurve_cosetconjtransfer.ml";;

type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* HASSUM_QPARAM_LAURENT_CONST: the height-h q-sums of a constant Laurent    *)
(* series over C give the constant.                                          *)
(* ------------------------------------------------------------------------- *)

let HASSUM_QPARAM_LAURENT_CONST = prove
 (`!(h:real) c z.
        ((\i:int. laurent_coeff complex_ring i (laurent_const complex_ring c) *
                  nome h (Cx(real_of_int i) * z)) family_sums c) (:int)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun th ->
    SIMP_TAC[CONJUNCT2(CONJUNCT2 th); COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
  SUBGOAL_THEN
   `(\i:int. (if i = &0 then c else Cx(&0)) *
             nome h (Cx(real_of_int i) * z)) =
    (\i. if i = &0 then c else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; int_of_num_th] THEN
    REWRITE_TAC[nome; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; complex_div;
                CEXP_0; COMPLEX_MUL_RID];
    REWRITE_TAC[USUMS_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* HASSUM_QPARAM_POW_LAURENT_ALL_N and HASSUM_QPARAM_RING_SUM_LAURENT: the *)
(* height-h q-sums of powers and of finite sums of Laurent series over C     *)
(* (HASSUM_QPARAM_MUL_LAURENT, HASSUM_QPARAM_ADD_LAURENT).                   *)
(* ------------------------------------------------------------------------- *)

let HASSUM_QPARAM_POW_LAURENT_ALL_N = prove
 (`!(h:real) A (f:complex->complex).
        &0 < h /\ A IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\i:int. laurent_coeff complex_ring i A *
                           nome h (Cx(real_of_int i) * z)) family_sums (f z))
                  (:int))
        ==> !n z. z IN upper_halfplane
                  ==> ((\i:int. laurent_coeff complex_ring i
                                  (ring_pow (laurent_field complex_ring) A n) *
                                nome h (Cx(real_of_int i) * z))
                       family_sums (f z pow n)) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ring_pow; complex_pow; HASSUM_QPARAM_CONST_LAURENT] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `A:((1->num)->complex)#((1->num)->complex)->bool`;
                 `ring_pow (laurent_field complex_ring)
                    (A:((1->num)->complex)#((1->num)->complex)->bool) n`;
                 `f:complex->complex`;
                 `\z:complex. (f:complex->complex) z pow n`]
         HASSUM_QPARAM_MUL_LAURENT) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]);;

let HASSUM_QPARAM_RING_SUM_LAURENT = prove
 (`!(h:real) (s:K->bool) A (f:K->complex->complex).
        FINITE s /\
        (!i. i IN s ==> A i IN ring_carrier(laurent_field complex_ring)) /\
        (!i z. i IN s /\ z IN upper_halfplane
               ==> ((\j:int. laurent_coeff complex_ring j (A i) *
                             nome h (Cx(real_of_int j) * z))
                    family_sums (f i z)) (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\j:int. laurent_coeff complex_ring j
                                (ring_sum (laurent_field complex_ring) s A) *
                              nome h (Cx(real_of_int j) * z))
                     family_sums (vsum s (\i. f i z))) (:int)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_VEC_0;
                HASSUM_QPARAM_CONST_LAURENT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN BETA_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `A:K->((1->num)->complex)#((1->num)->complex)->bool` THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
  X_GEN_TAC `f:K->complex->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `A:K->((1->num)->complex)#((1->num)->complex)->bool`) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_THEN(MP_TAC o SPEC `f:K->complex->complex`)] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES] THEN
  MP_TAC(ISPECL [`h:real`;
                 `(A:K->((1->num)->complex)#((1->num)->complex)->bool) x`;
                 `ring_sum (laurent_field complex_ring) s
                    (A:K->((1->num)->complex)#((1->num)->complex)->bool)`;
                 `(f:K->complex->complex) x`;
                 `\z:complex. vsum s (\i. (f:K->complex->complex) i z)`]
         HASSUM_QPARAM_ADD_LAURENT) THEN
  BETA_TAC THEN REWRITE_TAC[RING_SUM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* HASSUM_QPARAM_LAURENT_ZPOLY2: the height-h q-sums of Phi(x,y) =           *)
(* laurent_zpoly2 complex_ring c m x y are Phi at the sums of x and y;       *)
(* HASSUM_JQ_QPARAM_COMPLEX: the complex j series sums to E4^3 / Delta.      *)
(* ------------------------------------------------------------------------- *)

let HASSUM_QPARAM_LAURENT_ZPOLY2 = prove
 (`!(h:real) (c:num->num->int) m x y (f:complex->complex) g.
        &0 < h /\
        x IN ring_carrier(laurent_field complex_ring) /\
        y IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\i:int. laurent_coeff complex_ring i x *
                           nome h (Cx(real_of_int i) * z)) family_sums (f z))
                  (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\i:int. laurent_coeff complex_ring i y *
                           nome h (Cx(real_of_int i) * z)) family_sums (g z))
                  (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\i:int. laurent_coeff complex_ring i
                                (laurent_zpoly2 complex_ring c m x y) *
                              nome h (Cx(real_of_int i) * z))
                     family_sums (vsum (0..m)
                              (\a. vsum (0..m)
                                     (\b. Cx(real_of_int(c a b)) * f z pow b) *
                                   g z pow a))) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LAURENT_ZPOLY2] THEN
  SUBGOAL_THEN
   `!a z. z IN upper_halfplane
          ==> ((\i:int. laurent_coeff complex_ring i
                  (ring_sum (laurent_field complex_ring) (0..m)
                    (\b. ring_mul (laurent_field complex_ring)
                          (laurent_const complex_ring
                            (ring_of_int complex_ring ((c:num->num->int) a b)))
                          (ring_pow (laurent_field complex_ring) x b))) *
                nome h (Cx(real_of_int i) * z))
               family_sums
                   (vsum (0..m) (\b. Cx(real_of_int(c a b)) * f z pow b)))
               (:int)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`h:real`; `0..m`;
      `\b. ring_mul (laurent_field complex_ring)
             (laurent_const complex_ring
               (ring_of_int complex_ring ((c:num->num->int) a b)))
             (ring_pow (laurent_field complex_ring) x b)`;
      `\b z. Cx(real_of_int((c:num->num->int) a b)) *
             (f:complex->complex) z pow b`]
     HASSUM_QPARAM_RING_SUM_LAURENT) THEN
    BETA_TAC THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW; LAURENT_CONST; FIELD_COMPLEX_RING;
                   COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:num`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`h:real`;
      `laurent_const complex_ring
         (ring_of_int complex_ring ((c:num->num->int) a b))`;
      `ring_pow (laurent_field complex_ring)
         (x:((1->num)->complex)#((1->num)->complex)->bool) b`;
      `\z:complex. Cx(real_of_int((c:num->num->int) a b))`;
      `\z:complex. (f:complex->complex) z pow b`]
     HASSUM_QPARAM_MUL_LAURENT) THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[RING_POW; FIELD_COMPLEX_RING;
                 CONJUNCT1(CONJUNCT2(MATCH_MP LAURENT_CONST
                                              FIELD_COMPLEX_RING));
                 COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_OF_INT;
                 HASSUM_QPARAM_LAURENT_CONST;
                 HASSUM_QPARAM_POW_LAURENT_ALL_N] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:real`; `0..m`;
    `\a. ring_mul (laurent_field complex_ring)
           (ring_sum (laurent_field complex_ring) (0..m)
             (\b. ring_mul (laurent_field complex_ring)
                   (laurent_const complex_ring
                     (ring_of_int complex_ring ((c:num->num->int) a b)))
                   (ring_pow (laurent_field complex_ring) x b)))
           (ring_pow (laurent_field complex_ring) y a)`;
    `\a z. vsum (0..m) (\b. Cx(real_of_int((c:num->num->int) a b)) *
                            (f:complex->complex) z pow b) *
           (g:complex->complex) z pow a`]
   HASSUM_QPARAM_RING_SUM_LAURENT) THEN
  BETA_TAC THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`;
    `ring_sum (laurent_field complex_ring) (0..m)
       (\b. ring_mul (laurent_field complex_ring)
             (laurent_const complex_ring
               (ring_of_int complex_ring ((c:num->num->int) a b)))
             (ring_pow (laurent_field complex_ring)
                (x:((1->num)->complex)#((1->num)->complex)->bool) b))`;
    `ring_pow (laurent_field complex_ring)
       (y:((1->num)->complex)#((1->num)->complex)->bool) a`;
    `\z:complex. vsum (0..m) (\b. Cx(real_of_int((c:num->num->int) a b)) *
                                  (f:complex->complex) z pow b)`;
    `\z:complex. (g:complex->complex) z pow a`]
   HASSUM_QPARAM_MUL_LAURENT) THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM; HASSUM_QPARAM_POW_LAURENT_ALL_N] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]);;

let HASSUM_JQ_QPARAM_COMPLEX = prove
 (`!z. z IN upper_halfplane
       ==> ((\i:int. laurent_coeff complex_ring i (modular_jq complex_ring) *
                     nome (&1:real) (Cx(real_of_int i) * z))
            family_sums (eisenstein_e 4 z pow 3 / modular_discriminant z))
                (:int)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`] MODULAR_JQ_COEFFEMB) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
                 `modular_jq rational_field`] LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  SIMP_TAC[FIELD_RATIONAL_FIELD;
           CONJUNCT1(MATCH_MP MODULAR_JQ FIELD_RATIONAL_FIELD)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  ASM_SIMP_TAC[HASSUM_JQ_QPARAM]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_PRIMCOSETREPS_HNF_PRIM: a primitive coset triple (a,b,d) gives    *)
(* the matrix [a b; 0 d] of hnf_prim N.                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_PRIMCOSETREPS_HNF_PRIM = prove
 (`!N a b d.
        ~(N = 0) /\ (a,b,d) IN modular_primcosetreps N
        ==> ring_mat2 (&a:int) (&b:int) (&0:int) (&d:int) IN hnf_prim N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `d:num`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
    UNDISCH_TAC `gcd(a,gcd(b,d)) = 1` THEN
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    REWRITE_TAC[NUM_GCD] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_EVAL_E4_CUBE_DIV_DISCRIMINANT_HNF_EQ_ZERO:        *)
(* the integer polynomial of modular polynomial data (c,m) vanishes at       *)
(* (j(s), j(M s)) for every M in hnf_prim N (the diagonal case is            *)
(* MODULAR_POLYNOMIAL_DATA_EVAL_E4_CUBE_DIV_DISCRIMINANT_SMUL_EQ_ZERO).      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_EVAL_E4_CUBE_DIV_DISCRIMINANT_HNF_EQ_ZERO =
  prove
 (`!N (c:num->num->int) m A s.
     ~(N = 0) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field N (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field) /\
     A IN hnf_prim N /\ s IN upper_halfplane
     ==> vsum (0..m)
          (\a. vsum (0..m)
                (\b. Cx(real_of_int(c a b)) *
                     (eisenstein_e 4 s pow 3 / modular_discriminant s) pow b) *
               (eisenstein_e 4 (fractional_linear A s) pow 3 /
                modular_discriminant (fractional_linear A s)) pow
               a) =
         Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM klein_j] THEN
  MP_TAC(SPECL [`N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_CX_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
  MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = CARD(hnf_prim N)` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`klein_j(fractional_linear A s)`; `s:complex`])
  THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cproduct (hnf_prim N)
       (\M. klein_j(fractional_linear A s) - klein_j(fractional_linear M s)) =
    Cx(&0)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_HNF_PRIM] THEN
    EXISTS_TAC `A:mat2` THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!a:num b:num. (m:num) < a \/ m < b \/ (P:num) < a \/ (N:num) * P < b
          ==> modular_polynomial N a b = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[int_of_num_th];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (0..m) (\k. vsum (0..N * P)
       (\i. modular_polynomial N k i * klein_j s pow i) *
       klein_j(fractional_linear A s) pow k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_NUMSEG_EQ_OF_SUPPORT THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    MATCH_MP_TAC VSUM_NUMSEG_EQ_OF_SUPPORT THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX:        *)
(* zc = exp(2 pi i / N) has order N, and laurent_zpoly2                      *)
(* complex_ring c m (j(q^N)) (laurent_cosetconj complex_ring zc j t) = 0     *)
(* for every t in modular_primcosetreps N.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX =
  prove
 (`!N (c:num->num->int) m.
     ~(N = 0) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field N (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> ?zc. zc IN ring_carrier complex_ring /\
              ring_order complex_ring zc = N /\
              !t. t IN modular_primcosetreps N
                  ==> laurent_zpoly2 complex_ring c m
                        (laurent_qexpand complex_ring N
                           (modular_jq complex_ring))
                        (laurent_cosetconj complex_ring zc
                           (modular_jq complex_ring) t) =
                      ring_0 (laurent_field complex_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `cexp(Cx(&2) * Cx pi * ii / Cx(&N))` THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; G0R_ZETA_ORDER] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_PRIMCOSETREPS_HNF_PRIM o
    CONJ (ASSUME `~(N = 0)`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl) o
    GEN_REWRITE_RULE I [MATCH_MP IN_MODULAR_PRIMCOSETREPS
      (ASSUME `~(N = 0)`)]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE] THEN
  ABBREV_TAC `J = modular_jq complex_ring` THEN
  SUBGOAL_THEN `J IN ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> (Cx(&a) * z + Cx(&b)) / Cx(&d) IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
                REAL_ADD_RID] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_QPARAM_COEFF_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`&N:real`; `\z:complex. Cx(&0)`] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; RING_0; HASSUM_QPARAM_CONST_LAURENT] THEN
  CONJ_TAC THENL [REWRITE_TAC[LAURENT_ZPOLY2; RING_SUM]; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&N:real`; `c:num->num->int`; `m:num`;
    `laurent_qexpand complex_ring N J`;
    `laurent_cosetsubst complex_ring (cexp(Cx(&2) * Cx pi * ii / Cx(&N)))
       a b J`;
    `\z:complex. eisenstein_e 4 z pow 3 / modular_discriminant z`;
    `\z:complex. eisenstein_e 4 ((Cx(&a) * z + Cx(&b)) / Cx(&d)) pow 3 /
                 modular_discriminant ((Cx(&a) * z + Cx(&b)) / Cx(&d))`]
   HASSUM_QPARAM_LAURENT_ZPOLY2) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_COMPLEX_RING];
      ASM_SIMP_TAC[LAURENT_COEFF_COSETSUBST; FIELD_COMPLEX_RING; CEXP_NZ;
                   COMPLEX_RING_CLAUSES; IN_UNIV];
      MATCH_MP_TAC HASSUM_QPARAM_QEXPAND_CONVERSE THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN
      REWRITE_TAC[HASSUM_JQ_QPARAM_COMPLEX];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HASSUM_COSETSUBST_COEFF_MUL_QPARAM_POW THEN
      EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "J" THEN ASM_SIMP_TAC[HASSUM_JQ_QPARAM_COMPLEX]];
    DISCH_THEN(MP_TAC o SPEC `z:complex`)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `c:num->num->int`; `m:num`;
                 `(ring_mat2 (&a:int) (&b:int) (&0:int) (&d:int):mat2)`;
                 `z:complex`]
    MODULAR_POLYNOMIAL_DATA_EVAL_E4_CUBE_DIV_DISCRIMINANT_HNF_EQ_ZERO) THEN
  ASM_REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_LID] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

prioritize_real();;

the_interface := modcurve_cosetconjc_saved_interface;;
