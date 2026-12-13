(* ========================================================================= *)
(* The minimal polynomial of j over the function field of X_0(n) along       *)
(* the Hecke degeneracy map f(q) -> f(q^p) is the modular polynomial         *)
(* Phi_p(j(q^p), Y) with its coefficients read in F n, for p prime not       *)
(* dividing n. Write F n for modular_function_field_bar l h n.               *)
(*                                                                           *)
(* MINIMAL_POLYNOMIAL_DEG_GE_CARD_CONJUGATES (general): if ring              *)
(* homomorphisms g i (i in a finite set s) from l to an integral domain      *)
(* agree on the image of k and separate x, then CARD s is at most the        *)
(* degree of the minimal polynomial of x over k.                             *)
(*                                                                           *)
(* MINPOLY_HECKE_ALPHA_BAR_ALONG_HECKE_BETA_BAR: the main statement. Proof:  *)
(* the p q-twists of j by the p-th roots of unity are distinct conjugates    *)
(* over F n (degree at least p); the degree divides the extension degree p   *)
(* + 1 (FINRANK_ALONG_HECKE_BETA_BAR); the monic slice polynomial has j as   *)
(* a root and degree dedekind_psi p = p + 1                                  *)
(* (MODULAR_JQN_SLICE_QTWIST_ROOT).                                          *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num,            *)
(* pinned after the needs; prioritize_real at the end and the                *)
(* interface is restored as the last line.                                   *)
(* ========================================================================= *)

let heckealphaminpoly_saved_interface = !the_interface;;

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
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
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/modcurve_bcconstants.ml";;
prioritize_num();;

let MINIMAL_POLYNOMIAL_DEG_GE_CARD_CONJUGATES = prove
 (`!(f:A->B) (g:K->B->C) k l m x s.
        field_extension(k,l) f /\ algebraic_over(k,l) f x /\
        integral_domain m /\ FINITE s /\
        (!i. i IN s ==> ring_homomorphism(l,m) (g i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN ring_carrier k
                 ==> g i (f y) = g j (f y)) /\
        (!i j. i IN s /\ j IN s /\ g i x = g j x ==> i = j)
        ==> CARD s <= poly_deg k (minimal_polynomial (k,l) f x)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `s:K->bool = {}` THEN
  ASM_REWRITE_TAC[CARD_CLAUSES; LE_0] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `i0:K`) THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,l:B ring) f` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL_IN_CARRIER) THEN
  MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL_MONIC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = minimal_polynomial (k,l) (f:A->B) x` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!v. (q:(1->num)->A) v IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `q IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
    SIMP_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  ABBREV_TAC `e = (g:K->B->C) i0 o (f:A->B)` THEN
  SUBGOAL_THEN `ring_homomorphism(k,m) (e:A->C)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> poly_eval m ((e:A->C) o (q:(1->num)->A)) ((g:K->B->C) i x) =
            ring_0 m`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(e:A->C) o (q:(1->num)->A) = ((g:K->B->C) i o (f:A->B)) o q`
    SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      ASM_MESON_TAC[];
      EXPAND_TAC "q" THEN
      MATCH_MP_TAC MINIMAL_POLYNOMIAL_VANISHES_HOMOMORPHIC_IMAGE THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->C) o (q:(1->num)->A) IN ring_carrier(poly_ring m (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((e:A->C) o (q:(1->num)->A) = ring_0(poly_ring m (:1)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `coeff (poly_deg k (q:(1->num)->A)):((1->num)->C)->C`) THEN
    REWRITE_TAC[COEFF_POLY_0] THEN REWRITE_TAC[COEFF; o_THM] THEN
    UNDISCH_TAC `monic k (q:(1->num)->A)` THEN REWRITE_TAC[monic; COEFF] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; INTEGRAL_DOMAIN_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:C ring`; `(e:A->C) o (q:(1->num)->A)`]
    POLY_ROOT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS `poly_deg m ((e:A->C) o (q:(1->num)->A))` THEN
  CONJ_TAC THENL
   [TRANS_TAC LE_TRANS
     `CARD {y | y IN ring_carrier m /\
                poly_eval m ((e:A->C) o (q:(1->num)->A)) y = ring_0 m}` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `CARD (IMAGE (\i. (g:K->B->C) i x) s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN BETA_TAC THEN ASM_SMT_TAC[];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[ALGEBRAIC_OVER_IN_CARRIER]];
    MATCH_MP_TAC POLY_DEG_HOMOMORPHIC_IMAGE THEN
    ASM_SMT_TAC[IN_POLY_RING_CARRIER]]);;

(* ========================================================================= *)
(* For p prime not dividing n and modular polynomial data c, m of level      *)
(* p, the minimal polynomial of j = hecke_alpha_bar l n p j over F n         *)
(* along hecke_beta_bar l n p is the slice polynomial whose coefficient      *)
(* at Y^a is sum_b c a b j^b.                                                *)
(* Here l is any field with a homomorphism from Q and an element z of order  *)
(* p (a primitive p-th root of unity).                                       *)
(* ========================================================================= *)

let MINPOLY_HECKE_ALPHA_BAR_ALONG_HECKE_BETA_BAR = prove
 (`!(l:B ring) (h:real->B) n p (c:num->num->int) m.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     prime p /\ ~(p divides n) /\
     (?z. z IN ring_carrier l /\ ring_order l z = p) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi p < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field p (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> minimal_polynomial
          (modular_function_field_bar l h n,
           modular_function_field_bar l h (n * p))
          (hecke_beta_bar l n p) (hecke_alpha_bar l n p (modular_jq l)) =
         (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq l) b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[hecke_alpha_bar] THEN
  SUBGOAL_THEN `!d:num. d divides p + 1 /\ p <= d ==> d = p + 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`d:num`; `(p:num) + 1`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN DISCH_TAC THEN
    ASM_CASES_TAC `d:num = p` THENL
     [UNDISCH_TAC `(d:num) divides p + 1` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[NUMBER_RULE `(p:num) divides p + 1 <=> p divides 1`;
                  DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. modular_function_field_bar (l:B ring) h d =
                    x0_function_field_full l d`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_BASE_CHANGE THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `finite_extension (x0_function_field_full (l:B ring) n,
                      x0_function_field_full l (n * p))
                     (hecke_beta_bar l n p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `p:num`; `n:num`]
      FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (x0_function_field_full (l:B ring) n,
                      x0_function_field_full l (n * p))
                     (hecke_beta_bar l n p) = p + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `p:num`]
      FINRANK_ALONG_HECKE_BETA_BAR) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (x0_function_field_full (l:B ring) n,
                     x0_function_field_full l (n * p))
                    (hecke_beta_bar l n p) /\
    ring_homomorphism (x0_function_field_full (l:B ring) n,
                       x0_function_field_full l (n * p))
                      (hecke_beta_bar l n p)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (l:B ring) IN ring_carrier(x0_function_field_full l n) /\
    modular_jq (l:B ring) IN ring_carrier(x0_function_field_full l (n * p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (x0_function_field_full (l:B ring) n,
                    x0_function_field_full l (n * p))
                   (hecke_beta_bar l n p) (modular_jq l)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d x. x IN ring_carrier(x0_function_field_full (l:B ring) d)
          ==> x IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (l:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (l:B ring) IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:B = ring_0 l) /\ ring_pow l z p = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `z:B`; `p:num`] RING_ORDER_DIVIDES) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow l (ring_0 l) p = ring_1 (l:B ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p <= poly_deg (x0_function_field_full (l:B ring) n)
          (minimal_polynomial (x0_function_field_full l n,
                               x0_function_field_full l (n * p))
             (hecke_beta_bar l n p) (modular_jq l))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`hecke_beta_bar (l:B ring) n p`;
      `\i. laurent_qtwist (l:B ring) (ring_pow l z (i - 1))`;
      `x0_function_field_full (l:B ring) n`;
      `x0_function_field_full (l:B ring) (n * p)`;
      `laurent_field (l:B ring)`; `modular_jq (l:B ring)`; `1..p`]
     MINIMAL_POLYNOMIAL_DEG_GE_CARD_CONJUGATES) THEN
    REWRITE_TAC[CARD_NUMSEG_1; FINITE_NUMSEG; IN_NUMSEG] THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i. ring_pow l z (i - 1) IN ring_carrier l /\
          ~(ring_pow (l:B ring) z (i - 1) = ring_0 l) /\
          ring_pow l (ring_pow l z (i - 1)) p = ring_1 l`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QTWIST THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`i:num`; `j:num`; `y:((1->num)->B)#((1->num)->B)->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `y IN ring_carrier(laurent_field (l:B ring))`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QTWIST_QEXPAND; PRIME_IMP_NZ] THEN
      ASM_SIMP_TAC[LAURENT_QTWIST_1];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `z:B`; `p:num`; `i:num`; `j:num`]
        MODULAR_JQN_SLICE_ROOTS_INJ) THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= i ==> ~(i:num = 0)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg (x0_function_field_full (l:B ring) n)
      (minimal_polynomial (x0_function_field_full l n,
                           x0_function_field_full l (n * p))
         (hecke_beta_bar l n p) (modular_jq l)) = p + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`hecke_beta_bar (l:B ring) n p`;
      `x0_function_field_full (l:B ring) n`;
      `x0_function_field_full (l:B ring) (n * p)`; `modular_jq (l:B ring)`]
     MINIMAL_POLYNOMIAL_DEG_DIVIDES_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b)))
    IN ring_carrier(poly_ring (x0_function_field_full l n) (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `modular_jq (l:B ring) IN
                   ring_carrier(x0_function_field_full l n)`) THEN
    REWRITE_TAC[x0_function_field_full] THEN DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_IN_CARRIER];
        REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `monic (x0_function_field_full (l:B ring) n)
          (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b))) /\
    poly_deg (x0_function_field_full (l:B ring) n)
          (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b))) = p + 1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `dedekind_psi p <= m` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`dedekind_psi p`; `0:num`] (ASSUME
       `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0`)) THEN
      REWRITE_TAC[ASSUME `m < dedekind_psi p`; ASSUME
       `!b. (c:num->num->int) (dedekind_psi p) b =
            if b = 0 then &1 else &0`] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `c:num->num->int`; `m:num`; `dedekind_psi p`;
                   `modular_jq (l:B ring)`] LAURENT_ZPOLY2_SLICE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `c:num->num->int`; `m:num`; `dedekind_psi p`;
                   `modular_jq (l:B ring)`]
      LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!q. poly_deg (x0_function_field_full (l:B ring) n) q =
          poly_deg (laurent_field l) q /\
          (monic (x0_function_field_full (l:B ring) n) q <=>
           monic (laurent_field l) q)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[monic; poly_deg; x0_function_field_full;
                  SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg (laurent_field (l:B ring))
      (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b))) =
      dedekind_psi p`
    ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_DEG_EQ_FROM_LE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[IN_POLY_RING_CARRIER];
        ASM_SMT_TAC[FIELD_NONTRIVIAL]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[monic] THEN ASM_SIMP_TAC[DEDEKIND_PSI_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (x0_function_field_full (l:B ring) n,
                 x0_function_field_full l (n * p))
                (hecke_beta_bar l n p) (\v:1. modular_jq l)
                (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b))) =
    ring_0 (x0_function_field_full l (n * p))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN
    SUBGOAL_THEN
     `hecke_beta_bar (l:B ring) n p o
      (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b))) IN
      ring_carrier(poly_ring (x0_function_field_full l (n * p)) (:1))`
    MP_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `x0_function_field_full (l:B ring) n` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_beta_bar (l:B ring) n p o
      (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b))) =
      (\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (laurent_qexpand l p (modular_jq (l:B ring))) b)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `hecke_beta_bar (l:B ring) n p = laurent_qexpand l p`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; hecke_beta_bar]; ALL_TAC] THEN
      MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; PRIME_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ASSUME `modular_jq (l:B ring) IN
                   ring_carrier(x0_function_field_full l (n * p))`) THEN
    REWRITE_TAC[x0_function_field_full] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    SUBGOAL_THEN
     `laurent_qexpand l p (modular_jq (l:B ring)) IN
      ring_carrier(laurent_field l)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; PRIME_IMP_NZ;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `c:num->num->int`; `m:num`; `m:num`;
                   `laurent_qexpand l p (modular_jq (l:B ring))`]
      LAURENT_ZPOLY2_SLICE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_1 l:B`; `p:num`; `c:num->num->int`;
                   `m:num`] MODULAR_JQN_SLICE_QTWIST_ROOT) THEN
    ASM_SIMP_TAC[RING_1; RING_POW_ONE; FIELD_NONTRIVIAL; LAURENT_QTWIST_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x0_function_field_full (l:B ring) n`;
    `minimal_polynomial (x0_function_field_full l n,
                         x0_function_field_full l (n * p))
       (hecke_beta_bar l n p) (modular_jq (l:B ring))`;
    `(\v:1->num. ring_sum (laurent_field l) (0..m)
       (\b. ring_mul (laurent_field l)
             (laurent_const l (ring_of_int l ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field l)
               (modular_jq (l:B ring)) b)))`]
    MONIC_DIVIDES_EQ) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LE_REFL; MINIMAL_POLYNOMIAL_MONIC; MINIMAL_POLYNOMIAL_DIVIDES]);;

prioritize_real();;

the_interface := heckealphaminpoly_saved_interface;;
