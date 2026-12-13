(* ========================================================================= *)
(* A monic relation of the modular unit Delta(q) / Delta(q^p) over Q[j]      *)
(* with integer coefficients.                                                *)
(*                                                                           *)
(* For p prime, the conjugates of the modular unit series u (its q-expansion *)
(* by p and the q-twists by the powers of zeta_p of p^12 / u, over the       *)
(* cyclotomic field Q(zeta_p) inside the complex numbers) are the roots of   *)
(* the product polynomial; its coefficients descend to rational Laurent      *)
(* series (LAURENT_QSLOTS_PHIPROD_DESCENDS with                              *)
(* CYCLOTOMIC_SUBFIELD_FIXED_RATIONAL), lie in Q[jq]                         *)
(* (MODULAR_PHIGEN_MEM_ADJOIN_JQ_OF_QEXPAND_DESCENT_PHIPROD_UNIT) and have   *)
(* integer coefficients (MODULAR_UNIT_PHIPROD_INTCOEFFS), and u is a root    *)
(* of the descended monic polynomial of degree p + 1                         *)
(* (LAURENT_PHIPROD_ROOT_RELATION).                                          *)
(*                                                                           *)
(* The main statement: EXISTS_MONIC_RAT_RELATION_INT_COEFF_MODULAR_UNIT (the *)
(* polynomials S i over Q evaluated at jq are given by poly_extend at        *)
(* modular_jq rational_field; integer coefficients by laurent_intcoeffs).    *)
(*                                                                           *)
(* General lemmas: MODULAR_UNIT_SERIES_INTCOEFFS (u and its inverse are in   *)
(* the rational Laurent field with integer coefficients) and                 *)
(* LAURENT_PHIPROD_ROOT_RELATION (the slot-0 series is a root of the         *)
(* product polynomial, which is monic of degree l + 1). The helper           *)
(* MODULAR_UNIT_PHIPROD_INTCOEFFS is as MODULAR_PHIGEN_DESCENDS_INTCOEFFS    *)
(* for the unit conjugates; its local lemma (a root of unity is integral     *)
(* over Z) is the local lemma of that theorem.                               *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: real, pinned    *)
(* after the needs; the interface is restored at the end.                    *)
(* ========================================================================= *)

let modcurve_unitrelation_saved_interface = !the_interface;;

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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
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
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
needs "FLT/modcurve_unitseriesint.ml";;
needs "FLT/modcurve_thetaj.ml";;
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/modcurve_jqintegral.ml";;
needs "FLT/modcurve_phigenunit.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The modular unit series and its inverse have integer coefficients.        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_UNIT_SERIES_INTCOEFFS = prove
 (`!p. ~(p = 0)
       ==> modular_unit_series p IN ring_carrier(laurent_field rational_field)
         /\
           laurent_intcoeffs (modular_unit_series p) /\
           laurent_intcoeffs
            (ring_inv (laurent_field rational_field) (modular_unit_series p))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `rational_field`] MODULAR_DELTA_QEXPAND_QUOTIENT) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; GSYM DELTA_SERIES_OFINT] THEN
  REWRITE_TAC[GSYM delta_series_n; GSYM modular_unit_series] THEN
  MP_TAC(SPEC `p:num` MODULAR_ETAUNIT_QEXPAND_UNIT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`\m:num->num. if (!i. ~(i = 0) ==> m i = 0) /\ p divides m 0
                         then modular_etaunit (\i. if i = 0 then m 0 DIV p
                                                  else 0)
                         else &0`, `E:(num->num)->int`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (powser_ring integer_ring {0:num}) modular_etaunit`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_UNIT_POWSER_RING; TATEJ_ETAUNIT_CARRIER;
                MODULAR_ETAUNIT_MONOMIAL_1] THEN
    SUBGOAL_THEN `(&1:int) = ring_1 integer_ring` SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_RING]; REWRITE_TAC[RING_UNIT_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (powser_ring integer_ring {0:num})
     (ring_mul (powser_ring integer_ring {0:num}) modular_etaunit
       (ring_inv (powser_ring integer_ring {0}) E))`
  MP_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_mul (powser_ring integer_ring {0:num}) modular_etaunit
             (ring_inv (powser_ring integer_ring {0}) E)`,
           `G:(num->num)->int`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field rational_field) /\
    ring_pow (laurent_field rational_field) (laurent_t rational_field) (p - 1)
    IN ring_carrier(laurent_field rational_field) /\
    ring_unit (laurent_field rational_field)
     (ring_pow (laurent_field rational_field) (laurent_t rational_field) (p -
       1))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD] THEN
    SIMP_TAC[FIELD_UNIT; LAURENT_FIELD; FIELD_RATIONAL_FIELD] THEN
    SIMP_TAC[RING_POW; LRE_ORD_T; FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff rational_field (&(p - 1):int)`)
      THEN
    SIMP_TAC[LAURENT_COEFF_T_POW; FIELD_RATIONAL_FIELD; LRF_COEFF_0] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; LAURENT_OFINT_COEFF; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_INTCOEFFS] THEN CONJ_TAC THEN X_GEN_TAC `i:int` THENL
   [ASM_SIMP_TAC[LAURENT_COEFF_MUL_T_POW; LAURENT_OFINT_COEFF;
                 FIELD_RATIONAL_FIELD] THEN
    COND_CASES_TAC THEN MESON_TAC[RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (laurent_field rational_field)
      (ring_div (laurent_field rational_field)
        (laurent_ofint rational_field G)
        (ring_pow (laurent_field rational_field) (laurent_t rational_field)
          (p - 1))) =
    ring_mul (laurent_field rational_field)
     (ring_pow (laurent_field rational_field) (laurent_t rational_field) (p -
       1))
     (laurent_ofint rational_field (ring_inv (powser_ring integer_ring {0}) G))`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `rational_field` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
    ASM_SIMP_TAC[ring_div; RING_INV_MUL; RING_INV; RING_INV_INV;
                 LAURENT_OFINT_COEFF; FIELD_RATIONAL_FIELD] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_INV; LAURENT_OFINT_COEFF; FIELD_RATIONAL_FIELD];
    ASM_SIMP_TAC[LAURENT_COEFF_MUL_T_POW; LAURENT_OFINT_COEFF;
                 FIELD_RATIONAL_FIELD] THEN
    COND_CASES_TAC THEN MESON_TAC[RING_OF_INT_0]]);;

(* ------------------------------------------------------------------------- *)
(* The slot-0 series is a root of the product polynomial, which is monic     *)
(* of degree l + 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_PHIPROD_ROOT_RELATION = prove
 (`!(k:A ring) l f.
        field k /\ (!i. i <= l ==> f i IN ring_carrier(laurent_field k))
        ==> ring_sum (laurent_field k) (0..l + 1)
              (\n. ring_mul (laurent_field k) (coeff n (laurent_phiprod k l f))
                     (ring_pow (laurent_field k) (f 0) n)) =
            ring_0 (laurent_field k) /\
            coeff (l + 1) (laurent_phiprod k l f) = ring_1 (laurent_field k) /\
            (!n. l + 1 < n
                 ==> coeff n (laurent_phiprod k l f) = ring_0 (laurent_field
                   k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_polynomial (laurent_field k) (laurent_phiprod k l
     (f:num->((1->num)->A)#((1->num)->A)->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_POLYNOMIAL; LAURENT_PHIPROD; RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`;
    `f:num->((1->num)->A)#((1->num)->A)->bool`]
    POLY_DEG_LAURENT_PHIPROD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`;
    `f:num->((1->num)->A)#((1->num)->A)->bool`]
    MONIC_LAURENT_PHIPROD) THEN
  ASM_REWRITE_TAC[monic] THEN DISCH_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:num`;
     `f:num->((1->num)->A)#((1->num)->A)->bool`;
                   `0`] POLY_EVAL_LAURENT_PHIPROD_CONJ) THEN
    ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EVAL_COEFF THEN
    ASM_SIMP_TAC[LE_0; LE_REFL];
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COEFF_ABOVE_DEG THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The descended coefficients of the product polynomial of the unit          *)
(* conjugates (c^p = 1, p prime) have integer coefficients.                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_UNIT_PHIPROD_INTCOEFFS =
  let rootint = prove
   (`!(k:A ring) n x.
          ~(n = 0) /\ x IN ring_carrier k /\ ring_pow k x n = ring_1 k
          ==> integral_element (integer_ring,k) (ring_of_int k) x`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[integral_element] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `poly_sub integer_ring
      (poly_pow integer_ring (poly_var integer_ring one) n)
      (poly_1 integer_ring)` THEN
    ASM_SIMP_TAC[MONIC_POLY_VAR_POW_SUB_1;
                 POLY_EXTEND_INTEGER_RING_VAR_POW_SUB_1;
                 RING_SUB_REFL; RING_1] THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
             RING_POLYNOMIAL_1]) in
  prove
 (`!(k:A ring) (h:real->A) p c cf n.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime p /\
        c IN ring_carrier k /\ ring_pow k c p = ring_1 k /\
        (!n. cf n IN ring_carrier(laurent_field rational_field)) /\
        (!n. coeff n (laurent_phiprod k p
               (\i. if i = 0
                    then laurent_qexpand k p
                          (laurent_coeffmap (rational_field,k) h
                            (modular_unit_series p))
                    else laurent_qtwist k (ring_pow k c (i - 1))
                          (laurent_coeffmap (rational_field,k) h
                            (ring_mul (laurent_field rational_field)
                              (laurent_const rational_field ((&p:real) pow 12))
                              (ring_inv (laurent_field rational_field)
                                (modular_unit_series p)))))) =
             laurent_coeffmap (rational_field,k) h
              (laurent_qexpand rational_field p (cf n)))
        ==> laurent_intcoeffs (cf n)`,
  REPEAT GEN_TAC THEN INTRO_TAC "kf hom pr cin cp cfin desc" THEN
  SUBGOAL_THEN `~((p:num) = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC
   `IZ = {x:A | integral_element (integer_ring,k) (ring_of_int k) x}` THEN
  SUBGOAL_THEN `(IZ:A->bool) subring_of k` ASSUME_TAC THENL
  [EXPAND_TAC "IZ" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
   REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k /\ ring_pow k x p = ring_1 k ==> x IN IZ`
  ASSUME_TAC THENL
  [EXPAND_TAC "IZ" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
   MATCH_MP_TAC rootint THEN EXISTS_TAC `p:num` THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:int. ring_of_int k z IN (IZ:A->bool)` ASSUME_TAC THENL
  [GEN_TAC THEN EXPAND_TAC "IZ" THEN REWRITE_TAC[IN_ELIM_THM] THEN
   MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
   REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV];
   ALL_TAC] THEN
  ABBREV_TAC `LS = {z | z IN ring_carrier(laurent_field k) /\
                        !i. laurent_coeff k i z IN (IZ:A->bool)}` THEN
  SUBGOAL_THEN `LS subring_of laurent_field (k:A ring)` ASSUME_TAC THENL
  [EXPAND_TAC "LS" THEN MATCH_MP_TAC LAURENT_COEFFS_SUBRING THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field rational_field) /\
        laurent_intcoeffs z
        ==> laurent_coeffmap (rational_field,k) (h:real->A) z IN LS`
  ASSUME_TAC THENL
  [REWRITE_TAC[LAURENT_INTCOEFFS] THEN REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
     `z:((1->num)->real)#((1->num)->real)->bool`] LAURENT_COEFFMAP) THEN
   ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
   EXPAND_TAC "LS" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `i:int` THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` SUBST1_TAC o SPEC `i:int`) THEN
   MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(rational_field,k) (h:real->A)`)) THEN
   SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_unit_series p IN ring_carrier(laurent_field rational_field) /\
    laurent_intcoeffs (modular_unit_series p) /\
    laurent_intcoeffs
     (ring_inv (laurent_field rational_field) (modular_unit_series p))`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[MODULAR_UNIT_SERIES_INTCOEFFS];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `(&p:real) pow 12 IN ring_carrier rational_field /\
    laurent_intcoeffs (laurent_const rational_field ((&p:real) pow 12))`
  STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_POW;
               RATIONAL_NUM] THEN
   REWRITE_TAC[LAURENT_INTCOEFFS] THEN
   SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
            IN_ELIM_THM; RATIONAL_POW; RATIONAL_NUM] THEN
   X_GEN_TAC `i:int` THEN COND_CASES_TAC THENL
   [EXISTS_TAC `(&p:int) pow 12`; EXISTS_TAC `&0:int`] THEN
   REWRITE_TAC[RATIONAL_FIELD_OF_INT; INT_OF_NUM_CLAUSES] THEN
   REWRITE_TAC[REAL_OF_INT_CLAUSES; REAL_OF_NUM_POW];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->A)
      (ring_mul (laurent_field rational_field)
        (laurent_const rational_field ((&p:real) pow 12))
        (ring_inv (laurent_field rational_field) (modular_unit_series p)))
    IN LS`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
     RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
   ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
   FIRST_ASSUM(fun th ->
     W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
       lhand o snd)) THEN
   ASM_SIMP_TAC[RING_INV; LAURENT_CONST; FIELD_RATIONAL_FIELD] THEN
   DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
   ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
   ASM_SIMP_TAC[RING_INV; LAURENT_CONST; FIELD_RATIONAL_FIELD];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->A) (modular_unit_series p)
    IN LS`
  ASSUME_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `CJ = (\i. if i = 0
              then laurent_qexpand (k:A ring) p
                    (laurent_coeffmap (rational_field,k) (h:real->A)
                      (modular_unit_series p))
              else laurent_qtwist k (ring_pow k (c:A) (i - 1))
                    (laurent_coeffmap (rational_field,k) h
                      (ring_mul (laurent_field rational_field)
                        (laurent_const rational_field ((&p:real) pow 12))
                        (ring_inv (laurent_field rational_field)
                          (modular_unit_series p)))))` THEN
  SUBGOAL_THEN `!i. (CJ:num->((1->num)->A)#((1->num)->A)->bool) i IN LS`
    ASSUME_TAC THENL
  [X_GEN_TAC `i:num` THEN EXPAND_TAC "CJ" THEN BETA_TAC THEN
   COND_CASES_TAC THENL
   [UNDISCH_TAC
     `laurent_coeffmap (rational_field,k) (h:real->A) (modular_unit_series p)
      IN LS` THEN
    EXPAND_TAC "LS" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
    [ASM_SIMP_TAC[LAURENT_QEXPAND];
     MATCH_MP_TAC LAURENT_QEXPAND_COEFFS_IN_SUBRING THEN
     ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
   ABBREV_TAC `u = ring_pow k (c:A) (i - 1)` THEN
   SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ring_pow k u p = ring_1 k`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]; ALL_TAC] THEN
   SUBGOAL_THEN `~((u:A) = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow k (u:A) p = ring_1 k` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
   UNDISCH_TAC
    `laurent_coeffmap (rational_field,k) (h:real->A)
      (ring_mul (laurent_field rational_field)
        (laurent_const rational_field ((&p:real) pow 12))
        (ring_inv (laurent_field rational_field) (modular_unit_series p)))
     IN LS` THEN
   EXPAND_TAC "LS" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
   CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_COEFF_QTWIST];
    MATCH_MP_TAC LAURENT_QTWIST_COEFFS_IN_SUBRING THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_POW_INV; RING_INV_1]];
   ALL_TAC] THEN
  ABBREV_TAC
   `PS = {p | p IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1)) /\
              !m. p m IN LS}` THEN
  SUBGOAL_THEN `PS subring_of poly_ring (laurent_field (k:A ring)) (:1)`
  ASSUME_TAC THENL
  [EXPAND_TAC "PS" THEN MATCH_MP_TAC POLY_SUBRING_COEFFS THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_phiprod k p (CJ:num->((1->num)->A)#((1->num)->A)->bool)
    IN PS`
  ASSUME_TAC THENL
  [REWRITE_TAC[LAURENT_PHIPROD] THEN MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
   ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `(CJ:num->((1->num)->A)#((1->num)->A)->bool) i IN ring_carrier(laurent_field
      k)`
   ASSUME_TAC THENL
   [UNDISCH_TAC `LS subring_of laurent_field (k:A ring)` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   EXPAND_TAC "PS" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST];
    REWRITE_TAC[poly_sub; poly_var; poly_const] THEN GEN_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. laurent_coeff k j
          (coeff n (laurent_phiprod k p
            (CJ:num->((1->num)->A)#((1->num)->A)->bool))) IN IZ`
  MP_TAC THENL
  [UNDISCH_TAC `laurent_phiprod k p (CJ:num->((1->num)->A)#((1->num)->A)->bool)
    IN PS` THEN
   EXPAND_TAC "PS" THEN EXPAND_TAC "LS" THEN
   REWRITE_TAC[IN_ELIM_THM; coeff] THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "desc" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
    `laurent_qexpand rational_field p (cf (n:num))`] LAURENT_COEFFMAP) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; LAURENT_QEXPAND]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  MP_TAC(ISPECL [`rational_field`; `p:num`;
    `cf (n:num):((1->num)->real)#((1->num)->real)->bool`] LAURENT_QEXPAND) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  DISCH_TAC THEN REWRITE_TAC[LAURENT_INTCOEFFS] THEN X_GEN_TAC `m:int` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&p * m:int`) THEN
  REWRITE_TAC[INTEGER_RULE `!d m:int. d divides d * m`] THEN
  SUBGOAL_THEN `(&p * (m:int)) div &p = m` SUBST1_TAC THENL
  [ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]; ALL_TAC] THEN
  ABBREV_TAC `x = laurent_coeff rational_field m (cf (n:num))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier rational_field` ASSUME_TAC THENL
  [EXPAND_TAC "x" THEN
   ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `integer x` MP_TAC THENL
  [REWRITE_TAC[GSYM INTEGRAL_ELEMENT_RATIONAL_FIELD] THEN
   MATCH_MP_TAC(ISPECL [`integer_ring`; `rational_field`; `k:A ring`;
     `ring_of_int rational_field`; `h:real->A`; `x:real`]
     INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
   ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 rational_field`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    SUBGOAL_THEN `(h:real->A) o ring_of_int rational_field = ring_of_int k`
    SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
     MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
      `ring_homomorphism(rational_field,k) (h:real->A)`)) THEN SIMP_TAC[];
     ALL_TAC] THEN
    UNDISCH_TAC `(h:real->A) x IN IZ` THEN EXPAND_TAC "IZ" THEN
    REWRITE_TAC[IN_ELIM_THM]];
   ALL_TAC] THEN
  DISCH_TAC THEN EXISTS_TAC `int_of_real x` THEN
  REWRITE_TAC[RATIONAL_FIELD_OF_INT] THEN ASM_SMT_TAC[int_tybij]);;

let EXISTS_MONIC_RAT_RELATION_INT_COEFF_MODULAR_UNIT = prove
 (`!p. prime p
       ==> ?(n:num) S.
             (!i. i < n ==> S i IN ring_carrier(poly_ring rational_field (:1)))
               /\
             ring_add (laurent_field rational_field)
              (ring_pow (laurent_field rational_field) (modular_unit_series p)
                n)
              (ring_sum (laurent_field rational_field) {i | i < n}
                (\i. ring_mul (laurent_field rational_field)
                      (poly_extend (rational_field,laurent_field rational_field)
                        (laurent_const rational_field)
                        (\v:1. modular_jq rational_field) (S i))
                      (ring_pow (laurent_field rational_field)
                        (modular_unit_series p) i))) =
             ring_0 (laurent_field rational_field) /\
             (!i. i < n
                  ==> laurent_intcoeffs
                       (poly_extend (rational_field,laurent_field
                         rational_field)
                         (laurent_const rational_field)
                         (\v:1. modular_jq rational_field) (S i)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` G0R_CYCLO_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii / Cx(&p))` THEN
  ABBREV_TAC `K = subfield_generated complex_ring {z:complex}` THEN
  SUBGOAL_THEN
   `field K /\ ring_homomorphism(rational_field,K) Cx /\
    ring_homomorphism(K,complex_ring) I /\
    z IN ring_carrier K /\ ring_order K z = p /\ ring_pow K z p = ring_1 K /\
    (!x. x IN ring_carrier K /\
         (!s. ring_automorphism K s /\
              (!r. r IN ring_carrier rational_field ==> s(Cx r) = Cx r)
              ==> s x = x)
         ==> ?r. r IN ring_carrier rational_field /\ Cx r = x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD];
      EXPAND_TAC "K" THEN
      REWRITE_TAC[RING_HOMOMORPHISM_RATIONAL_SUBFIELD_GENERATED_CX];
      EXPAND_TAC "K" THEN SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[RING_POW_RING_ORDER];
      MP_TAC(SPEC `p:num` CYCLOTOMIC_SUBFIELD_FIXED_RATIONAL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `mu = modular_unit_series p` THEN
  ABBREV_TAC
   `g = ring_mul (laurent_field rational_field)
          (laurent_const rational_field ((&p:real) pow 12))
          (ring_inv (laurent_field rational_field) mu)` THEN
  SUBGOAL_THEN
   `mu IN ring_carrier(laurent_field rational_field) /\
    g IN ring_carrier(laurent_field rational_field) /\
    (&p:real) pow 12 IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `c /\ a /\ (a /\ c ==> b) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_POW;
               RATIONAL_NUM];
      EXPAND_TAC "mu" THEN ASM_SIMP_TAC[MODULAR_UNIT_SERIES_INTCOEFFS];
      STRIP_TAC THEN EXPAND_TAC "g" THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; LAURENT_CONST; FIELD_RATIONAL_FIELD]];
    ALL_TAC] THEN
  ABBREV_TAC
   `cj = \i. if i = 0
             then laurent_qexpand K p (laurent_coeffmap (rational_field,K) Cx
               mu)
             else laurent_qtwist K (ring_pow K z (i - 1))
                   (laurent_coeffmap (rational_field,K) Cx g)` THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`K:complex ring`; `Cx`; `p:num`; `z:complex`;
    `mu:((1->num)->real)#((1->num)->real)->bool`;
    `g:((1->num)->real)#((1->num)->real)->bool`; `n:num`]
   LAURENT_QSLOTS_PHIPROD_DESCENDS)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:num->((1->num)->real)#((1->num)->real)->bool`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])) THEN
  SUBGOAL_THEN
   `!n. laurent_intcoeffs ((cf:num->((1->num)->real)#((1->num)->real)->bool) n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC(ISPECL [`K:complex ring`; `Cx`; `p:num`; `z:complex`;
      `cf:num->((1->num)->real)#((1->num)->real)->bool`; `n:num`]
      MODULAR_UNIT_PHIPROD_INTCOEFFS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,K) Cx g =
    ring_mul (laurent_field K)
     (laurent_const K (ring_pow K (ring_of_num K p) 12))
     (ring_inv (laurent_field K) (laurent_coeffmap (rational_field,K) Cx mu))`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFFMAP_CONST_MUL_INV o
      lhand o snd) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "K" THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
                COMPLEX_RING_OF_NUM; COMPLEX_RING_POW; CX_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (cf:num->((1->num)->real)#((1->num)->real)->bool) n IN ring_carrier
          (subring_generated (laurent_field rational_field)
            (modular_jq rational_field INSERT
             IMAGE (laurent_const rational_field) (ring_carrier
               rational_field)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`K:complex ring`; `Cx`; `I:complex->complex`; `p:num`;
      `z:complex`; `cj:num->((1->num)->complex)#((1->num)->complex)->bool`;
      `cf:num->((1->num)->real)#((1->num)->real)->bool`; `n:num`]
      MODULAR_PHIGEN_MEM_ADJOIN_JQ_OF_QEXPAND_DESCENT_PHIPROD_UNIT) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [EXPAND_TAC "cj" THEN REWRITE_TAC[];
      X_GEN_TAC `b:num` THEN DISCH_TAC THEN EXPAND_TAC "cj" THEN
      ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?S:num->(1->num)->real.
      !n. S n IN ring_carrier(poly_ring rational_field (:1)) /\
            poly_extend (rational_field,laurent_field rational_field)
              (laurent_const rational_field)
              (\v:1. modular_jq rational_field) (S n) =
            (cf:num->((1->num)->real)#((1->num)->real)->bool) n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`laurent_const rational_field`; `rational_field`;
      `laurent_field rational_field`; `modular_jq rational_field`]
      IMAGE_POLY_EXTEND_1) THEN
    SIMP_TAC[LAURENT_CONST; MODULAR_JQ; FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s.
      (cf:num->((1->num)->real)#((1->num)->real)->bool) n IN s`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((z:complex) = ring_0 K) /\ field(laurent_field K) /\
                field(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_pow K (z:complex) p = ring_1 K` THEN
    ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i <= p ==>
    (cj:num->((1->num)->complex)#((1->num)->complex)->bool) i IN
                    ring_carrier(laurent_field K)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "cj" THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; LAURENT_COEFFMAP;
                 FIELD_RATIONAL_FIELD; RING_POW; FIELD_POW_EQ_0] THEN
    ASM_MESON_TAC[field; integral_domain];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:complex ring`; `p:num`;
    `cj:num->((1->num)->complex)#((1->num)->complex)->bool`]
    LAURENT_PHIPROD_ROOT_RELATION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(cj:num->((1->num)->complex)#((1->num)->complex)->bool) 0 =
    laurent_coeffmap (rational_field,K) Cx
             (laurent_qexpand rational_field p mu)`
  SUBST1_TAC THENL
   [EXPAND_TAC "cj" THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC
   `PH = laurent_coeffmap (rational_field,K) Cx o
         laurent_qexpand rational_field p` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field K) PH /\
    (!x. laurent_coeffmap (rational_field,K) Cx
           (laurent_qexpand rational_field p x) = PH x) /\
    (!x y. x IN ring_carrier(laurent_field rational_field) /\
           y IN ring_carrier(laurent_field rational_field) /\ PH x = PH y
           ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "PH" THEN REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `laurent_field rational_field` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                   RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`rational_field`; `p:num`]
        LAURENT_QEXPAND_INJECTIVE) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
      MP_TAC(ISPECL [`rational_field`; `K:complex ring`; `Cx`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (cf:num->((1->num)->real)#((1->num)->real)->bool) n IN
     ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (laurent_field rational_field) (0..p + 1)
      (\n. ring_mul (laurent_field rational_field) (cf n)
             (ring_pow (laurent_field rational_field) mu n)) =
    ring_0 (laurent_field rational_field) /\
    cf (p + 1) = ring_1 (laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
      check (fun th -> can (term_match [] `!x y. P x y ==> (x:A) = y`)
                         (concl th))) THEN
    ASM_SIMP_TAC[RING_SUM; RING_0; RING_1] THEN
    MP_TAC(ASSUME `ring_homomorphism(laurent_field rational_field,laurent_field
      K)
      (PH:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool))`) THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; FINITE_NUMSEG; o_DEF;
               RING_MUL; RING_POW; MATCH_MP RING_HOMOMORPHISM_MUL th;
               MATCH_MP RING_HOMOMORPHISM_POW th;
               MATCH_MP RING_HOMOMORPHISM_0 th;
               MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `p + 1` THEN EXISTS_TAC `S:num->(1->num)->real` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{i | i < p + 1} = 0..p` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_sum (laurent_field rational_field) (0..p + 1)
      (\n. ring_mul (laurent_field rational_field) (cf n)
             (ring_pow (laurent_field rational_field) mu n)) =
    ring_0 (laurent_field rational_field)` THEN
  REWRITE_TAC[GSYM ADD1; RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; ADD1; RING_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_ADD_SYM THEN
  ASM_SIMP_TAC[RING_SUM; RING_POW]);;

the_interface := modcurve_unitrelation_saved_interface;;
