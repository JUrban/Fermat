(* ========================================================================= *)
(* The unit series Delta(q)/Delta(q^p) for p = 2, 3: integer coefficients    *)
(* and reduction j^(p-1) in characteristic p.                                *)
(* No new definitions, overloads or infix. Numeral priority:                 *)
(* num, pinned after the needs; prioritize_real at the end, then the         *)
(* interface is restored.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

let modcurve_unitseriesint_saved_interface = !the_interface;;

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
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_tatej.ml";;
needs "FLT/modcurve_stark.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/modcurve_thetaj.ml";;

type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* LAURENT_OFINT_POLY_VAR: the integer series X maps to the Laurent          *)
(* variable t over any field.                                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_OFINT_POLY_VAR = prove
 (`!k:A ring.
     field k ==> laurent_ofint k (poly_var integer_ring 0) = laurent_t k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LRF_BASICS; SB_OFINT_COEFF] THEN
  X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `i:int`] LAURENT_COEFF_T_POW) THEN
  ASM_SIMP_TAC[RING_POW_1; LRF_BASICS] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[poly_var; INTEGER_RING; monomial_var] THEN
  ASM_CASES_TAC `&0:int <= i` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(\j. if j = 0 then num_of_int i else 0) =
                  (\j. if j = 0 then 1 else 0) <=> i = &1`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN EQ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[] THEN
        ASM_MESON_TAC[INT_OF_NUM_OF_INT];
        SIMP_TAC[NUM_OF_INT_OF_NUM]];
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0]];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INT_ARITH `&0:int <= &1`]]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_ETAUNIT_MONOMIAL_1: the eta unit prod (1 - q^n)^24 has            *)
(* constant term 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETAUNIT_MONOMIAL_1 = prove
 (`modular_etaunit monomial_1 = &1`,
  REWRITE_TAC[modular_etaunit; monomial_1; NUMSEG_CLAUSES; ARITH] THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; RING_POW_ONE] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_1; poly_const; monomial_1] THEN
  REWRITE_TAC[INTEGER_RING]);;

(* ------------------------------------------------------------------------- *)
(* PRIME_LT_5_CASES: the primes below 5 are 2 and 3.                         *)
(* ------------------------------------------------------------------------- *)

let PRIME_LT_5_CASES = prove
 (`!p. prime p /\ p < 5 ==> p = 2 \/ p = 3`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `p < 5 ==> p = 0 \/ p = 1 \/ p = 2 \/ p = 3 \/ p = 4`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_0; PRIME_1] THEN
  REWRITE_TAC[ARITH_RULE `4 = 2 EXP 2`; PRIME_EXP] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* INT_DIVIDES_DIV_SUB_1_NUM_OF_INT: for p <> 0, p | i and i / p - 1 >= 0    *)
(* iff i - p >= 0 and p | (i - p) (as a num); then i / p - 1 = (i - p) / p   *)
(* (as nums).                                                                *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_DIV_SUB_1_NUM_OF_INT = prove
 (`!p i. ~(p = 0)
         ==> ((&p divides i /\ &0 <= i div &p - &1) <=>
              (&0 <= i - &p /\ p divides num_of_int(i - &p))) /\
             (&p divides i /\ &0 <= i div &p - &1
              ==> num_of_int(i div &p - &1) = num_of_int(i - &p) DIV p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0:int < &p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  ASM_CASES_TAC `(&p:int) divides i` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:int` SUBST1_TAC o
      REWRITE_RULE[int_divides]) THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
    SUBGOAL_THEN `&p * c - &p:int = &p * (c - &1)` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_LE_MUL_EQ] THEN
    ASM_CASES_TAC `&0:int <= c - &1` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST1_TAC o
      MATCH_MP(MESON[INT_OF_NUM_OF_INT] `&0:int <= x ==> ?n. x = &n`)) THEN
    REWRITE_TAC[INT_OF_NUM_MUL; NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[DIV_MULT; DIVIDES_RMUL; DIVIDES_REFL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[num_divides; INT_OF_NUM_OF_INT] THEN
    UNDISCH_TAC `~((&p:int) divides i)` THEN
    REWRITE_TAC[int_divides] THEN MESON_TAC[INT_ARITH
     `i - p:int = p * x ==> i = p * (x + &1)`]]);;

(* ------------------------------------------------------------------------- *)
(* FIELD_MUL_INV_MUL_SHIFT: (t e) / ((t s) u) = (e h) / s in a field         *)
(* when t, s <> 0 and u h = 1.                                               *)
(* ------------------------------------------------------------------------- *)

let FIELD_MUL_INV_MUL_SHIFT = prove
 (`!f:A ring t e u h s.
     field f /\ t IN ring_carrier f /\ e IN ring_carrier f /\
     u IN ring_carrier f /\ h IN ring_carrier f /\ s IN ring_carrier f /\
     ~(t = ring_0 f) /\ ~(s = ring_0 f) /\ ring_mul f u h = ring_1 f
     ==> ring_mul f (ring_mul f t e)
          (ring_inv f (ring_mul f (ring_mul f t s) u)) =
         ring_div f (ring_mul f e h) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(u:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul f u h:A = ring_1 f` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* FIELD_MUL_INV_MUL_CANCEL: d / (d b) = a in a field when d <> 0 and        *)
(* a b = 1.                                                                  *)
(* ------------------------------------------------------------------------- *)

let FIELD_MUL_INV_MUL_CANCEL = prove
 (`!f:A ring d a b.
     field f /\ d IN ring_carrier f /\ a IN ring_carrier f /\
     b IN ring_carrier f /\ ~(d = ring_0 f) /\ ring_mul f a b = ring_1 f
     ==> ring_mul f d (ring_inv f (ring_mul f d b)) = a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul f a b:A = ring_1 f` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_ETAUNIT_QEXPAND_UNIT: the eta unit at q^p, as an integer power    *)
(* series supported on the monomials of {0}, is a unit of Z[[q]].            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETAUNIT_QEXPAND_UNIT = prove
 (`!p. ~(p = 0)
       ==> (\m:num->num. if (!i. ~(i = 0) ==> m i = 0) /\ p divides m 0
                         then modular_etaunit (\i. if i = 0 then m 0 DIV p
                                                  else 0)
                         else &0) IN
           ring_carrier(powser_ring integer_ring {0}) /\
           ring_unit (powser_ring integer_ring {0})
            (\m:num->num. if (!i. ~(i = 0) ==> m i = 0) /\ p divides m 0
                          then modular_etaunit (\i. if i = 0 then m 0 DIV p
                                                   else 0)
                          else &0)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN X_GEN_TAC `m:num->num` THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[RING_UNIT_POWSER_RING] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[monomial_1; DIVIDES_0] THEN
    ASM_SIMP_TAC[DIV_0; GSYM monomial_1; COND_ID;
                 ETA_AX; MODULAR_ETAUNIT_MONOMIAL_1] THEN
    REWRITE_TAC[INTEGER_RING; RING_UNIT_1] THEN
    REWRITE_TAC[GSYM INTEGER_RING; RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_DELTA_OFINT_QEXPAND: over any field, Delta(q^p) = t^p times the   *)
(* eta unit at q^p (coefficientwise: LAURENT_QEXPAND, SB_OFINT_COEFF).       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_OFINT_QEXPAND = prove
 (`!(k:A ring) p.
      field k /\ ~(p = 0)
      ==> laurent_qexpand k p
            (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                               (poly_var integer_ring 0) modular_etaunit)) =
          ring_mul (laurent_field k)
           (ring_pow (laurent_field k) (laurent_t k) p)
           (laurent_ofint k
             (\m:num->num. if (!i. ~(i = 0) ==> m i = 0) /\ p divides m 0
                           then modular_etaunit (\i. if i = 0 then m 0 DIV p
                                                    else 0)
                           else &0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                     (poly_var integer_ring 0) modular_etaunit) =
    ring_mul (laurent_field k)
     (ring_pow (laurent_field k) (laurent_t (k:A ring)) 1)
     (laurent_ofint k modular_etaunit)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_1; LRF_BASICS; GSYM LAURENT_OFINT_POLY_VAR] THEN
    MP_TAC(SPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    REWRITE_TAC[POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
     (ring_pow (laurent_field k) (laurent_t (k:A ring)) 1)
     (laurent_ofint k modular_etaunit) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; LRF_BASICS; SB_OFINT_COEFF];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; RING_MUL; RING_POW; LRF_BASICS;
               SB_OFINT_COEFF; LAURENT_COEFF_MUL_T_POW] THEN
  X_GEN_TAC `i:int` THEN
  MP_TAC(SPECL [`p:num`; `i:int`] INT_DIVIDES_DIV_SUB_1_NUM_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(&p:int) divides i` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&0:int <= i div &p - &1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&0:int <= i - &p` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p divides num_of_int(i - &p)` THEN
  ASM_SIMP_TAC[RING_OF_INT_0] THEN DISCH_THEN SUBST1_TAC THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_DELTA_QEXPAND_QUOTIENT: over any field, Delta(q) / Delta(q^p) =   *)
(* F / t^(p-1) for the integer series F = eta / eta(q^p), the same F for     *)
(* every field.                                                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_QEXPAND_QUOTIENT = prove
 (`!p (k:A ring).
      ~(p = 0) /\ field k
      ==> ring_mul (laurent_field k)
           (laurent_ofint k
             (ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) modular_etaunit))
           (ring_inv (laurent_field k)
             (laurent_qexpand k p
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit)))) =
          ring_div (laurent_field k)
           (laurent_ofint k
             (ring_mul (powser_ring integer_ring {0}) modular_etaunit
               (ring_inv (powser_ring integer_ring {0})
                 (\m:num->num. if (!i. ~(i = 0) ==> m i = 0) /\
                                  p divides m 0
                               then modular_etaunit
                                     (\i. if i = 0 then m 0 DIV p else 0)
                               else &0))))
           (ring_pow (laurent_field k) (laurent_t k) (p - 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` MODULAR_ETAUNIT_QEXPAND_UNIT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ep = \m:num->num. if (!i. ~(i = 0) ==> m i = 0) /\ p divides m 0
                      then modular_etaunit (\i. if i = 0 then m 0 DIV p
                                               else 0)
                      else &0` THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_DELTA_OFINT_QEXPAND] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER; RING_INV;
               LAURENT_OFINT_POLY_VAR] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) (laurent_t (k:A ring)) p =
    ring_mul (laurent_field k) (laurent_t k)
     (ring_pow (laurent_field k) (laurent_t k) (p - 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FIELD_MUL_INV_MUL_SHIFT THEN
  ASM_SIMP_TAC[LRF_BASICS; RING_POW; SB_OFINT_COEFF; FIELD_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ep:(num->num)->int`;
    `ring_inv (powser_ring integer_ring {0}) (ep:(num->num)->int)`]) THEN
  ASM_SIMP_TAC[RING_INV; RING_MUL_RINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_DELTA_QEXPAND_QUOTIENT_CHARP_SMALL: in characteristic p = 2 or    *)
(* 3, Delta(q) / Delta(q^p) = j^(p-1) (Frobenius                             *)
(* LAURENT_POW_CHAR_QEXPAND_INT and j Delta = 1, SB_JQ_DELTA_SMALL).         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_QEXPAND_QUOTIENT_CHARP_SMALL = prove
 (`!(k:A ring) p.
      field k /\ prime p /\ p < 5 /\ ring_char k = p
      ==> ring_mul (laurent_field k)
           (laurent_ofint k
             (ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) modular_etaunit))
           (ring_inv (laurent_field k)
             (laurent_qexpand k p
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit)))) =
          ring_pow (laurent_field k) (modular_jq k) (p - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` SB_JQ_DELTA_SMALL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_LT_5_CASES]; ALL_TAC] THEN
  ABBREV_TAC
   `d = laurent_ofint (k:A ring)
         (ring_mul (powser_ring integer_ring {0})
           (poly_var integer_ring 0) modular_etaunit)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[SB_OFINT_COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qexpand k p d = ring_pow (laurent_field (k:A ring)) d p`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_POW_CHAR_QEXPAND_INT THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN ASM_SIMP_TAC[SB_OFINT_COEFF] THEN
    GEN_TAC THEN COND_CASES_TAC THEN MESON_TAC[RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) d p =
    ring_mul (laurent_field k) d
     (ring_pow (laurent_field (k:A ring)) d (p - 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FIELD_MUL_INV_MUL_CANCEL THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[LRF_BASICS; RING_POW; GSYM RING_MUL_POW; RING_POW_ONE] THEN
  DISCH_TAC THEN UNDISCH_TAC
   `ring_mul (laurent_field k) (modular_jq k) d =
    ring_1 (laurent_field (k:A ring))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL; LRF_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_UNIT_SERIES_INT_JQ_POW_SMALL:                                     *)
(* for p prime, p < 5, the unit series                                       *)
(* Delta(q) / Delta(q^p) has integer coefficients and reduces to j^(p-1) in  *)
(* every field of characteristic p. An integer Laurent series is rendered    *)
(* as a Laurent series over rational_field with integer coefficients (as     *)
(* EXISTS_QEXPAND_JQINT_SUB_POW_EQ_NATCAST_MUL); its image in k is taken     *)
(* coefficientwise. Proof: MODULAR_DELTA_QEXPAND_QUOTIENT for rational_field *)
(* and k, MODULAR_DELTA_QEXPAND_QUOTIENT_CHARP_SMALL.                        *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_unitseriesint_saved_interface;;
