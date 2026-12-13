(* ========================================================================= *)
(* The modular polynomial of level 2: any monic Phi in Z[Y][X] of            *)
(* X-degree dedekind_psi 2 = 3 with Phi(j(q^2), j(q)) = 0 as a Laurent       *)
(* series over Q is phi_two. Route: Phi splits as                            *)
(* (X - j(q^4))(X - j(q))(X - j(-q)) over the Laurent field                  *)
(* (MODULAR_PHIGEN_SPLITS_PRIME_OF_PRIMITIVE_ROOT at z = -1), so each        *)
(* X-coefficient of Phi evaluated at j(q^2) is a symmetric function of       *)
(* the three roots; seven low q-coefficients of the roots (computed by       *)
(* LAURENT_LOWCOEFFS_MUL_INT) fix the coefficients at q^-6 .. q^0, and a     *)
(* polynomial of degree <= 3 in j with zero coefficients at q^-3 .. q^0      *)
(* is 0 (MODULAR_JQ_ZPOLY_EQ_0_OF_COEFF).                                    *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end, then the interface is        *)
(* restored.                                                                 *)
(* ========================================================================= *)

let modcurve_phitwoeq_saved_interface = !the_interface;;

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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_phigenprimroot.ml";;
needs "FLT/modcurve_jnumsix.ml";;
needs "FLT/modcurve_phi23.ml";;

type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* LAURENT_LOWCOEFFS_MUL (general): the low Laurent coefficients of a        *)
(* product from those of the factors (a Cauchy product of n terms).          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_LOWCOEFFS_MUL = prove
 (`!(k:A ring) (z:((1->num)->A)#((1->num)->A)->bool) w (a:int) (b:int) n
    (f:num->A) (g:num->A).
     field k /\
     z IN ring_carrier(laurent_field k) /\ w IN ring_carrier(laurent_field k) /\
     (!j. j < a ==> laurent_coeff k j z = ring_0 k) /\
     (!j. j < b ==> laurent_coeff k j w = ring_0 k) /\
     (!i. i < n ==> laurent_coeff k (a + &i) z = f i) /\
     (!i. i < n ==> laurent_coeff k (b + &i) w = g i)
     ==> (!j. j < a + b
              ==> laurent_coeff k j (ring_mul (laurent_field k) z w) =
                  ring_0 k) /\
         (!i. i < n
              ==> laurent_coeff k (a + b + &i)
                    (ring_mul (laurent_field k) z w) =
                  ring_sum k (0..i) (\t. ring_mul k (f t) (g (i - t))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?N:num. abs a + abs b:int = &N` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(abs a + abs b)` THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(&N) <= a:int /\ --(&N) <= b:int` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
   (ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
            `w:((1->num)->A)#((1->num)->A)->bool`; `N:num`]
    LAURENT_COEFF_MUL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `!j t. laurent_coeff k t z = ring_0 k \/
          laurent_coeff k (j - t) (w:((1->num)->A)#((1->num)->A)->bool) =
          ring_0 k
          ==> ring_mul k (laurent_coeff k t z) (laurent_coeff k (j - t) w) =
              ring_0 k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `t:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_CASES_TAC `t:int < a` THEN ASM_SIMP_TAC[] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (IMAGE (\s. a + &s) (0..i))
      (\j. ring_mul k (laurent_coeff k j z)
             (laurent_coeff k ((a + b + &i) - j)
               (w:((1->num)->A)#((1->num)->A)->bool)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; IN_ELIM_THM;
                IN_IMAGE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:int` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_CASES_TAC `t:int < a` THEN ASM_SIMP_TAC[] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `a + &i:int < t` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(?x. t:int = a + &x /\ 0 <= x /\ x <= i)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `num_of_int(t - a)` THEN
      SUBGOAL_THEN `&(num_of_int(t - a)):int = t - a` MP_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE; LE_0] THEN ASM_INT_ARITH_TAC;
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [SIMP_TAC[INT_EQ_ADD_LCANCEL; INT_OF_NUM_EQ]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `s:num` THEN REWRITE_TAC[IN_NUMSEG; o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a + b + &i) - (a + &s):int = b + &(i - s)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN INT_ARITH_TAC; ALL_TAC] THEN
  BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* POLY_EXTEND_BIVAR_EQ_LAURENT_ZPOLY2 (general): evaluating Phi in          *)
(* Z[Y][X] at (x, y) is laurent_zpoly2 of its coefficient function.          *)
(* ------------------------------------------------------------------------- *)

let POLY_EXTEND_BIVAR_EQ_LAURENT_ZPOLY2 = prove
 (`!(k:A ring) (ph:(1->num)->(1->num)->int) m
    (x:((1->num)->A)#((1->num)->A)->bool) y.
     field k /\
     ph IN ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
     (!a b. m < a \/ m < b ==> coeff b (coeff a ph) = &0) /\
     x IN ring_carrier(laurent_field k) /\ y IN ring_carrier(laurent_field k)
     ==> poly_extend (poly_ring integer_ring (:1),laurent_field k)
          (poly_extend (integer_ring,laurent_field k)
             (ring_of_int (laurent_field k)) (\v:1. x))
          (\v:1. y) ph =
         laurent_zpoly2 k (\a b. coeff b (coeff a ph)) m x y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a. coeff a (ph:(1->num)->(1->num)->int) IN
                    ring_carrier(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_MESON_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(integer_ring,laurent_field k)
                 (ring_of_int(laurent_field(k:A ring)))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
  ABBREV_TAC `g = poly_extend (integer_ring,laurent_field(k:A ring))
                    (ring_of_int (laurent_field k))
                    (\v:1. (x:((1->num)->A)#((1->num)->A)->bool))` THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring integer_ring (:1),
                 laurent_field(k:A ring))
                 (g:((1->num)->int)->((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (g:((1->num)->int)->((1->num)->A)#((1->num)->A)->bool)
          (coeff a (ph:(1->num)->(1->num)->int)) =
        ring_sum (laurent_field k) (0..m)
         (\b. ring_mul (laurent_field k)
               (laurent_const k (ring_of_int k (coeff b (coeff a ph))))
               (ring_pow (laurent_field(k:A ring)) x b))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`integer_ring`; `laurent_field(k:A ring)`;
      `ring_of_int(laurent_field(k:A ring))`;
      `\v:1. (x:((1->num)->A)#((1->num)->A)->bool)`;
      `coeff a (ph:(1->num)->(1->num)->int)`; `m:num`]
      POLY_EXTEND_UNIVARIATE_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_LE_COEFF THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
        ASM_REWRITE_TAC[INTEGER_RING] THEN ASM_MESON_TAC[NOT_LT]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                   `laurent_const(k:A ring)`] RING_HOMOMORPHISM_RING_OF_INT)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring integer_ring (:1)`; `laurent_field(k:A ring)`;
    `g:((1->num)->int)->((1->num)->A)#((1->num)->A)->bool`;
    `\v:1. (y:((1->num)->A)#((1->num)->A)->bool)`;
    `ph:(1->num)->(1->num)->int`; `m:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_LE_COEFF THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
      X_GEN_TAC `a:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_LE] THEN DISCH_TAC THEN REWRITE_TAC[POLY_RING] THEN
      ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
      ASM_SIMP_TAC[COEFF_POLY_0; INTEGER_RING]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[LAURENT_ZPOLY2]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_COEFFS_OF_POLY: a monic Phi of degree             *)
(* dedekind_psi N with Phi(j(q^N), j) = 0 gives modular polynomial data      *)
(* (c,m) with c a b = coeff b (coeff a Phi).                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_COEFFS_OF_POLY = prove
 (`!N (ph:(1->num)->(1->num)->int).
     ~(N = 0) /\
     ph IN ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
     monic (poly_ring integer_ring (:1)) ph /\
     poly_deg (poly_ring integer_ring (:1)) ph = dedekind_psi N /\
     poly_extend (poly_ring integer_ring (:1),laurent_field rational_field)
      (poly_extend (integer_ring,laurent_field rational_field)
         (ring_of_int (laurent_field rational_field))
         (\v:1. modular_jq rational_field))
      (\v:1. laurent_qexpand rational_field N (modular_jq rational_field))
      ph =
     ring_0 (laurent_field rational_field)
     ==> ?m. (!a b. m < a \/ m < b ==> coeff b (coeff a ph) = &0) /\
             (!b. coeff b (coeff (dedekind_psi N) ph) =
                  if b = 0 then &1 else &0) /\
             (!a b. dedekind_psi N < a ==> coeff b (coeff a ph) = &0) /\
             laurent_zpoly2 rational_field (\a b. coeff b (coeff a ph)) m
              (modular_jq rational_field)
              (laurent_qexpand rational_field N
                 (modular_jq rational_field)) =
             ring_0 (laurent_field rational_field)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. coeff a (ph:(1->num)->(1->num)->int) IN
                    ring_carrier(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_MESON_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. dedekind_psi N < a ==> coeff b (coeff a ph:(1->num)->int) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring integer_ring (:1)`;
                   `ph:(1->num)->(1->num)->int`; `a:num`] COEFF_ABOVE_DEG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POLY_RING; COEFF_POLY_0; INTEGER_RING];
    ALL_TAC] THEN
  EXISTS_TAC `dedekind_psi N +
              nsum (0..dedekind_psi N)
                (\a. poly_deg integer_ring (coeff a ph:(1->num)->int))` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    ASM_CASES_TAC `dedekind_psi N < a` THEN ASM_SIMP_TAC[] THEN
    STRIP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `coeff a (ph:(1->num)->(1->num)->int)`;
                   `b:num`] COEFF_ABOVE_DEG) THEN
    REWRITE_TAC[INTEGER_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg integer_ring (coeff a ph:(1->num)->int) <=
      nsum (0..dedekind_psi N)
        (\a. poly_deg integer_ring (coeff a ph:(1->num)->int))`
    MP_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MP_TAC(ISPECL [`{a:num}`; `0..dedekind_psi N`;
                   `\a. poly_deg integer_ring (coeff a ph:(1->num)->int)`]
      NSUM_SUBSET_SIMPLE) THEN
    REWRITE_TAC[FINITE_NUMSEG; NSUM_SING; SING_SUBSET; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
    UNDISCH_TAC `monic (poly_ring integer_ring (:1))
      (ph:(1->num)->(1->num)->int)` THEN
    ASM_REWRITE_TAC[monic] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POLY_RING; COEFF_POLY_1; INTEGER_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `ring_0 (laurent_field rational_field)`)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EXTEND_BIVAR_EQ_LAURENT_ZPOLY2 THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; MODULAR_JQ; LAURENT_QEXPAND]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_LOWCOEFFS_MUL_INT (general): integer-list form of                 *)
(* LAURENT_LOWCOEFFS_MUL (start a + b = c, coefficients by isum).            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_LOWCOEFFS_MUL_INT = prove
 (`!(k:A ring) (z:((1->num)->A)#((1->num)->A)->bool) w (a:int) b c n
    (f:num->int) g h.
     field k /\
     z IN ring_carrier(laurent_field k) /\ w IN ring_carrier(laurent_field k) /\
     a + b = c /\
     (!i. i < n ==> isum (0..i) (\t. f t * g (i - t)) = h i) /\
     ((!j. j < a ==> laurent_coeff k j z = ring_0 k) /\
      (!i. i < n ==> laurent_coeff k (a + &i) z = ring_of_int k (f i))) /\
     ((!j. j < b ==> laurent_coeff k j w = ring_0 k) /\
      (!i. i < n ==> laurent_coeff k (b + &i) w = ring_of_int k (g i)))
     ==> (!j. j < c
              ==> laurent_coeff k j (ring_mul (laurent_field k) z w) =
                  ring_0 k) /\
         (!i. i < n
              ==> laurent_coeff k (c + &i) (ring_mul (laurent_field k) z w) =
                  ring_of_int k (h i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> concl th = `a + b:int = c`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                 `w:((1->num)->A)#((1->num)->A)->bool`; `a:int`; `b:int`;
                 `n:num`; `\i. ring_of_int k ((f:num->int) i):A`;
                 `\i. ring_of_int k ((g:num->int) i):A`]
    LAURENT_LOWCOEFFS_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_ADD_ASSOC] THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_of_int k (isum (0..i) (\t. (f:num->int) t * g (i - t))):A` THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_OF_INT_ISUM; FINITE_NUMSEG; RING_OF_INT_MUL];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Low q-coefficients over Q (seven terms each) of j, j(-q), j(q^4)          *)
(* and of their products; phi2_nf_mul applies LAURENT_LOWCOEFFS_MUL_INT      *)
(* with the coefficient list computed.                                       *)
(* ------------------------------------------------------------------------- *)

let phi2_nf_eval_conv =
  TOP_DEPTH_CONV EXPAND_ISUM_CONV THENC DEPTH_CONV BETA_CONV THENC
  NUM_REDUCE_CONV THENC DEPTH_CONV EL_CONV THENC INT_REDUCE_CONV;;

let PHI2_NF_JQ = prove
 (`(!j. j < --(&1)
        ==> laurent_coeff rational_field j (modular_jq rational_field) =
            ring_0 rational_field) /\
   (!i. i < 7
        ==> laurent_coeff rational_field (--(&1) + &i)
              (modular_jq rational_field) =
            ring_of_int rational_field
             (EL i [&1; &744; &196884; &21493760; &864299970; &20245856256;
                    &333202640600]))`,
  SIMP_TAC[MODULAR_JQ; FIELD_RATIONAL_FIELD] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    CONV_TAC(EXPAND_CASES_CONV THENC INT_REDUCE_CONV) THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; COEFF_JNUM_LE_TWELVE] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]]);;

let phi2_nf_jq_exp =
  CONV_RULE(RAND_CONV(EXPAND_CASES_CONV THENC INT_REDUCE_CONV THENC
                      DEPTH_CONV EL_CONV)) PHI2_NF_JQ;;

let PHI2_NF_JQ_NEG = prove
 (`(!j. j < --(&1)
        ==> laurent_coeff rational_field j
              (laurent_qtwist rational_field (--(&1)) (modular_jq
                rational_field)) =
            ring_0 rational_field) /\
   (!i. i < 7
        ==> laurent_coeff rational_field (--(&1) + &i)
              (laurent_qtwist rational_field (--(&1)) (modular_jq
                rational_field)) =
            ring_of_int rational_field
             (EL i [-- &1; &744; -- &196884; &21493760; -- &864299970;
                    &20245856256; -- &333202640600]))`,
  MP_TAC(ISPECL [`rational_field`; `--(&1):real`; `modular_jq rational_field`]
    LAURENT_COEFF_QTWIST) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FIELD_RATIONAL_FIELD; MODULAR_JQ] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    SIMP_TAC[RATIONAL_CLOSED] THEN REAL_ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PHI2_NF_JQ] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_MUL_RZERO];
    ALL_TAC] THEN
  CONV_TAC(EXPAND_CASES_CONV THENC INT_REDUCE_CONV THENC
           DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[phi2_nf_jq_exp] THEN
  REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW; UNIT_GROUP;
              RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let phi2_nf_mul =
  let tmpl = `\t:num. isum (0..t) (\s. EL s (LL:int list) * EL (t - s) (MM:int
    list))` in
  let ll = `LL:int list` and mm = `MM:int list` in
  fun zc wc th1 th2 ->
    let parts th =
      let c2 = rand(concl th) in
      let i,b = dest_forall c2 in
      let ant,eq = dest_imp b in
      let l,r = dest_eq eq in
      let ai = rand(rator l) in
      (lhand ai, rand l, rand(rand r), rand ant) in
    let a,z,lst1,n = parts th1 and b,w,lst2,_ = parts th2 in
    let nn = dest_small_numeral n in
    let c = rhs(concl(INT_REDUCE_CONV(mk_binop `(+):int->int->int` a b))) in
    let f = vsubst [lst1,ll; lst2,mm] tmpl in
    let vals = map (fun t -> rhs(concl((BETA_CONV THENC phi2_nf_eval_conv)
                      (mk_comb(f,mk_small_numeral t))))) (0--(nn-1)) in
    let r = mk_list(vals,`:int`) in
    let fl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->int
      list->int`,`i:num`),lst1))
    and gl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->int
      list->int`,`i:num`),lst2))
    and hl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->int
      list->int`,`i:num`),r)) in
    let pth = BETA_RULE(ISPECL [`rational_field`; z; w; a; b; c; n; fl; gl; hl]
                LAURENT_LOWCOEFFS_MUL_INT) in
    let abth = EQT_ELIM(INT_REDUCE_CONV(mk_eq(mk_binop `(+):int->int->int` a
      b,c))) in
    let isumtm = el 4 (conjuncts(lhand(concl pth))) in
    let isumth = prove(isumtm, CONV_TAC(EXPAND_CASES_CONV THENC
      phi2_nf_eval_conv) THEN
                               REWRITE_TAC[]) in
    MP pth (end_itlist CONJ [FIELD_RATIONAL_FIELD; zc; wc; abth; isumth; th1;
      th2]);;

let phi2_jq_in = CONJUNCT1(MATCH_MP MODULAR_JQ FIELD_RATIONAL_FIELD);;

let PHI2_JQNEG_IN = prove
 (`laurent_qtwist rational_field (--(&1)) (modular_jq rational_field) IN
   ring_carrier(laurent_field rational_field)`,
  MP_TAC(ISPECL [`rational_field`; `--(&1):real`; `modular_jq rational_field`]
    LAURENT_COEFF_QTWIST) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FIELD_RATIONAL_FIELD; MODULAR_JQ] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    SIMP_TAC[RATIONAL_CLOSED] THEN REAL_ARITH_TAC;
    SIMP_TAC[]]);;

let phi2_nf_bc = phi2_nf_mul phi2_jq_in PHI2_JQNEG_IN PHI2_NF_JQ
  PHI2_NF_JQ_NEG;;

let PHI2_NF_JQ4 = prove
 (`(!j. j < --(&4)
        ==> laurent_coeff rational_field j
              (laurent_qexpand rational_field 4 (modular_jq rational_field)) =
            ring_0 rational_field) /\
   (!i. i < 7
        ==> laurent_coeff rational_field (--(&4) + &i)
              (laurent_qexpand rational_field 4 (modular_jq rational_field)) =
            ring_of_int rational_field (EL i [&1; &0; &0; &0; &744; &0; &0]))`,
  MP_TAC(ISPECL [`rational_field`; `4`; `modular_jq rational_field`]
    LAURENT_QEXPAND) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; phi2_jq_in; ARITH_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN CONJ_TAC THENL
   [X_GEN_TAC `j:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(CONJUNCT1 PHI2_NF_JQ) THEN
    MP_TAC(SPECL [`j:int`; `&4:int`] INT_DIVISION) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(EXPAND_CASES_CONV THENC INT_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[phi2_nf_jq_exp] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[RING_OF_INT_0]);;

let phi2_jq4_in = CONJUNCT1(MP (ISPECL [`rational_field`; `4`;
  `modular_jq rational_field`] LAURENT_QEXPAND)
  (CONJ FIELD_RATIONAL_FIELD (CONJ (ARITH_RULE `~(4 = 0)`) phi2_jq_in)));;

let phi2_mul_in th1 th2 = MATCH_MP RING_MUL (CONJ th1 th2);;

let phi2_nf_ab = phi2_nf_mul phi2_jq4_in phi2_jq_in PHI2_NF_JQ4 PHI2_NF_JQ;;

let phi2_nf_ac = phi2_nf_mul phi2_jq4_in PHI2_JQNEG_IN PHI2_NF_JQ4
  PHI2_NF_JQ_NEG;;

let phi2_nf_abc = phi2_nf_mul phi2_jq4_in (phi2_mul_in phi2_jq_in PHI2_JQNEG_IN)
  PHI2_NF_JQ4 phi2_nf_bc;;

let phi2_nf_j2 = phi2_nf_mul phi2_jq_in phi2_jq_in PHI2_NF_JQ PHI2_NF_JQ;;

let phi2_nf_j3 = phi2_nf_mul (phi2_mul_in phi2_jq_in phi2_jq_in) phi2_jq_in
  phi2_nf_j2 PHI2_NF_JQ;;

let PHI2_RING_ORDER_NEG1 = prove
 (`ring_order rational_field (--(&1)) = 2`,
  MP_TAC(ISPECL [`rational_field`; `--(&1):real`; `2`] RING_ORDER_UNIQUE) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_FIELD_OPS] THEN
  SIMP_TAC[RATIONAL_CLOSED] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_POW_NEG; REAL_POW_ONE; DIVIDES_2] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let PHI2_SPLIT = prove
 (`!ph:(1->num)->(1->num)->int.
     ph IN ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
     monic (poly_ring integer_ring (:1)) ph /\
     poly_deg (poly_ring integer_ring (:1)) ph = dedekind_psi 2 /\
     poly_extend (poly_ring integer_ring (:1),laurent_field rational_field)
      (poly_extend (integer_ring,laurent_field rational_field)
         (ring_of_int (laurent_field rational_field))
         (\v:1. modular_jq rational_field))
      (\v:1. laurent_qexpand rational_field 2 (modular_jq rational_field))
      ph =
     ring_0 (laurent_field rational_field)
     ==> (\a. poly_extend (integer_ring,laurent_field rational_field)
                (ring_of_int (laurent_field rational_field))
                (\v:1. laurent_qexpand rational_field 2
                         (modular_jq rational_field)) a) o ph =
         ring_mul (poly_ring (laurent_field rational_field) (:1))
          (poly_sub (laurent_field rational_field)
            (poly_var (laurent_field rational_field) one)
            (poly_const (laurent_field rational_field)
              (laurent_qexpand rational_field 4 (modular_jq rational_field))))
          (ring_mul (poly_ring (laurent_field rational_field) (:1))
            (poly_sub (laurent_field rational_field)
              (poly_var (laurent_field rational_field) one)
              (poly_const (laurent_field rational_field)
                (modular_jq rational_field)))
            (poly_sub (laurent_field rational_field)
              (poly_var (laurent_field rational_field) one)
              (poly_const (laurent_field rational_field)
                (laurent_qtwist rational_field (--(&1))
                  (modular_jq rational_field)))))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(--(&1):real) IN ring_carrier rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`2`; `ph:(1->num)->(1->num)->int`]
    MODULAR_POLYNOMIAL_DATA_COEFFS_OF_POLY) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rational_field`; `--(&1):real`; `2`;
    `\a b. coeff b (coeff a (ph:(1->num)->(1->num)->int))`; `m:num`]
    MODULAR_PHIGEN_SPLITS_PRIME_OF_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; PHI2_RING_ORDER_NEG1; PRIME_2] THEN
  SUBGOAL_THEN `!a:1->num. (\v:1. a one) = a` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:1->num b:1->num. coeff (b one) (coeff (a one) ph):int) = ph`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; COEFF]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`poly_ring (laurent_field rational_field) (:1)`;
    `\b. poly_sub (laurent_field rational_field)
          (poly_var (laurent_field rational_field) one)
          (poly_const (laurent_field rational_field)
            (laurent_qtwist rational_field (ring_pow rational_field (--(&1)) b)
              (modular_jq rational_field)))`] RING_PRODUCT_LT_2) THEN
  ASM_SIMP_TAC[RING_POW_0; RING_POW_1] THEN
  SIMP_TAC[LAURENT_QTWIST_1; FIELD_RATIONAL_FIELD; phi2_jq_in] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `poly_var (laurent_field rational_field) one IN
      ring_carrier(poly_ring (laurent_field rational_field) (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field rational_field`; `(:1)`]
      RING_HOMOMORPHISM_POLY_CONST) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `poly_sub (laurent_field rational_field) =
                  ring_sub (poly_ring (laurent_field rational_field) (:1))`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; phi2_jq_in; PHI2_JQNEG_IN];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* POLY_X_SUB_CONST_CUBIC_COEFFS (general): the coefficients 0, 1, 2         *)
(* of (X - u)(X - v)(X - w) (local copy of the expansion                     *)
(* POLY_X_SUB_CONST_CUBIC_EXPAND of FLT/modcurve_phi2velu.ml).               *)
(* ------------------------------------------------------------------------- *)

let POLY_X_SUB_CONST_CUBIC_COEFFS = prove
 (`!(k:A ring) u v w.
     u IN ring_carrier k /\ v IN ring_carrier k /\ w IN ring_carrier k
     ==> coeff 0 (ring_mul (poly_ring k (:1))
                   (poly_sub k (poly_var k one) (poly_const k u))
                   (ring_mul (poly_ring k (:1))
                     (poly_sub k (poly_var k one) (poly_const k v))
                     (poly_sub k (poly_var k one) (poly_const k w)))) =
         ring_neg k (ring_mul k (ring_mul k u v) w) /\
         coeff 1 (ring_mul (poly_ring k (:1))
                   (poly_sub k (poly_var k one) (poly_const k u))
                   (ring_mul (poly_ring k (:1))
                     (poly_sub k (poly_var k one) (poly_const k v))
                     (poly_sub k (poly_var k one) (poly_const k w)))) =
         ring_add k (ring_add k (ring_mul k u v) (ring_mul k u w))
           (ring_mul k v w) /\
         coeff 2 (ring_mul (poly_ring k (:1))
                   (poly_sub k (poly_var k one) (poly_const k u))
                   (ring_mul (poly_ring k (:1))
                     (poly_sub k (poly_var k one) (poly_const k v))
                     (poly_sub k (poly_var k one) (poly_const k w)))) =
         ring_neg k (ring_add k (ring_add k u v) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `let r = poly_ring (k:A ring) (:1) and x = poly_var k one
    and c = poly_const k in
    ring_mul r (ring_sub r x (c u))
      (ring_mul r (ring_sub r x (c v)) (ring_sub r x (c w))) =
    ring_add r (ring_add r (ring_add r (ring_pow r x 3)
      (ring_mul r (c (ring_neg k (ring_add k (ring_add k u v) w)))
        (ring_pow r x 2)))
      (ring_mul r (c (ring_add k (ring_add k (ring_mul k u v)
         (ring_mul k u w)) (ring_mul k v w))) x))
     (c (ring_neg k (ring_mul k (ring_mul k u v) w)))`
  MP_TAC THENL
   [CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun hom ->
      ASSUM_LIST(fun ths ->
        CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 30
          (map (fun t -> MATCH_MP t hom)
            [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_NEG;
             RING_HOMOMORPHISM_MUL] @
           [RING_ADD; RING_NEG; RING_MUL] @ ths))) THEN
      ASSUME_TAC hom) THEN
    SUBGOAL_THEN
     `poly_var k one IN ring_carrier(poly_ring (k:A ring) (:1)) /\
      poly_const k (u:A) IN ring_carrier(poly_ring k (:1)) /\
      poly_const k (v:A) IN ring_carrier(poly_ring k (:1)) /\
      poly_const k (w:A) IN ring_carrier(poly_ring k (:1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR;
                    SUBSET_UNIV];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`poly_var k one IN ring_carrier(poly_ring (k:A ring) (:1))`;
      `poly_const k (u:A) IN ring_carrier(poly_ring k (:1))`;
      `poly_const k (v:A) IN ring_carrier(poly_ring k (:1))`;
      `poly_const k (w:A) IN ring_carrier(poly_ring k (:1))`] THEN
    SPEC_TAC(`poly_const k (w:A):(1->num)->A`,`cw:(1->num)->A`) THEN
    SPEC_TAC(`poly_const k (v:A):(1->num)->A`,`cv:(1->num)->A`) THEN
    SPEC_TAC(`poly_const k (u:A):(1->num)->A`,`cu:(1->num)->A`) THEN
    SPEC_TAC(`poly_var (k:A ring) one`,`x:(1->num)->A`) THEN
    SPEC_TAC(`poly_ring (k:A ring) (:1)`,`r:((1->num)->A)ring`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;
    CONV_TAC(TOP_DEPTH_CONV let_CONV)] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring (k:A ring) (:1)) = poly_add k /\
    ring_sub (poly_ring k (:1)) = poly_sub k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var (k:A ring) one IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. coeff d (ring_pow (poly_ring k (:1)) (poly_var (k:A ring) one) 3) =
        if d = 3 then ring_1 k else ring_0 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 (k:A ring)`; `3`; `d:num`]
      COEFF_POLY_CONST_MUL_VAR_POW) THEN
    REWRITE_TAC[RING_1] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
     (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. c IN ring_carrier k
          ==> coeff d (ring_mul (poly_ring k (:1)) (poly_const k c)
                        (poly_var (k:A ring) one)) =
              if d = 1 then c else ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `1`; `d:num`]
      COEFF_POLY_CONST_MUL_VAR_POW) THEN
    ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST] THEN
  SUBGOAL_THEN
   `ring_neg k (ring_add k (ring_add k u v) w) IN ring_carrier k /\
    ring_add k (ring_add k (ring_mul k u v) (ring_mul k u w)) (ring_mul k v w)
    IN ring_carrier (k:A ring) /\
    ring_neg k (ring_mul k (ring_mul k u v) w) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_NEG; RING_ADD; RING_MUL;
               RING_0]);;

let PHI2_EVALS = prove
 (`!ph:(1->num)->(1->num)->int.
     ph IN ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
     monic (poly_ring integer_ring (:1)) ph /\
     poly_deg (poly_ring integer_ring (:1)) ph = dedekind_psi 2 /\
     poly_extend (poly_ring integer_ring (:1),laurent_field rational_field)
      (poly_extend (integer_ring,laurent_field rational_field)
         (ring_of_int (laurent_field rational_field))
         (\v:1. modular_jq rational_field))
      (\v:1. laurent_qexpand rational_field 2 (modular_jq rational_field))
      ph =
     ring_0 (laurent_field rational_field)
     ==> poly_extend (integer_ring,laurent_field rational_field)
           (ring_of_int (laurent_field rational_field))
           (\v:1. laurent_qexpand rational_field 2
                    (modular_jq rational_field)) (coeff 0 ph) =
         ring_neg (laurent_field rational_field)
          (ring_mul (laurent_field rational_field)
            (ring_mul (laurent_field rational_field)
              (laurent_qexpand rational_field 4 (modular_jq rational_field))
              (modular_jq rational_field))
            (laurent_qtwist rational_field (--(&1))
              (modular_jq rational_field))) /\
         poly_extend (integer_ring,laurent_field rational_field)
           (ring_of_int (laurent_field rational_field))
           (\v:1. laurent_qexpand rational_field 2
                    (modular_jq rational_field)) (coeff 1 ph) =
         ring_add (laurent_field rational_field)
          (ring_add (laurent_field rational_field)
            (ring_mul (laurent_field rational_field)
              (laurent_qexpand rational_field 4 (modular_jq rational_field))
              (modular_jq rational_field))
            (ring_mul (laurent_field rational_field)
              (laurent_qexpand rational_field 4 (modular_jq rational_field))
              (laurent_qtwist rational_field (--(&1))
                (modular_jq rational_field))))
          (ring_mul (laurent_field rational_field)
            (modular_jq rational_field)
            (laurent_qtwist rational_field (--(&1))
              (modular_jq rational_field))) /\
         poly_extend (integer_ring,laurent_field rational_field)
           (ring_of_int (laurent_field rational_field))
           (\v:1. laurent_qexpand rational_field 2
                    (modular_jq rational_field)) (coeff 2 ph) =
         ring_neg (laurent_field rational_field)
          (ring_add (laurent_field rational_field)
            (ring_add (laurent_field rational_field)
              (laurent_qexpand rational_field 4 (modular_jq rational_field))
              (modular_jq rational_field))
            (laurent_qtwist rational_field (--(&1))
              (modular_jq rational_field)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(f:((1->num)->int)->((1->num)->real)#((1->num)->real)->bool)
      (p:(1->num)->(1->num)->int) d.
      coeff d (f o p) = f (coeff d p)`
  ASSUME_TAC THENL [REWRITE_TAC[COEFF; o_THM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ONCE_REWRITE_RULE[GSYM FUN_EQ_COEFF] o
              MATCH_MP PHI2_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`;
    `laurent_qexpand rational_field 4 (modular_jq rational_field)`;
    `modular_jq rational_field`;
    `laurent_qtwist rational_field (--(&1)) (modular_jq rational_field)`]
    POLY_X_SUB_CONST_CUBIC_COEFFS) THEN
  REWRITE_TAC[phi2_jq4_in; phi2_jq_in; PHI2_JQNEG_IN] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* POLY_EXTEND_INT_LAURENT_QEXPAND and MODULAR_JQ_ZPOLY_EQ_0_OF_COEFF        *)
(* (general): evaluation at qexpand n z is qexpand n of evaluation at z;     *)
(* an integer polynomial of degree <= n in j (char 0) whose Laurent          *)
(* coefficients at -n .. 0 vanish is 0.                                      *)
(* ------------------------------------------------------------------------- *)

let POLY_EXTEND_INT_LAURENT_QEXPAND = prove
 (`!(k:A ring) n (z:((1->num)->A)#((1->num)->A)->bool) (p:(1->num)->int).
     field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k) /\
     p IN ring_carrier(poly_ring integer_ring (:1))
     ==> poly_extend (integer_ring,laurent_field k)
           (ring_of_int (laurent_field k)) (\v:1. laurent_qexpand k n z) p =
         laurent_qexpand k n
           (poly_extend (integer_ring,laurent_field k)
              (ring_of_int (laurent_field k)) (\v:1. z) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `laurent_field (k:A ring)`;
    `laurent_field (k:A ring)`; `ring_of_int (laurent_field (k:A ring))`;
    `(:1)`; `\v:1. (z:((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_qexpand (k:A ring) n`; `p:(1->num)->int`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
               RING_HOMOMORPHISM_LAURENT_QEXPAND; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    th]));;

let MODULAR_JQ_ZPOLY_EQ_0_OF_COEFF = prove
 (`!(k:A ring) q n.
        field k /\ ring_char k = 0 /\
        q IN ring_carrier(poly_ring integer_ring (:1)) /\
        poly_deg integer_ring q <= n /\
        (!m. --(&n) <= m /\ m <= &0
             ==> laurent_coeff k m
                   (poly_extend (integer_ring,laurent_field k)
                      (ring_of_int (laurent_field k))
                      (\v. modular_jq k) q) = ring_0 k)
        ==> q = ring_0(poly_ring integer_ring (:1))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `d = poly_deg integer_ring (q:(1->num)->int)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `--(&d):int`) THEN
  ASM_REWRITE_TAC[INT_NEG_LE0; INT_POS; INT_LE_NEG2; INT_OF_NUM_LE] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `laurent_field (k:A ring)`;
                 `ring_of_int (laurent_field (k:A ring))`;
                 `\v:1. modular_jq (k:A ring)`;
                 `q:(1->num)->int`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
    `ring_homomorphism(k:A ring,laurent_field k) (laurent_const k)`)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_SUM; RING_MUL; RING_POW; RING_OF_INT] THEN
  SUBGOAL_THEN
   `ring_sum k (0..d)
      (\j. laurent_coeff (k:A ring) (--(&d))
             (ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k (coeff j q)))
                (ring_pow (laurent_field k) (modular_jq k) j))) =
    ring_sum k (0..d)
      (\j. if j = d then ring_of_int k (coeff d (q:(1->num)->int))
           else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MC_JQ_TERM_COEFF; RING_OF_INT] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]] THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
  MP_TAC(ISPECL [`integer_ring`; `q:(1->num)->int`] POLY_TOP_NONZERO) THEN
  ASM_REWRITE_TAC[INTEGER_RING]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient conversions: phi2_lc_conv computes a low coefficient of       *)
(* a sum, difference or negation of series with known coefficients.          *)
(* ------------------------------------------------------------------------- *)

let phi2_nf_coeff th c =
  let c1,c2 = CONJ_PAIR th in
  let i,b = dest_forall (concl c2) in
  let ant,eq = dest_imp b in
  let a = lhand(rand(rator(lhand eq))) in
  let av = dest_intconst a and cv = dest_intconst c in
  if cv </ av then
    MP (SPEC c c1) (EQT_ELIM(INT_REDUCE_CONV(mk_binop `(<):int->int->bool` c
      a)))
  else
    let ii = mk_small_numeral(Num.int_of_num(cv -/ av)) in
    let th1 = SPEC ii c2 in
    let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
    CONV_RULE(LAND_CONV(LAND_CONV INT_REDUCE_CONV) THENC
              RAND_CONV(RAND_CONV(DEPTH_CONV EL_CONV))) th2;;

let phi2_nf_z th =
  let c2 = snd(CONJ_PAIR th) in
  let _,b = dest_forall (concl c2) in rand(lhand(rand b));;

let phi2_in_base = ref [phi2_jq_in; PHI2_JQNEG_IN; phi2_jq4_in];;

let rec phi2_in tm =
  try find (fun th -> lhand(concl th) = tm) (!phi2_in_base) with Failure _ ->
  let hop = fst(strip_comb tm) in
  let args = snd(strip_comb tm) in
  match fst(dest_const hop) with
    "ring_add" -> MATCH_MP RING_ADD (CONJ (phi2_in (el 1 args)) (phi2_in (el 2
      args)))
  | "ring_mul" -> MATCH_MP RING_MUL (CONJ (phi2_in (el 1 args)) (phi2_in (el 2
    args)))
  | "ring_sub" -> MATCH_MP RING_SUB (CONJ (phi2_in (el 1 args)) (phi2_in (el 2
    args)))
  | "ring_neg" -> MATCH_MP RING_NEG (phi2_in (el 1 args))
  | "ring_of_int" -> ISPECL [hd args; el 1 args] RING_OF_INT
  | "ring_pow" -> MATCH_MP RING_POW (phi2_in (el 1 args))
  | _ -> failwith ("phi2_in: " ^ string_of_term tm);;

let phi2_lq = `laurent_field rational_field`;;

let rec phi2_lc_conv nfs tm =
  let c = rand(rator tm) and t = rand tm in
  let hop,args = strip_comb t in
  let nm = try fst(dest_const hop) with Failure _ -> "" in
  if nm = "ring_add" && hd args = phi2_lq then
    let x = el 1 args and y = el 2 args in
    let th = MP (ISPECL [`rational_field`; x; y; c] LAURENT_COEFF_ADD)
               (end_itlist CONJ [FIELD_RATIONAL_FIELD; phi2_in x; phi2_in y]) in
    (K th THENC BINOP_CONV (phi2_lc_conv nfs)) tm
  else if nm = "ring_neg" && hd args = phi2_lq then
    let x = el 1 args in
    let th = MP (ISPECL [`rational_field`; x; c] LAURENT_COEFF_NEG)
               (CONJ FIELD_RATIONAL_FIELD (phi2_in x)) in
    (K th THENC RAND_CONV (phi2_lc_conv nfs)) tm
  else if nm = "ring_sub" && hd args = phi2_lq then
    (RAND_CONV(REWRITE_CONV[ring_sub]) THENC phi2_lc_conv nfs) tm
  else
    let th = find (fun th -> phi2_nf_z th = t) nfs in
    phi2_nf_coeff th c;;

let phi2_rat_conv =
  REWRITE_CONV[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES;
               RATIONAL_FIELD_OPS] THENC
  REWRITE_CONV[int_of_num_th; int_neg_th] THENC REAL_RAT_REDUCE_CONV;;

let phi2_nfs0 = [PHI2_NF_JQ; PHI2_NF_JQ_NEG; PHI2_NF_JQ4; phi2_nf_ab;
  phi2_nf_ac; phi2_nf_bc;
               phi2_nf_abc; phi2_nf_j2; phi2_nf_j3];;

let PHI2_EVAL_PHI_C = prove
 (`poly_extend (integer_ring,laurent_field rational_field)
     (ring_of_int (laurent_field rational_field))
     (\v:1. modular_jq rational_field) phi_two_c2 =
   ring_sub (laurent_field rational_field)
    (ring_add (laurent_field rational_field)
      (ring_neg (laurent_field rational_field)
        (ring_mul (laurent_field rational_field) (modular_jq rational_field)
          (modular_jq rational_field)))
      (ring_mul (laurent_field rational_field)
        (ring_of_int (laurent_field rational_field) (&1488))
        (modular_jq rational_field)))
    (ring_of_int (laurent_field rational_field) (&162000)) /\
   poly_extend (integer_ring,laurent_field rational_field)
     (ring_of_int (laurent_field rational_field))
     (\v:1. modular_jq rational_field) phi_two_c1 =
   ring_add (laurent_field rational_field)
    (ring_add (laurent_field rational_field)
      (ring_mul (laurent_field rational_field)
        (ring_of_int (laurent_field rational_field) (&1488))
        (ring_mul (laurent_field rational_field) (modular_jq rational_field)
          (modular_jq rational_field)))
      (ring_mul (laurent_field rational_field)
        (ring_of_int (laurent_field rational_field) (&40773375))
        (modular_jq rational_field)))
    (ring_of_int (laurent_field rational_field) (&8748000000)) /\
   poly_extend (integer_ring,laurent_field rational_field)
     (ring_of_int (laurent_field rational_field))
     (\v:1. modular_jq rational_field) phi_two_c0 =
   ring_sub (laurent_field rational_field)
    (ring_add (laurent_field rational_field)
      (ring_sub (laurent_field rational_field)
        (ring_mul (laurent_field rational_field)
          (ring_mul (laurent_field rational_field) (modular_jq rational_field)
            (modular_jq rational_field))
          (modular_jq rational_field))
        (ring_mul (laurent_field rational_field)
          (ring_of_int (laurent_field rational_field) (&162000))
          (ring_mul (laurent_field rational_field) (modular_jq rational_field)
            (modular_jq rational_field))))
      (ring_mul (laurent_field rational_field)
        (ring_of_int (laurent_field rational_field) (&8748000000))
        (modular_jq rational_field)))
    (ring_of_int (laurent_field rational_field) (&157464000000000))`,
  MP_TAC(ISPECL [`integer_ring`; `laurent_field rational_field`; `(:1)`;
    `ring_of_int (laurent_field rational_field)`;
    `\v:1. modular_jq rational_field`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; phi2_jq_in] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_var integer_ring one IN ring_carrier(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[PHI_TWO_C2; PHI_TWO_C1; PHI_TWO_C0] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM(fun hom -> ASSUME_TAC hom THEN
    ASSUM_LIST(fun ths ->
    CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 30
     (map (fun t -> MATCH_MP t hom)
       [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_NEG;
        RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
        RING_HOMOMORPHISM_RING_OF_INT] @
      [RING_ADD; RING_SUB; RING_NEG; RING_MUL; RING_POW; RING_OF_INT] @
      ths)))) THEN
  MP_TAC(ISPECL [`integer_ring`; `laurent_field rational_field`;
    `ring_of_int (laurent_field rational_field)`;
    `\v:1. modular_jq rational_field`; `one`] POLY_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; phi2_jq_in] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_POW_2; phi2_jq_in] THEN
  REWRITE_TAC[MATCH_MP (ISPECL [`laurent_field rational_field`;
    `modular_jq rational_field`] (prove
     (`!r (x:B). x IN ring_carrier r
                ==> ring_pow r x 3 = ring_mul r (ring_mul r x x) x`,
      REPEAT STRIP_TAC THEN RING_TAC))) phi2_jq_in]);;

let PHI2_NF_INT = prove
 (`!c. (!j. j < &0
            ==> laurent_coeff rational_field j
                  (ring_of_int (laurent_field rational_field) c) =
                ring_0 rational_field) /\
       (!i. i < 7
            ==> laurent_coeff rational_field (&0 + &i)
                  (ring_of_int (laurent_field rational_field) c) =
                ring_of_int rational_field
                 (EL i [c; &0; &0; &0; &0; &0; &0]))`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
   (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SIMP_TAC[MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    CONV_TAC(EXPAND_CASES_CONV THENC INT_REDUCE_CONV THENC
             DEPTH_CONV EL_CONV) THEN
    REWRITE_TAC[RING_OF_INT_0]]);;

let phi2_nf_c s = SPEC (mk_intconst (Num.num_of_string s)) PHI2_NF_INT;;

let phi2_int_in s = ISPECL [`laurent_field rational_field`; mk_intconst
  (Num.num_of_string s)] RING_OF_INT;;

let phi2_j2_in = phi2_mul_in phi2_jq_in phi2_jq_in;;

let phi2_cmul s zc nf = phi2_nf_mul (phi2_int_in s) zc (phi2_nf_c s) nf;;

let phi2_nfs1 = phi2_nfs0 @
  [phi2_cmul "1488" phi2_jq_in PHI2_NF_JQ; phi2_cmul "1488" phi2_j2_in
    phi2_nf_j2;
   phi2_cmul "40773375" phi2_jq_in PHI2_NF_JQ; phi2_cmul "162000" phi2_j2_in
     phi2_nf_j2;
   phi2_cmul "8748000000" phi2_jq_in PHI2_NF_JQ;
   phi2_nf_c "162000"; phi2_nf_c "8748000000"; phi2_nf_c "157464000000000"];;

let phi2_nf_abc2 = phi2_nf_mul (phi2_mul_in phi2_jq4_in phi2_jq_in)
  PHI2_JQNEG_IN phi2_nf_ab PHI2_NF_JQ_NEG;;

let phi2_nfs1 = phi2_nfs1 @ [phi2_nf_abc2];;

(* ------------------------------------------------------------------------- *)
(* LAURENT_COEFF_POLY_EXTEND_INT_QEXPAND and POLY_CUBIC_FORM_COEFF           *)
(* (general): coefficient n*m after qexpand n is coefficient m; the          *)
(* coefficients of X^3 + c2 X^2 + c1 X + c0.                                 *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_POLY_EXTEND_INT_QEXPAND = prove
 (`!(k:A ring) n (z:((1->num)->A)#((1->num)->A)->bool) (p:(1->num)->int) m.
     field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k) /\
     p IN ring_carrier(poly_ring integer_ring (:1))
     ==> laurent_coeff k (&n * m)
           (poly_extend (integer_ring,laurent_field k)
              (ring_of_int (laurent_field k))
              (\v:1. laurent_qexpand k n z) p) =
         laurent_coeff k m
           (poly_extend (integer_ring,laurent_field k)
              (ring_of_int (laurent_field k)) (\v:1. z) p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_EXTEND_INT_LAURENT_QEXPAND] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`;
    `poly_extend (integer_ring,laurent_field k)
       (ring_of_int (laurent_field k))
       (\v:1. (z:((1->num)->A)#((1->num)->A)->bool)) p`] LAURENT_QEXPAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`; `laurent_field (k:A ring)`; `(:1)`;
      `ring_of_int (laurent_field (k:A ring))`;
      `\v:1. (z:((1->num)->A)#((1->num)->A)->bool)`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
  ASM_SIMP_TAC[MC_INT_DIV_LMUL; INTEGER_RULE `(&n:int) divides &n * m`]);;

let POLY_CUBIC_FORM_COEFF = prove
 (`!(k:A ring) u0 u1 u2 d.
     u0 IN ring_carrier k /\ u1 IN ring_carrier k /\ u2 IN ring_carrier k
     ==> coeff d
          (ring_add (poly_ring k (:1))
            (ring_add (poly_ring k (:1))
              (ring_add (poly_ring k (:1))
                (ring_pow (poly_ring k (:1)) (poly_var k one) 3)
                (ring_mul (poly_ring k (:1)) (poly_const k u2)
                  (ring_pow (poly_ring k (:1)) (poly_var k one) 2)))
              (ring_mul (poly_ring k (:1)) (poly_const k u1)
                (poly_var k one)))
            (poly_const k u0)) =
         if d = 0 then u0 else if d = 1 then u1 else if d = 2 then u2
         else if d = 3 then ring_1 k else ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (poly_ring (k:A ring) (:1)) = poly_add k`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var (k:A ring) one IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 (k:A ring)`; `3`; `d:num`]
    COEFF_POLY_CONST_MUL_VAR_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `u1:A`; `1`; `d:num`]
    COEFF_POLY_CONST_MUL_VAR_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `u2:A`; `2`; `d:num`]
    COEFF_POLY_CONST_MUL_VAR_POW) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
   (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)) THEN
  ASM_SIMP_TAC[RING_1; RING_POW_1; RING_MUL_LID; RING_POW] THEN
  REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST] THEN
  MAP_EVERY ASM_CASES_TAC [`d = 0`; `d = 1`; `d = 2`; `d = 3`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1]);;

let PHI2_C_HIGH = prove
 (`!d. 3 < d
       ==> coeff d phi_two_c2 = &0 /\ coeff d phi_two_c1 = &0 /\
           coeff d phi_two_c0 = &0`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ring_of_int (poly_ring integer_ring (:1)) n =
        poly_const integer_ring n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)) THEN
    REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c n m. coeff m (ring_mul (poly_ring integer_ring (:1))
                      (poly_const integer_ring c)
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) n)) =
            if m = n then c else &0`
  ASSUME_TAC THENL
   [SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var integer_ring one IN ring_carrier(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c m. coeff m (ring_mul (poly_ring integer_ring (:1))
                      (poly_const integer_ring c)
                      (poly_var integer_ring one)) =
           if m = 1 then c else &0) /\
    (!n m. coeff m (ring_pow (poly_ring integer_ring (:1))
                      (poly_var integer_ring one) n) =
           if m = n then &1 else &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`c:int`; `1`; `m:num`] o
        check (is_forall o concl)) THEN
      ASM_SIMP_TAC[RING_POW_1];
      FIRST_X_ASSUM(MP_TAC o SPECL [`&1:int`; `n:num`; `m:num`] o
        check (is_forall o concl)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
       (ISPECL [`integer_ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)) THEN
      REWRITE_TAC[INTEGER_RING] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_POW]];
    ALL_TAC] THEN
  REWRITE_TAC[PHI_TWO_C2; PHI_TWO_C1; PHI_TWO_C0] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_add (poly_ring integer_ring (:1)) = poly_add integer_ring /\
    ring_sub (poly_ring integer_ring (:1)) = poly_sub integer_ring /\
    ring_neg (poly_ring integer_ring (:1)) = poly_neg integer_ring`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_SUB; COEFF_POLY_NEG;
                  COEFF_POLY_CONST] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE
   `3 < d ==> ~(d = 0) /\ ~(d = 1) /\ ~(d = 2) /\ ~(d = 3)`)) THEN
  ASM_REWRITE_TAC[INTEGER_RING; ring_sub] THEN INT_ARITH_TAC);;

let PHI2_C_IN = prove
 (`phi_two_c2 IN ring_carrier(poly_ring integer_ring (:1)) /\
   phi_two_c1 IN ring_carrier(poly_ring integer_ring (:1)) /\
   phi_two_c0 IN ring_carrier(poly_ring integer_ring (:1))`,
  SUBGOAL_THEN
   `poly_var integer_ring one IN ring_carrier(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[PHI_TWO_C2; PHI_TWO_C1; PHI_TWO_C0] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
          MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_NEG ORELSE
          MATCH_MP_TAC RING_POW) THEN TRY CONJ_TAC) THEN
  ASM_REWRITE_TAC[RING_OF_INT]);;

let PHI2_PHI_TWO_COEFF = prove
 (`!d. coeff d phi_two =
       if d = 0 then phi_two_c0 else if d = 1 then phi_two_c1
       else if d = 2 then phi_two_c2
       else if d = 3 then ring_1 (poly_ring integer_ring (:1))
       else ring_0 (poly_ring integer_ring (:1))`,
  GEN_TAC THEN REWRITE_TAC[PHI_TWO] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC POLY_CUBIC_FORM_COEFF THEN REWRITE_TAC[PHI2_C_IN]);;

(* ------------------------------------------------------------------------- *)
(* PHI2_ONE and PHI2_COEFFS_EQ: X-coefficients 0, 1, 2 of Phi are            *)
(* phi_two_c0, phi_two_c1 and phi_two_c2.                                    *)
(* ------------------------------------------------------------------------- *)

let PHI2_ONE = prove
 (`!(ph:(1->num)->(1->num)->int) i c.
     ph IN ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
     (!a b. 3 < b ==> coeff b (coeff a ph) = &0) /\
     c IN ring_carrier(poly_ring integer_ring (:1)) /\
     (!d. 3 < d ==> coeff d c = &0) /\
     (!mm. --(&3) <= mm /\ mm <= &0
           ==> laurent_coeff rational_field (&2 * mm)
                 (poly_extend (integer_ring,laurent_field rational_field)
                    (ring_of_int (laurent_field rational_field))
                    (\v:1. laurent_qexpand rational_field 2
                             (modular_jq rational_field)) (coeff i ph)) =
               laurent_coeff rational_field mm
                 (poly_extend (integer_ring,laurent_field rational_field)
                    (ring_of_int (laurent_field rational_field))
                    (\v:1. modular_jq rational_field) c))
     ==> coeff i ph = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `coeff i (ph:(1->num)->(1->num)->int) IN
    ring_carrier(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_MESON_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char rational_field = 0` ASSUME_TAC THENL
   [REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring integer_ring (:1)) (coeff i ph) c =
    ring_0 (poly_ring integer_ring (:1))`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
  MP_TAC(ISPECL [`rational_field`;
    `ring_sub (poly_ring integer_ring (:1)) (coeff i ph) c`; `3`]
    MODULAR_JQ_ZPOLY_EQ_0_OF_COEFF) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; RING_SUB] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
      `ring_sub (poly_ring integer_ring (:1)) (coeff i ph) c`; `3`]
      POLY_DEG_LE_COEFF_EQ) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`poly_ring integer_ring (:1)`;
        `coeff i (ph:(1->num)->(1->num)->int)`; `c:(1->num)->int`]
        RING_SUB) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[POLY_RING; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `d:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_sub (poly_ring integer_ring (:1)) = poly_sub
      integer_ring`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[COEFF_POLY_SUB] THEN REWRITE_TAC[ring_sub; INTEGER_RING] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `mm:int` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `laurent_field rational_field`; `(:1)`;
    `ring_of_int (laurent_field rational_field)`;
    `\v:1. modular_jq rational_field`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; phi2_jq_in] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun hom -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB hom] THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[ring_homomorphism] hom))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_sub] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG;
               FIELD_RATIONAL_FIELD] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `mm:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `2`; `modular_jq rational_field`;
    `coeff i (ph:(1->num)->(1->num)->int)`; `mm:int`]
    LAURENT_COEFF_POLY_EXTEND_INT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; phi2_jq_in; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_ADD_RNEG THEN
  MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD]);;

let phi2_lc_top_conv nfs tm =
  let h,args = strip_comb tm in
  if is_const h && fst(dest_const h) = "laurent_coeff" && length args = 3
  then phi2_lc_conv nfs tm else failwith "phi2_lc_top_conv";;

let PHI2_INT_CASES_M3_0 = prove
 (`!mm:int. --(&3) <= mm /\ mm <= &0
            ==> mm = --(&3) \/ mm = --(&2) \/ mm = --(&1) \/ mm = &0`,
  INT_ARITH_TAC);;

let phi2_num_tac =
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o
    MATCH_MP PHI2_INT_CASES_M3_0) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_MUL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV (phi2_lc_top_conv phi2_nfs1)) THEN
  CONV_TAC phi2_rat_conv;;

let PHI2_COEFFS_EQ = prove
 (`!ph:(1->num)->(1->num)->int.
     ph IN ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
     monic (poly_ring integer_ring (:1)) ph /\
     poly_deg (poly_ring integer_ring (:1)) ph = dedekind_psi 2 /\
     poly_extend (poly_ring integer_ring (:1),laurent_field rational_field)
      (poly_extend (integer_ring,laurent_field rational_field)
         (ring_of_int (laurent_field rational_field))
         (\v:1. modular_jq rational_field))
      (\v:1. laurent_qexpand rational_field 2 (modular_jq rational_field))
      ph =
     ring_0 (laurent_field rational_field)
     ==> coeff 0 ph = phi_two_c0 /\ coeff 1 ph = phi_two_c1 /\
         coeff 2 ph = phi_two_c2`,
  GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP PHI2_EVALS th) THEN
                       STRIP_ASSUME_TAC th) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`2`; `ph:(1->num)->(1->num)->int`]
    MODULAR_POLYNOMIAL_DATA_COEFFS_OF_POLY) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`2`;
    `\a b. coeff b (coeff a (ph:(1->num)->(1->num)->int))`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_NATDEGREE_COEFF_LE) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC PHI2_ONE THEN
  ASM_SIMP_TAC[PHI2_C_IN; PHI2_C_HIGH; PHI2_EVAL_PHI_C] THEN
  phi2_num_tac);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_PHI_EQ_PHI_TWO: Phi = phi_two.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_PHI_EQ_PHI_TWO = prove
 (`!ph:(1->num)->(1->num)->int.
     ph IN ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
     monic (poly_ring integer_ring (:1)) ph /\
     poly_deg (poly_ring integer_ring (:1)) ph = dedekind_psi 2 /\
     poly_extend (poly_ring integer_ring (:1),laurent_field rational_field)
      (poly_extend (integer_ring,laurent_field rational_field)
         (ring_of_int (laurent_field rational_field))
         (\v:1. modular_jq rational_field))
      (\v:1. laurent_qexpand rational_field 2 (modular_jq rational_field))
      ph =
     ring_0 (laurent_field rational_field)
     ==> ph = phi_two`,
  GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP PHI2_COEFFS_EQ th) THEN
                       STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN `dedekind_psi 2 = 3` ASSUME_TAC THENL
   [SIMP_TAC[DEDEKIND_PSI_PRIME; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff 3 (ph:(1->num)->(1->num)->int) =
    ring_1 (poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `monic (poly_ring integer_ring (:1))
                   (ph:(1->num)->(1->num)->int)` THEN
    ASM_REWRITE_TAC[monic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. 3 < d ==> coeff d (ph:(1->num)->(1->num)->int) =
                  ring_0 (poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COEFF_ABOVE_DEG THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN REWRITE_TAC[PHI2_PHI_TWO_COEFF] THEN
  X_GEN_TAC `d:num` THEN
  ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `d = 1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `d = 2` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `d = 3` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

prioritize_real();;

the_interface := modcurve_phitwoeq_saved_interface;;
