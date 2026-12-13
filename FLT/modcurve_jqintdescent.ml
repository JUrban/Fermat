(* ========================================================================= *)
(* Integer coefficients descend from j to the polynomial.                    *)
(* MODULAR_JQ_EVAL_INTCOEFFS_DESCENT: if a polynomial P                      *)
(* over Q, evaluated at the q-expansion modular_jq rational_field of j, has  *)
(* integer coefficients (laurent_intcoeffs), then every coefficient of P is  *)
(* an integer: downward induction on the index, since the coefficient of     *)
(* q^-m in j^i is 0 for i < m, 1 for i = m and an integer for i > m          *)
(* (MODULAR_JQ_POW_COEFF_LT, _SELF and _SUBRING of FLT/modcurve_jq.ml). The  *)
(* coefficient of a constant times a Laurent series is a local copy of       *)
(* LAURENT_COEFF_CONST_MUL (FLT/mf_constredgauss.ml, outside this closure).  *)
(* The file needs FLT/modcurve_phigendesc.ml. No new constants.              *)
(* ========================================================================= *)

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
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/modcurve_phigendesc.ml";;

type_invention_error := true;;

let modcurve_jqintdescent_saved_interface = !the_interface;;

prioritize_real();;

let MODULAR_JQ_EVAL_INTCOEFFS_DESCENT =
  let laurent_coeff_const_mul = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
       field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
       ==> laurent_coeff k i
             (ring_mul (laurent_field k) (laurent_const k c) z) =
           ring_mul k c (laurent_coeff k i z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    SUBGOAL_THEN
     `?n. !j:int. j < --(&n) ==> laurent_coeff k j z = ring_0 (k:A ring)`
    (X_CHOOSE_THEN `n:num` (LABEL_TAC "zb")) THENL
     [EXISTS_TAC `num_of_int(abs b)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
    SUBGOAL_THEN
     `!j:int. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
      ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                   `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
          LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
      SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
        (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
          (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
      ANTS_TAC THENL
       [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
         THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  prove
   (`!P. P IN ring_carrier(poly_ring rational_field (:1)) /\
         laurent_intcoeffs
          (poly_extend (rational_field,laurent_field rational_field)
             (laurent_const rational_field) (\v:1. modular_jq rational_field) P)
         ==> !n. ?z:int. coeff n P = ring_of_int rational_field z`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
    MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
    MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `E = poly_extend (rational_field,laurent_field rational_field)
            (laurent_const rational_field) (\v:1. modular_jq rational_field)
            (P:(1->num)->real)` THEN
    ABBREV_TAC `R = {ring_of_int rational_field x | x IN (:int)}` THEN
    SUBGOAL_THEN `(R:real->bool) subring_of rational_field` ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[PRIME_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. coeff n (P:(1->num)->real) IN R`
     (fun th -> X_GEN_TAC `n:num` THEN MP_TAC(SPEC `n:num` th) THEN
                EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
                MESON_TAC[]) THEN
    SUBGOAL_THEN `ring_polynomial rational_field (P:(1->num)->real)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `P IN ring_carrier(poly_ring rational_field (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. coeff i (P:(1->num)->real) IN ring_carrier rational_field`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_polynomial rational_field (P:(1->num)->real)` THEN
      SIMP_TAC[ring_polynomial; ring_powerseries; coeff];
      ALL_TAC] THEN
    ABBREV_TAC `d = poly_deg rational_field (P:(1->num)->real)` THEN
    SUBGOAL_THEN
     `!m. laurent_coeff rational_field (--(&m:int)) E =
          ring_sum rational_field (0..d)
           (\i. ring_mul rational_field (coeff i (P:(1->num)->real))
                  (laurent_coeff rational_field (--(&m:int))
                     (ring_pow (laurent_field rational_field)
                               (modular_jq rational_field) i)))`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "E" THEN
      MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                     `laurent_const rational_field`;
                     `\v:1. modular_jq rational_field`;
                     `P:(1->num)->real`; `d:num`]
        POLY_EXTEND_UNIVARIATE_LE) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[LAURENT_COEFF_SUM; RING_MUL; RING_POW;
                   FIELD_RATIONAL_FIELD] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_SIMP_TAC[laurent_coeff_const_mul; FIELD_RATIONAL_FIELD; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (d:num) < n ==> coeff n (P:(1->num)->real) IN R`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `P:(1->num)->real`; `n:num`]
        COEFF_ABOVE_DEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `!t m. (m:num) + t = d ==> coeff m (P:(1->num)->real) IN R`
    ASSUME_TAC THENL
     [MATCH_MP_TAC num_WF THEN X_GEN_TAC `t:num` THEN BETA_TAC THEN
      DISCH_TAC THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `laurent_coeff rational_field (--(&m:int)) E IN R`
      MP_TAC THENL
       [UNDISCH_TAC `laurent_intcoeffs E` THEN EXPAND_TAC "R" THEN
        REWRITE_TAC[LAURENT_INTCOEFFS; IN_ELIM_THM; IN_UNIV] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sum rational_field (0..d)
         (\i. ring_mul rational_field (coeff i (P:(1->num)->real))
                (laurent_coeff rational_field (--(&m:int))
                   (ring_pow (laurent_field rational_field)
                             (modular_jq rational_field) i))) =
        ring_add rational_field (coeff m P)
         (ring_sum rational_field (0..d)
           (\i. if m < i
                then ring_mul rational_field (coeff i P)
                       (laurent_coeff rational_field (--(&m:int))
                          (ring_pow (laurent_field rational_field)
                                    (modular_jq rational_field) i))
                else ring_0 rational_field))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum rational_field (0..d)
           (\i. ring_add rational_field
                  (if i = m then coeff m (P:(1->num)->real)
                   else ring_0 rational_field)
                  (if m < i
                   then ring_mul rational_field (coeff i P)
                          (laurent_coeff rational_field (--(&m:int))
                             (ring_pow (laurent_field rational_field)
                                       (modular_jq rational_field) i))
                   else ring_0 rational_field))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
          REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
          SUBGOAL_THEN
           `ring_mul rational_field (coeff i (P:(1->num)->real))
              (laurent_coeff rational_field (--(&m:int))
                 (ring_pow (laurent_field rational_field)
                           (modular_jq rational_field) i)) IN
            ring_carrier rational_field` ASSUME_TAC THENL
           [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
            ASM_SIMP_TAC[RING_POW; FIELD_RATIONAL_FIELD];
            ALL_TAC] THEN
          ASM_CASES_TAC `i:num = m` THENL
           [ASM_REWRITE_TAC[LT_REFL] THEN
            ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SELF; FIELD_RATIONAL_FIELD;
                         RING_MUL_RID; RING_ADD_RZERO];
            ALL_TAC] THEN
          ASM_CASES_TAC `(m:num) < i` THEN ASM_REWRITE_TAC[] THENL
           [ASM_SIMP_TAC[RING_ADD_LZERO];
            ALL_TAC] THEN
          SUBGOAL_THEN `--(&m) < --(&i):int` ASSUME_TAC THENL
           [REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
            ALL_TAC] THEN
          ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_LT; FIELD_RATIONAL_FIELD;
                       RING_MUL_RZERO; RING_ADD_LZERO; RING_0];
          W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
            REPEAT COND_CASES_TAC THEN
            ASM_SIMP_TAC[RING_0; RING_MUL; LAURENT_COEFF_IN_CARRIER; RING_POW;
                         FIELD_RATIONAL_FIELD];
            DISCH_THEN SUBST1_TAC] THEN
          REWRITE_TAC[RING_SUM_DELTA] THEN ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN
          COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sum rational_field (0..d)
         (\i. if m < i
              then ring_mul rational_field (coeff i (P:(1->num)->real))
                     (laurent_coeff rational_field (--(&m:int))
                        (ring_pow (laurent_field rational_field)
                                  (modular_jq rational_field) i))
              else ring_0 rational_field) IN R`
      MP_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[IN_SUBRING_0] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `d - i:num`) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
          EXPAND_TAC "R" THEN
          MP_TAC(ISPECL [`rational_field`;
                         `{ring_of_int rational_field x | x IN (:int)}`]
            MODULAR_JQ_POW_COEFF_SUBRING) THEN
          REWRITE_TAC[PRIME_SUBRING; FIELD_RATIONAL_FIELD] THEN
          SIMP_TAC[]];
        ALL_TAC] THEN
      SPEC_TAC(`ring_sum rational_field (0..d)
         (\i. if m < i
              then ring_mul rational_field (coeff i (P:(1->num)->real))
                     (laurent_coeff rational_field (--(&m:int))
                        (ring_pow (laurent_field rational_field)
                                  (modular_jq rational_field) i))
              else ring_0 rational_field)`,`s:real`) THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `coeff m (P:(1->num)->real) =
                    ring_sub rational_field
                      (ring_add rational_field (coeff m P) s) s`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `(s:real) IN ring_carrier rational_field` ASSUME_TAC
        THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
        REWRITE_TAC[ring_sub] THEN
        ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG;
                     RING_ADD_RZERO];
        MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(d:num) < n` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`d - n:num`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

the_interface := modcurve_jqintdescent_saved_interface;;
