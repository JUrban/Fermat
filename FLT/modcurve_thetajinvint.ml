(* ========================================================================= *)
(* Integrality over C[1/J] of Y^(2n) J^(n+1) (J - 1728)^n for Y with         *)
(* Y * theta(J) the q-expansion of a weight 2 cusp form on Gamma0(n), with   *)
(* degree-bounded forms of the                                               *)
(* C[j] integrality of level n modular functions. No new constants.          *)
(* Proof twin: the C[J] version                                              *)
(* ISINTEGRAL_ADJOIN_COEFF_EMB_JQ_OF_MUL_THETAL_EQ_QEXPANSION                *)
(* (FLT/modcurve_thetajint.ml).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

let modcurve_thetajinvint_saved_interface = !the_interface;;

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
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
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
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
needs "FLT/modcurve_thetajint.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* INTEGRAL_ELEMENT_OF_POW: general: if x^e (e >= 1) is integral then x      *)
(* is integral (the converse of INTEGRAL_ELEMENT_POW, ANT/integral.ml).      *)
(* ------------------------------------------------------------------------- *)
let INTEGRAL_ELEMENT_OF_POW = prove
 (`!(r:A ring) (s:B ring) h x e.
        ring_homomorphism(r,s) h /\ ~(e = 0) /\ x IN ring_carrier s /\
        integral_element (r,s) h (ring_pow s x e)
        ==> integral_element (r,s) h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `integral_element (r,s) (h:A->B) (ring_pow s x e)` THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_ALT; RING_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`e * n:num`;
    `\k. if e divides k then (c:num->A)(k DIV e) else ring_0 r`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    REWRITE_TAC[NUMBER_RULE `!e n:num. e divides e * n`] THEN
    ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum s (0..e * n)
      (\k. ring_mul s ((h:A->B)(if e divides k then (c:num->A)(k DIV e)
                               else ring_0 r)) (ring_pow s x k)) =
    ring_sum s (IMAGE (\i. e * i) (0..n))
      (\k. ring_mul s (h(if e divides k then c(k DIV e) else ring_0 r))
                      (ring_pow s x k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[LE_MULT_LCANCEL];
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_IMAGE; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN BETA_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [divides]) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
      UNDISCH_TAC `e * i <= e * (n:num)` THEN ASM_SIMP_TAC[LE_MULT_LCANCEL] THEN
      ASM_MESON_TAC[];
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EQ_MULT_LCANCEL]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM; NUMBER_RULE `!e n:num. e divides e * n`; DIV_MULT;
               RING_POW_POW]);;

(* ------------------------------------------------------------------------- *)
(* INTEGRAL_ELEMENT_INV_OF_GRADED_MONIC: general: in a field, if             *)
(* z = x j^m (j nonzero) is a root of a monic polynomial whose coefficient   *)
(* of z^i is a polynomial in j of degree <= m (d - i) with coefficients in   *)
(* C, then x is integral over the subring generated by 1/j and C.            *)
(* ------------------------------------------------------------------------- *)
let INTEGRAL_ELEMENT_INV_OF_GRADED_MONIC = prove
 (`!(k:A ring) C j x z d m (c:num->num->A).
        field k /\ C SUBSET ring_carrier k /\ j IN ring_carrier k /\
        ~(j = ring_0 k) /\ x IN ring_carrier k /\ (!i n. c i n IN C) /\
        1 <= d /\ z = ring_mul k x (ring_pow k j m) /\
        ring_add k (ring_pow k z d)
          (ring_sum k (0..d - 1)
            (\i. ring_mul k
                   (ring_sum k (0..m * (d - i))
                      (\n. ring_mul k (c i n) (ring_pow k j n)))
                   (ring_pow k z i))) = ring_0 k
        ==> integral_element
              (subring_generated k (ring_inv k j INSERT C),k) I x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `z:A`)) THEN
  SUBGOAL_THEN `ring_inv k (j:A) IN ring_carrier k /\
                ring_mul k j (ring_inv k j) = ring_1 k`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN
    MATCH_MP_TAC RING_MUL_RINV THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SPEC_TAC(`ring_inv k (j:A)`,`u:A`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) INSERT C SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!i n. (c:num->num->A) i n IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `R = ring_carrier(subring_generated k ((u:A) INSERT C))` THEN
  SUBGOAL_THEN `(R:A->bool) subring_of k` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN R /\ !i n. (c:num->num->A) i n IN R`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k ((u:A) INSERT C)`; `k:A ring`;
                 `I:A->A`; `x:A`] INTEGRAL_ELEMENT_ALT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; DISCH_THEN SUBST1_TAC]
  THEN ASM_REWRITE_TAC[I_THM; SUBRING_GENERATED] THEN
  ABBREV_TAC
   `S = \i. ring_sum k (0..m * (d - i))
              (\n. ring_mul k ((c:num->num->A) i n)
                              (ring_pow k u (m * (d - i) - n)))` THEN
  SUBGOAL_THEN `!i. (S:num->A) i IN R` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN GEN_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (S:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`; `\i. if i = d then ring_1 k else (S:num->A) i`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `0..d = (0..d - 1) UNION {d}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG; IN_SING] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; FINITE_SING; DISJOINT; EXTENSION; IN_INTER;
                IN_NUMSEG; IN_SING; NOT_IN_EMPTY] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SING; RING_MUL; RING_POW; RING_1; RING_MUL_LID] THEN
  SUBGOAL_THEN
   `ring_sum k (0..d - 1)
      (\i. ring_mul k (if i = d then ring_1 k else (S:num->A) i)
                      (ring_pow k x i)) =
    ring_sum k (0..d - 1) (\i. ring_mul k (S i) (ring_pow k x i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i:num = d)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[FIELD_MUL_EQ_0]
   `!a b:A. field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
           ~(a = ring_0 k) /\ ring_mul k a b = ring_0 k ==> b = ring_0 k`) THEN
  EXISTS_TAC `ring_pow k (j:A) (m * d)` THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM; RING_ADD; FIELD_POW_EQ_0] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_add"
        with Failure _ -> false)
    then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
  ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_POW; RING_SUM] THEN
  W(fun (asl,w) ->
    let l = lhs w in
    let a = rand(rator l) and b = rand l in
    SUBGOAL_THEN (mk_eq(l,list_mk_comb(`ring_add (k:A ring)`,[b;a])))
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUM];
      ALL_TAC]) THEN
  BINOP_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_POW; GSYM RING_POW_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_POW; MULT_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_POW; RING_MUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  EXPAND_TAC "S" THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL; RING_POW; FINITE_NUMSEG] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; FINITE_NUMSEG]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; FINITE_NUMSEG]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(m:num) * d = n + (m * (d - i) - n) + m * i` SUBST1_TAC THENL
   [SUBGOAL_THEN `(m:num) * (d - i) + m * i = m * d` MP_TAC THENL
     [REWRITE_TAC[GSYM LEFT_ADD_DISTRIB] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (j:A) (m * (d - i) - n))
               (ring_pow k u (m * (d - i) - n)) = ring_1 k`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_POW; RING_POW; RING_POW_POW] THEN
  SUBGOAL_THEN
   `ring_pow k (j:A) n IN ring_carrier k /\
    ring_pow k j (m * (d - i) - n) IN ring_carrier k /\
    ring_pow k j (m * i) IN ring_carrier k /\
    ring_pow k (u:A) (m * (d - i) - n) IN ring_carrier k /\
    ring_pow k (x:A) i IN ring_carrier k /\
    (c:num->num->A) i n IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow k (j:A) n`,`a:A`) THEN
  SPEC_TAC(`ring_pow k (j:A) (m * (d - i) - n)`,`b:A`) THEN
  SPEC_TAC(`ring_pow k (j:A) (m * i)`,`w:A`) THEN
  SPEC_TAC(`ring_pow k (u:A) (m * (d - i) - n)`,`v:A`) THEN
  SPEC_TAC(`ring_pow k (x:A) i`,`y:A`) THEN
  SPEC_TAC(`(c:num->num->A) i n`,`e:A`) THEN
  CONV_TAC(EQT_INTRO o RING_RULE));;

(* ------------------------------------------------------------------------- *)
(* CPRODUCT_SUB_EXPANSION_GRADED: strengthens CPRODUCT_SUB_EXPANSION         *)
(* (FLT/mf_modpoly.ml): the coefficient of x^k in prod_s (x - w_s) is        *)
(* bounded at infinity after multiplying by nome^(m * (CARD S - k)) (not     *)
(* only nome^(m * CARD S)) when each nome^m * w_s is bounded.                *)
(* ------------------------------------------------------------------------- *)
let CPRODUCT_SUB_EXPANSION_GRADED = prove
 (`!m (w:A->complex->complex) S.
        FINITE S /\
        (!s. s IN S
             ==> w s holomorphic_on upper_halfplane /\
                 bounded_at_infinity (\z. nome (&1) z pow m * w s z))
        ==> ?a. a (CARD S) = (\z. Cx(&1)) /\
                (!k. CARD S < k ==> a k = (\z. Cx(&0))) /\
                (!k. a k holomorphic_on upper_halfplane /\
                     bounded_at_infinity
                       (\z. nome (&1) z pow (m * (CARD S - k)) * a k z)) /\
                (!x z. cproduct S (\s. x - w s z) =
                       vsum (0..CARD S) (\k. a k z * x pow k))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `\k:num z:complex. if k = 0 then Cx(&1) else Cx(&0)` THEN
    REWRITE_TAC[CARD_CLAUSES; CPRODUCT_CLAUSES; SUB_0; MULT_CLAUSES] THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; HOLOMORPHIC_ON_CONST;
                BOUNDED_AT_INFINITY_CONST; NUMSEG_SING; VSUM_SING] THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN
    SIMP_TAC[ARITH_RULE `0 < k ==> ~(k = 0)`] THEN
    GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; BOUNDED_AT_INFINITY_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `S:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP ih (CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT1 th))) THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  ABBREV_TAC `n = CARD(S:A->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:num->complex->complex) (SUC n) = (\z. Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\k z. (if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z) -
          w (t:A) z * a k z` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(k = 0) /\ (n:num) < k - 1 /\ n < k` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    X_GEN_TAC `k:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [ASM_CASES_TAC `k = 0` THEN
        ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX];
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_SUB THEN CONJ_TAC THENL
     [ASM_CASES_TAC `k = 0` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; BOUNDED_AT_INFINITY_CONST] THEN
      SUBGOAL_THEN `SUC n - k = n - (k - 1)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(n:num) < k` THENL
     [SUBGOAL_THEN `(a:num->complex->complex) k = (\z. Cx(&0))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; BOUNDED_AT_INFINITY_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN `SUC n - k = SUC(n - k)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[MULT_SUC]] THEN
    SUBGOAL_THEN
     `(\z. nome (&1) z pow (m + m * (n - k)) *
           (w:A->complex->complex) t z * a k z) =
      (\z. (nome (&1) z pow m * w t z) *
           (nome (&1) z pow (m * (n - k)) * a k z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_ADD] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:complex`; `z:complex`] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    MP_TAC(ISPECL [`n:num`; `\k. (a:num->complex->complex) k z`;
                   `(w:A->complex->complex) t z`; `x:complex`]
           VSUM_MUL_LINEAR_FACTOR) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction of SL2(Z) mod N and Gamma(N)-invariant functions: copies        *)
(* of the local lets LFJ_RED, LFJ_CLASS and LFJ_ORBIT of                     *)
(* LEVEL_FRACTION_MONIC_J (FLT/modcurve_levelfraction.ml), promoted.         *)
(* ------------------------------------------------------------------------- *)
let GAMMAN_RED_PROPERTIES = prove
 (`!N (red:mat2->mat2).
     ~(N = 0) /\
     (!A. red A = ring_mat2 (A$1$1 rem &N) (A$1$2 rem &N)
                       (A$2$1 rem &N) (A$2$2 rem &N))
     ==> FINITE (IMAGE red (group_carrier modular_group)) /\
         (!A B M. red A = red B
          ==> red(ring_matrix_mul integer_ring A M) =
              red(ring_matrix_mul integer_ring B M)) /\
         (!A B. A IN group_carrier modular_group /\
          B IN group_carrier modular_group /\ red A = red B
                ==> ring_matrix_mul integer_ring B (mat2_adj A) IN
                    principal_congruence_subgroup N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\(a,b,c,d). ring_mat2 a b c d)
       ({x:int | &0 <= x /\ x < &N} CROSS {x:int | &0 <= x /\ x < &N} CROSS
        {x:int | &0 <= x /\ x < &N} CROSS {x:int | &0 <= x /\ x < &N})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      REPEAT(MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC) THEN
      REWRITE_TAC[FINITE_INT_SEG];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `A:mat2` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`(A:mat2)$1$1 rem &N`; `(A:mat2)$1$2 rem &N`;
                          `(A:mat2)$2$1 rem &N`; `(A:mat2)$2$2 rem &N`] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `!x:int. &0 <= x rem &N /\ x rem &N < &N`
     (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN MP_TAC(SPECL [`x:int`; `&N:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN SIMP_TAC[];
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_MUL_MAT2;
                injectivity "mat2"; INT_REM_EQ] THEN
    INTEGER_TAC;
    REWRITE_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP_ALT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z]; ALL_TAC; ALL_TAC;
      ALL_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `A:mat2` (concl th) || free_in `B:mat2` (concl th)))) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    SPEC_TAC(`B:mat2`,`B:mat2`) THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_MUL_MAT2;
                mat2_adj; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                INTEGER_MATRIX_DET_MAT2;
                injectivity "mat2"; INT_REM_EQ] THEN
    INTEGER_TAC]);;

let GAMMAN_INVARIANT_RED_CLASS = prove
 (`!N (red:mat2->mat2) (h:complex->complex).
     ~(N = 0) /\
     (!A. red A = ring_mat2 (A$1$1 rem &N) (A$1$2 rem &N)
                       (A$2$1 rem &N) (A$2$2 rem &N)) /\
     (!B z. B IN principal_congruence_subgroup N /\ z IN upper_halfplane
      ==> h(fractional_linear B z) = h z)
     ==> !A A' z. A IN group_carrier modular_group /\
         A' IN group_carrier modular_group /\ red A = red A' /\
             z IN upper_halfplane
                  ==> h(fractional_linear A' z) = h(fractional_linear A z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `red:mat2->mat2`] GAMMAN_RED_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring A' (mat2_adj A) IN
      principal_congruence_subgroup N` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring A' (mat2_adj A) IN
      group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMAN_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring A = &1 /\
       ring_matrix_det integer_ring
           (ring_matrix_mul integer_ring A' (mat2_adj A)) = &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `A IN group_carrier modular_group` THEN
    UNDISCH_TAC `ring_matrix_mul integer_ring A' (mat2_adj A) IN
        group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A':mat2) =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring A' (mat2_adj A)) A` SUBST1_TAC THENL
   [ASM_MESON_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                  INTEGER_MATRIX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`ring_matrix_mul integer_ring (A':mat2) (mat2_adj A)`; `A:mat2`;
          `z:complex`]
    FRACTIONAL_LINEAR_MUL_POS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    free_in `h:complex->complex` (concl th) && is_forall (concl th))) THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; INT_LT_01]);;

let GAMMAN_INVARIANT_CPRODUCT_ORBIT = prove
 (`!N (red:mat2->mat2) (rep:mat2->mat2) (h:complex->complex).
     ~(N = 0) /\
     (!A. red A = ring_mat2 (A$1$1 rem &N) (A$1$2 rem &N)
                       (A$2$1 rem &N) (A$2$2 rem &N)) /\
     (!q. q IN IMAGE red (group_carrier modular_group)
      ==> rep q IN group_carrier modular_group /\ red(rep q) = q) /\
     (!B z. B IN principal_congruence_subgroup N /\ z IN upper_halfplane
      ==> h(fractional_linear B z) = h z)
     ==> !A w z. A IN group_carrier modular_group /\ z IN upper_halfplane
                 ==> cproduct (IMAGE red (group_carrier modular_group))
                       (\q. w -
                        h(fractional_linear (rep q) (fractional_linear A z))) =
                     cproduct (IMAGE red (group_carrier modular_group))
                         (\q. w - h(fractional_linear (rep q)
                       z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `red:mat2->mat2`] GAMMAN_RED_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`N:num`; `red:mat2->mat2`; `h:complex->complex`]
    GAMMAN_INVARIANT_RED_CLASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `A IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `Q = IMAGE (red:mat2->mat2) (group_carrier modular_group)` THEN
  TRANS_TAC EQ_TRANS
   `cproduct Q
       ((\q. w -
         (h:complex->complex)(fractional_linear ((rep:mat2->mat2) q) z))
     o
                (\q.
                 (red:mat2->mat2)(ring_matrix_mul integer_ring
                                  ((rep:mat2->mat2) q) A)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(rep:mat2->mat2) q IN group_carrier modular_group /\
        red((rep:mat2->mat2) q) = q`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring ((rep:mat2->mat2) q) A IN
        group_carrier modular_group` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z]; ALL_TAC] THEN
    SUBGOAL_THEN
    `(red:mat2->mat2)(ring_matrix_mul integer_ring ((rep:mat2->mat2) q) A) IN
        Q`
      ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear ((rep:mat2->mat2) q)
        (fractional_linear A z) = fractional_linear
      (ring_matrix_mul integer_ring ((rep:mat2->mat2) q) A) z`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      SUBGOAL_THEN `ring_matrix_det integer_ring ((rep:mat2->mat2) q) =
          &1` ASSUME_TAC THENL
       [UNDISCH_TAC `(rep:mat2->mat2) q IN group_carrier modular_group` THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
        ASM_REWRITE_TAC[INT_LT_01] THEN CONV_TAC INT_REDUCE_CONV];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE
       (\q.
        (red:mat2->mat2)(ring_matrix_mul integer_ring ((rep:mat2->mat2) q) A))
            Q = Q /\
    (!x y. x IN Q /\ y IN Q /\
           red(ring_matrix_mul integer_ring ((rep:mat2->mat2) x) A) =
               red(ring_matrix_mul integer_ring
             ((rep:mat2->mat2) y) A) ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(q ==> p) /\ q ==> p /\ q`) THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL
             [`Q:mat2->bool`; `\q.
              (red:mat2->mat2)(ring_matrix_mul integer_ring
        ((rep:mat2->mat2) q) A)`]
        SURJECTIVE_IFF_INJECTIVE) THEN
      SUBGOAL_THEN `IMAGE
          (\q.
           (red:mat2->mat2)(ring_matrix_mul integer_ring ((rep:mat2->mat2) q)
        A)) Q SUBSET Q`
      ASSUME_TAC THENL
       [EXPAND_TAC "Q" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `ring_matrix_mul integer_ring
            ((rep:mat2->mat2) ((red:mat2->mat2) B)) (A:mat2)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC MAT2_MUL_IN_SL2Z THEN
        ASM_SMT_TAC[IN_IMAGE];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM SET_TAC[];
      MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(red:mat2->mat2)((rep:mat2->mat2) x) =
        red((rep:mat2->mat2) y)` MP_TAC THENL
       [SUBGOAL_THEN
         `!(X:mat2). ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring X A) (mat2_adj A) =
                 X` ASSUME_TAC THENL
         [ASM_MESON_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_RIGHT;
                        INTEGER_MATRIX_MUL_RID];
          ALL_TAC] THEN
        ASM_SMT_TAC[];
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`\q.
          (red:mat2->mat2)(ring_matrix_mul integer_ring ((rep:mat2->mat2) q)
                           A)`;
                 `\q. w -
                     (h:complex->complex)(fractional_linear
                         ((rep:mat2->mat2) q)
                   z)`;
                 `Q:mat2->bool`] CPRODUCT_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* GAMMAN_MODFUN_INTEGRAL_J_GRADED: strengthens GAMMAN_MODFUN_INTEGRAL_J     *)
(* (FLT/mf_jintegral.ml): with one m for all B in SL2(Z), the monic          *)
(* relation of G over C[j] has coefficient of G^i of degree <= m (d - i)     *)
(* in j. Proof: that of LEVEL_FRACTION_MONIC_J with                          *)
(* CPRODUCT_SUB_EXPANSION_GRADED.                                            *)
(* ------------------------------------------------------------------------- *)
let GAMMAN_MODFUN_INTEGRAL_J_GRADED = prove
 (`!N m (h:complex->complex).
     ~(N = 0) /\ h holomorphic_on upper_halfplane /\
     (!B z. B IN principal_congruence_subgroup N /\ z IN upper_halfplane
      ==> h(fractional_linear B z) = h z) /\
     (!A. A IN group_carrier modular_group
          ==> bounded_at_infinity
              (\z. h(fractional_linear A z) * modular_discriminant z pow m))
     ==> ?d (c:num->num->complex).
           1 <= d /\
           !z. z IN upper_halfplane
               ==> h z pow d +
                   vsum (0..d - 1)
                        (\i. vsum (0..m * (d - i))
                         (\k. c i k * klein_j z pow k) *
                             h z pow i) =
                   Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    (ABBREV_TAC `red = \(A:mat2). (ring_mat2 (A$1$1 rem &N) (A$1$2 rem &N)
                                 (A$2$1 rem &N) (A$2$2 rem &N):mat2)` THEN
      SUBGOAL_THEN
       `!A. (red:mat2->mat2) A =
            (ring_mat2 (A$1$1 rem &N) (A$1$2 rem &N) (A$2$1 rem &N)
                 (A$2$2 rem &N):mat2)`
      ASSUME_TAC THENL
       [EXPAND_TAC "red" THEN BETA_TAC THEN REWRITE_TAC[]; ALL_TAC]) THEN
    (ABBREV_TAC `rep = \q. @B. B IN group_carrier modular_group /\
     (red:mat2->mat2) B = q` THEN
      SUBGOAL_THEN
       `!q. q IN IMAGE (red:mat2->mat2) (group_carrier modular_group)
            ==> (rep:mat2->mat2) q IN group_carrier modular_group /\
                red(rep q) = q`
      ASSUME_TAC THENL
       [EXPAND_TAC "rep" THEN BETA_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
        CONV_TAC SELECT_CONV THEN EXISTS_TAC `B:mat2` THEN ASM_REWRITE_TAC[];
        ALL_TAC]) THEN
    (MP_TAC(SPECL [`N:num`; `red:mat2->mat2`] GAMMAN_RED_PROPERTIES) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]
        THEN
      MP_TAC(SPECL [`N:num`; `red:mat2->mat2`; `rep:mat2->mat2`;
                    `h:complex->complex`] GAMMAN_INVARIANT_CPRODUCT_ORBIT) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]
        THEN
      MP_TAC(SPECL [`N:num`; `red:mat2->mat2`; `h:complex->complex`]
        GAMMAN_INVARIANT_RED_CLASS) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC])
        THEN
    (SUBGOAL_THEN
       `!q. q IN IMAGE (red:mat2->mat2) (group_carrier modular_group)
            ==> bounded_at_infinity
                 (\z. nome (&1) z pow m *
                      (h:complex->complex)(fractional_linear
                          ((rep:mat2->mat2) q) z))`
      ASSUME_TAC THENL
     [X_GEN_TAC `q:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\z. nome (&1) z pow m *
             (h:complex->complex)(fractional_linear ((rep:mat2->mat2) q) z)) =
        (\z. (nome (&1) z / modular_discriminant z) pow m *
             (h(fractional_linear (rep q) z) * modular_discriminant z pow m))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_DIV] THEN X_GEN_TAC `z:complex` THEN
        SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
         [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; CONV_TAC
          COMPLEX_FIELD];
        ALL_TAC] THEN
      MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN
      ASM_SIMP_TAC[BOUNDED_AT_INFINITY_POW; ETA_AX;
                   BOUNDED_AT_INFINITY_QNOME_DIV_DELTA];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`m:num`;
                     `\q z.
                         (h:complex->complex)(fractional_linear
                             ((rep:mat2->mat2) q)
                       z)`;
                     `IMAGE (red:mat2->mat2) (group_carrier modular_group)`]
                       CPRODUCT_SUB_EXPANSION_GRADED) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:mat2` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_MOEBIUS_COMPOSE THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(rep:mat2->mat2) q IN
            group_carrier modular_group` MP_TAC THENL
         [ASM_SIMP_TAC[];
          SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01]];
        DISCH_THEN(X_CHOOSE_THEN `e:num->complex->complex`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exp")))))]) THEN
    (SUBGOAL_THEN
       `!k A z. A IN group_carrier modular_group /\ z IN upper_halfplane
                ==> (e:num->complex->complex) k (fractional_linear A z) =
                    e k z`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        ASM_CASES_TAC
        `CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group)) < k` THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL
               [`CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group))`;
                       `\k. (e:num->complex->complex) k (fractional_linear A z)
                           - e k z`]
          COMPLEX_POLYFUN_EQ_0) THEN
        MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
        CONJ_TAC THENL
         [X_GEN_TAC `x:complex` THEN BETA_TAC THEN
          REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
          SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN REWRITE_TAC[COMPLEX_SUB_0] THEN
          USE_THEN "exp" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_SIMP_TAC[];
          DISCH_THEN(MP_TAC o SPEC `k:num`) THEN BETA_TAC THEN
          REWRITE_TAC[IN_NUMSEG; COMPLEX_SUB_0; LE_0] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!k. ?c. !z. z IN upper_halfplane
                    ==> (e:num->complex->complex) k z =
                        vsum
                            (0..m *
                             (CARD(IMAGE (red:mat2->mat2)
                                   (group_carrier modular_group)) - k))
                             (\i. c i * klein_j z pow i)`
      MP_TAC THENL
       [X_GEN_TAC `k:num` THEN
        MATCH_MP_TAC(CONJUNCT1 LEVELONE_HAUPTMODUL_PACKAGE) THEN
        ASM_SIMP_TAC[ETA_AX] THEN
        ABBREV_TAC `p =
            m *
            (CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group)) - k)`
            THEN
        SUBGOAL_THEN
         `(\z. (e:num->complex->complex) k z * modular_discriminant z pow p) =
          (\z. (modular_discriminant z / nome (&1) z) pow p *
               (nome (&1) z pow p * e k z))`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_DIV] THEN X_GEN_TAC `z:complex`
           THEN
          SUBGOAL_THEN `~(nome (&1) z pow p = Cx(&0))` MP_TAC THENL
           [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ];
            CONV_TAC COMPLEX_FIELD];
          ALL_TAC] THEN
        MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN EXPAND_TAC "p" THEN
        ASM_SIMP_TAC[BOUNDED_AT_INFINITY_POW; ETA_AX;
                     BOUNDED_AT_INFINITY_DELTA_DIV_Q];
        REWRITE_TAC[SKOLEM_THM] THEN
        DISCH_THEN(X_CHOOSE_TAC `c:num->num->complex`)]) THEN
    (MAP_EVERY EXISTS_TAC
     [`CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group))`;
                            `c:num->num->complex`] THEN
      SUBGOAL_THEN `(red:mat2->mat2) (ring_matrix_1 integer_ring) IN
          IMAGE red (group_carrier modular_group)` ASSUME_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[MAT2_ID_IN_SL2Z]; ALL_TAC]
         THEN
      SUBGOAL_THEN `0 <
          CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group))`
          ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
        ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `(red:mat2->mat2) (ring_matrix_1 integer_ring)` THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `0 <
        CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group))` THEN
        ARITH_TAC;
        ALL_TAC]) THEN
    (X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "exp" (MP_TAC o SPECL [`(h:complex->complex) z`; `z:complex`])
        THEN
      SUBGOAL_THEN
       `cproduct (IMAGE (red:mat2->mat2) (group_carrier modular_group))
          (\s. (h:complex->complex) z -
           h(fractional_linear ((rep:mat2->mat2) s) z)) =
        Cx(&0)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
        EXISTS_TAC `(red:mat2->mat2) (ring_matrix_1 integer_ring)` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[COMPLEX_SUB_0] THEN
        TRANS_TAC EQ_TRANS
        `(h:complex->complex)(fractional_linear (ring_matrix_1 integer_ring)
                              z)` THEN
        CONJ_TAC THENL [REWRITE_TAC[FRACTIONAL_LINEAR_ID]; ALL_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MAT2_ID_IN_SL2Z];
        ALL_TAC]) THEN
    (SIMP_TAC[VSUM_CLAUSES_RIGHT; LE_0;
               ASSUME `0 <
                   CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group))`]
                   THEN
      REWRITE_TAC[ASSUME `(e:num->complex->complex)
                  (CARD(IMAGE (red:mat2->mat2)
        (group_carrier modular_group))) =
                          (\z. Cx(&1))`; COMPLEX_MUL_LID]) THEN
    (SUBGOAL_THEN
       `vsum
           (0..CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group)) - 1)
             (\k. (e:num->complex->complex) k z * h z pow k) =
        vsum
            (0..CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group)) - 1)
             (\i. vsum
              (0..m *
               (CARD(IMAGE (red:mat2->mat2) (group_carrier modular_group)) -
                i))
                       (\k. c i k * klein_j z pow k) * h z pow i)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[COMPLEX_ADD_SYM]));;

(* ------------------------------------------------------------------------- *)
(* QPERIODIC_VANISHING_DIV_QNOME_BOUNDED: general: a holomorphic function    *)
(* on the upper half plane of period h that vanishes at infinity is          *)
(* O(nome h) at infinity.                                                    *)
(* ------------------------------------------------------------------------- *)
let QPERIODIC_VANISHING_DIV_QNOME_BOUNDED = prove
 (`!h (f:complex->complex).
        &0 < h /\ f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
            (f --> Cx(&0)) at_im_posinfinity
        ==> bounded_at_infinity (\z. f z / nome h z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `f:complex->complex`]
         QEXPANSION_FUNCTION_EXISTS) THEN
  ASM_SIMP_TAC[VANISHING_IMP_BOUNDED_AT_INFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g:complex->complex)(Cx(&0)) = Cx(&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC QFUNCTION_VANISHING_0 THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `f:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = \t. if t = Cx(&0) then complex_derivative g (Cx(&0))
            else ((g:complex->complex) t - g(Cx(&0))) / (t - Cx(&0))` THEN
  SUBGOAL_THEN `(k:complex->complex) holomorphic_on ball(Cx(&0),&1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC POLE_LEMMA THEN
    ASM_SIMP_TAC[INTERIOR_OPEN; OPEN_BALL; CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  ABBREV_TAC `rho = exp(--(&2 * pi / h))` THEN
  SUBGOAL_THEN `&0 < (rho:real) /\ rho < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT; REAL_NEG_LT0] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `bounded(IMAGE (k:complex->complex) (cball(Cx(&0),rho)))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_CBALL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ball(Cx(&0),&1)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `&1:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->complex) z / nome h z = k(nome h z)`
  SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[NOME_NZ] THEN
    ASM_SIMP_TAC[COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_CBALL; GSYM COMPLEX_VEC_0; DIST_0; NORM_NOME] THEN
  EXPAND_TAC "rho" THEN REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  SUBGOAL_THEN `&2 * pi * Im z / h = (&2 * pi / h) * Im z` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_OF_NUM_LT; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* HASSUM_QPARAM_MONIC_JINV_LAURENT_RELATION: strengthens                    *)
(* HASSUM_QPARAM_INTEGRAL_ADJOIN_JQ_OF_MONIC_JINV (modcurve_thetajint.ml):   *)
(* the monic relation over C[j] of G = a / b transfers to the explicit       *)
(* relation of A / B in C((q)) (inner degree bounds r i kept).               *)
(* ------------------------------------------------------------------------- *)
let HASSUM_QPARAM_MONIC_JINV_LAURENT_RELATION = prove
 (`!A B (a:complex->complex) (b:complex->complex) (G:complex->complex) d r
    (c:num->num->complex).
     A IN ring_carrier(laurent_field complex_ring) /\
     B IN ring_carrier(laurent_field complex_ring) /\
     ~(B = ring_0(laurent_field complex_ring)) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m A *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (a z))
               (:int)) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m B *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (b z))
               (:int)) /\
     (!z. z IN upper_halfplane ==> G z * b z = a z) /\ 1 <= d /\
     (!z. z IN upper_halfplane
          ==> G z pow d +
              vsum (0..d - 1)
                (\i. vsum (0..r i) (\k. c i k * klein_j z pow k) * G z pow i) =
              Cx(&0))
     ==> ring_add (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring)
              (ring_mul (laurent_field complex_ring) A
                 (ring_inv (laurent_field complex_ring) B)) d)
           (ring_sum (laurent_field complex_ring) (0..d - 1)
              (\i. ring_mul (laurent_field complex_ring)
                     (ring_sum (laurent_field complex_ring) (0..r i)
                        (\k. ring_mul (laurent_field complex_ring)
                               (laurent_const complex_ring (c i k))
                               (ring_pow (laurent_field complex_ring)
                                  (modular_jq complex_ring) k)))
                     (ring_pow (laurent_field complex_ring)
                        (ring_mul (laurent_field complex_ring) A
                           (ring_inv (laurent_field complex_ring) B)) i))) =
         ring_0 (laurent_field complex_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN DISCH_TAC
      THEN
  SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier(laurent_field
      complex_ring)` ASSUME_TAC THENL
   [SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. laurent_const complex_ring c IN ring_carrier(laurent_field
      complex_ring)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
       SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!i z. z IN upper_halfplane ==> ((\m:int. laurent_coeff
complex_ring m (ring_sum (laurent_field complex_ring) (0..r i) (\k.
ring_mul (laurent_field complex_ring) (laurent_const complex_ring
((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
(modular_jq complex_ring) k))) * nome (&1) (Cx(real_of_int m) * z))
                                    family_sums
                                        ((vsum (0..r i)
                                            (\k. (c:num->num->complex) i k *
                                                klein_j z pow k))))
                                    (:int)`
      ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HASSUM_QPARAM_SUM_LAURENT THEN
    REWRITE_TAC[REAL_LT_01; FINITE_NUMSEG] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `k:num` THEN
        DISCH_TAC THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[RING_POW; REAL_LT_01; HASSUM_QPARAM_LCONST_LAURENT] THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_REWRITE_TAC[REAL_LT_01; HASSUM_JQ_COMPLEX_QPARAM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> ((\m:int. laurent_coeff
complex_ring m (ring_add (laurent_field complex_ring) (ring_pow
(laurent_field complex_ring) A d) (ring_sum (laurent_field complex_ring)
(0..d - 1) (\i. ring_mul (laurent_field complex_ring) (ring_mul
(laurent_field complex_ring) (ring_sum (laurent_field complex_ring)
(0..r i) (\k. ring_mul (laurent_field complex_ring) (laurent_const
complex_ring ((c:num->num->complex) i k)) (ring_pow (laurent_field
complex_ring) (modular_jq complex_ring) k))) (ring_pow (laurent_field
complex_ring) B (d - i))) (ring_pow (laurent_field complex_ring) A i))))
* nome (&1) (Cx(real_of_int m) * z))
                                  family_sums ((a:complex->complex) z pow d +
      vsum (0..d - 1)
          (\i. ((vsum (0..r i) (\k. (c:num->num->complex) i k * klein_j
      z pow k)) * (b:complex->complex) z pow (d - i)) * a z pow i))) (:int)`
      ASSUME_TAC THENL
   [MATCH_MP_TAC HASSUM_QPARAM_ADD_LAURENT THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01];
      ALL_TAC] THEN
    MATCH_MP_TAC HASSUM_QPARAM_SUM_LAURENT THEN
    REWRITE_TAC[REAL_LT_01; FINITE_NUMSEG] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUM]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `i:num` THEN
        DISCH_TAC THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUM; REAL_LT_01] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
      ASM_SIMP_TAC[RING_POW; RING_SUM; REAL_LT_01] THEN
      MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01];
      MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> ((\m:int. laurent_coeff
complex_ring m (ring_add (laurent_field complex_ring) (ring_pow
(laurent_field complex_ring) A d) (ring_sum (laurent_field complex_ring)
(0..d - 1) (\i. ring_mul (laurent_field complex_ring) (ring_mul
(laurent_field complex_ring) (ring_sum (laurent_field complex_ring)
(0..r i) (\k. ring_mul (laurent_field complex_ring) (laurent_const
complex_ring ((c:num->num->complex) i k)) (ring_pow (laurent_field
complex_ring) (modular_jq complex_ring) k))) (ring_pow (laurent_field
complex_ring) B (d - i))) (ring_pow (laurent_field complex_ring) A i))))
* nome (&1) (Cx(real_of_int m) * z)) family_sums (Cx(&0))) (:int)` ASSUME_TAC
THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:complex->complex) z pow d + vsum (0..d - 1) (\i. ((vsum
        (0..r i) (\k. (c:num->num->complex) i k * klein_j z pow k)) *
        (b:complex->complex) z pow (d - i)) * a z pow i) = Cx(&0)` ASSUME_TAC
        THENL
     [UNDISCH_TAC `!z. z IN upper_halfplane ==> (G:complex->complex) z *
         (b:complex->complex) z = (a:complex->complex) z` THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `!z. z IN upper_halfplane
          ==> (G:complex->complex) z pow d + vsum (0..d
          - 1)
              (\i.
               (vsum (0..r i) (\k. (c:num->num->complex) i k * klein_j z pow
          k)) * G z pow i) = Cx(&0)` THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
          DISCH_TAC THEN
      SUBGOAL_THEN `!(x:complex) y p e. e <= d ==> (p * y pow (d - e)) * (x *
          y) pow e = y pow d * (p * x pow e)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o
           REWRITE_RULE[LE_EXISTS]) THEN
        REWRITE_TAC[ADD_SUB2; COMPLEX_POW_ADD; COMPLEX_POW_MUL] THEN CONV_TAC
            COMPLEX_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN `vsum (0..d - 1) (\i. ((vsum (0..r i) (\k.
          (c:num->num->complex) i k * klein_j z pow k)) *
              (b:complex->complex) z
          pow (d - i)) * ((G:complex->complex) z * b z) pow i) = b z pow d *
          vsum (0..d - 1) (\i. (vsum (0..r i) (\k. (c:num->num->complex) i k *
          klein_j z pow k)) * G z pow i)` SUBST1_TAC THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN MATCH_MP_TAC
           VSUM_EQ_NUMSEG THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC
            THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_POW_MUL] THEN
      MATCH_MP_TAC(COMPLEX_RING `!x y s:complex. x + s = Cx(&0) ==> x * y + y
          * s = Cx(&0)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_add (laurent_field complex_ring) (ring_pow
      (laurent_field complex_ring) A d) (ring_sum (laurent_field complex_ring)
      (0..d - 1) (\i. ring_mul (laurent_field complex_ring) (ring_mul
      (laurent_field complex_ring) (ring_sum (laurent_field complex_ring)
      (0..r i) (\k. ring_mul (laurent_field complex_ring) (laurent_const
      complex_ring ((c:num->num->complex) i k)) (ring_pow (laurent_field
      complex_ring) (modular_jq complex_ring) k))) (ring_pow (laurent_field
      complex_ring) B (d - i))) (ring_pow (laurent_field complex_ring) A i))))
      = ring_0 (laurent_field complex_ring)` MP_TAC THENL
   [MATCH_MP_TAC LAURENT_QPARAM_COEFF_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `\z:complex. Cx(&0)`] THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_0; RING_ADD; RING_POW; RING_SUM;
                 HASSUM_QPARAM_CONST_LAURENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (laurent_field complex_ring) B` ASSUME_TAC THENL
      [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ABBREV_TAC `x = ring_mul (laurent_field complex_ring) A (ring_inv
      (laurent_field complex_ring) B)` THEN
  SUBGOAL_THEN `x IN ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `A = ring_mul (laurent_field complex_ring) x B` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV;
       RING_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum (laurent_field complex_ring) (0..d - 1) (\i. ring_mul
      (laurent_field complex_ring) (ring_mul (laurent_field complex_ring)
      (ring_sum (laurent_field complex_ring) (0..r i) (\k. ring_mul
      (laurent_field complex_ring) (laurent_const complex_ring
      ((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
      (modular_jq complex_ring) k))) (ring_pow (laurent_field complex_ring) B
      (d - i))) (ring_pow (laurent_field complex_ring) (ring_mul
      (laurent_field complex_ring) x B) i)) = ring_mul (laurent_field
      complex_ring) (ring_pow (laurent_field complex_ring) B d) (ring_sum
      (laurent_field complex_ring) (0..d - 1) (\i. ring_mul (laurent_field
      complex_ring) (ring_sum (laurent_field complex_ring) (0..r i) (\k.
      ring_mul (laurent_field complex_ring) (laurent_const complex_ring
      ((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
      (modular_jq complex_ring) k))) (ring_pow (laurent_field complex_ring) x
      i)))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_POW; RING_MUL; RING_SUM;
       FINITE_NUMSEG] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?k:num. (d:num) = i + k` (CHOOSE_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM LE_EXISTS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ADD_SUB2; RING_POW_ADD; RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE `!(L:C ring) p bi bk xi. ring_mul L (ring_mul L p
        bk) (ring_mul L xi bi) = ring_mul L (ring_mul L bi bk) (ring_mul L p
        xi)`) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  SUBGOAL_THEN `!s:((1->num)->complex)#((1->num)->complex)->bool. s IN
      ring_carrier (laurent_field complex_ring) ==> ring_add (laurent_field
      complex_ring) (ring_mul (laurent_field complex_ring) (ring_pow
      (laurent_field complex_ring) x d) (ring_pow (laurent_field complex_ring)
      B d)) (ring_mul (laurent_field complex_ring) (ring_pow (laurent_field
      complex_ring) B d) s) = ring_mul (laurent_field complex_ring) (ring_pow
      (laurent_field complex_ring) B d) (ring_add (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) x d) s)` (fun th ->
      ASM_SIMP_TAC[th; RING_SUM]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(RING_RULE `!(L:C ring) a b s. ring_add
       L (ring_mul L a b) (ring_mul L b s) = ring_mul L b (ring_add L a s)`)
       THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_POW_EQ_0; RING_POW; RING_ADD; RING_SUM]
      THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main statement: for a weight 2 cusp form f on Gamma0(n), n <> 0, and  *)
(*Y in C((q)) with                                                           *)
(* Y * theta(J) = the q-expansion F of f, Y^(2n) J^(n+1) (J - 1728)^n is     *)
(* integral over C[1/J]. Proof: its sixth power x satisfies                  *)
(* x J^(2n) = F^(12n) J^6 / Delta^(2n), the q-expansion of the               *)
(* Gamma(n)-invariant Z = (f^6 / Delta)^(2n) j^6 with Z o A Delta^(2n)       *)
(* bounded; the degree-bounded relation of Z over C[j] divides by            *)
(* J^(2nd) into a monic relation of x over C[1/J].                           *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_thetajinvint_saved_interface;;
