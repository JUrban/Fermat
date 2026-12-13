(* ========================================================================= *)
(* At a supersingular place of X_0(N) in characteristic q, an element        *)
(* g with g - g^(q^2) a uniformiser there and at the Frobenius image         *)
(* place. No new constants. The file                                         *)
(* needs FLT/modcurve_ssuniformiser.ml and FLT/modcurve_frobssplaces.ml.     *)
(* ========================================================================= *)

let modcurve_sssubpow_saved_interface = !the_interface;;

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
needs "Algebra/nullstellensatz.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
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
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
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
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_ssuniformiser.ml";;
needs "FLT/modcurve_frobssplaces.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* CURVE_ORD_SUB_POW_EQ_ONE: general: at a place where t has order 1,        *)
(* t - t^m has order 1 for every m > 1, since t - t^m = t (1 - t^(m-1))      *)
(* and 1 - t^(m-1) has order 0 (CURVE_ORD_ADD_STRICT).                       *)
(* ------------------------------------------------------------------------- *)
let CURVE_ORD_SUB_POW_EQ_ONE = prove
 (`!k l (h:A->B) w t m.
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ 1 < m
        ==> curve_ord l w (ring_sub l t (ring_pow l t m)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(t = ring_0(l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `p = ring_pow l (t:B) (m - 1)` THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (p:B) = &(m - 1)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `m - 1`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (t:B) m = ring_mul l t p` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN
    SUBGOAL_THEN `m = SUC(m - 1)` (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [UNDISCH_TAC `1 < m` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l t (ring_mul l t p) =
    ring_mul l (t:B) (ring_add l (ring_1 l) (ring_neg l p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:B ring) x (ring_mul r x y) =
      ring_mul r x (ring_add r (ring_1 r) (ring_neg r y))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = ring_0(l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (p:B) = &(m - 1)` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `1 < m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord l w (ring_1 l:B) = &0 /\
    curve_ord l w (ring_neg l (p:B)) = &(m - 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CURVE_ORD_1; CURVE_ORD_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord l w (ring_add l (ring_1 l) (ring_neg l (p:B))) = &0 /\
    ~(ring_add l (ring_1 l) (ring_neg l p) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_1 l:B`; `ring_neg l (p:B)`] CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_1; RING_NEG; RING_NEG_EQ_0; FIELD_NONTRIVIAL] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LT] THEN UNDISCH_TAC `1 < m` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `curve_ord l w (p:B) = &(m - 1)` THEN
    SUBGOAL_THEN `p = ring_1(l:B ring)` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_add l (ring_1 l) (ring_neg l p) = ring_0(l:B ring)` THEN
      ASM_SIMP_TAC[GSYM ring_sub; RING_SUB_EQ_0; RING_1] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `1 < m` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `ring_add l (ring_1 l) (ring_neg l (p:B))`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_ADD; RING_1; RING_NEG; INT_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: for a supersingular place w of x0_function_field k N  *)
(*(k algebraically                                                           *)
(* closed of characteristic q, q not dividing N) there is g with             *)
(* coefficients fixed by the q-th power, integral at the affine places,      *)
(* with g - g^(q^2) of order 1 at w and at its arithmetic Frobenius image:   *)
(* g is the uniformiser of                                                   *)
(* EXISTS_COEFF_POW_EQ_AND_ORD_EQ_ONE_OF_MEM_SS_PLACES                       *)
(* (FLT/modcurve_ssuniformiser.ml) and CURVE_ORD_SUB_POW_EQ_ONE applies.     *)
(* ------------------------------------------------------------------------- *)
let EXISTS_COEFF_POW_EQ_AND_ORD_SUB_POW_SQ_EQ_ONE_OF_MEM_SS_PLACES = prove
 (`!q N (k:A ring) w.
        prime q /\ ~(N = 0) /\ ~(q divides N) /\ field k /\
        ring_char k = q /\ algebraically_closed_field k /\
        curve_place (k,x0_function_field k N) (laurent_const k) w /\
        w IN ss_places q N k
        ==> ?g. g IN ring_carrier(x0_function_field k N) /\
                (!n:int. ring_pow k (laurent_coeff k n g) q =
                         laurent_coeff k n g) /\
                (!u. curve_place (k,x0_function_field k N)
                       (laurent_const k) u /\
                     is_affine_geom_place k N u
                     ==> g IN u) /\
                curve_ord (x0_function_field k N) w
                  (ring_sub (x0_function_field k N) g
                     (ring_pow (x0_function_field k N) g (q EXP 2))) = &1 /\
                curve_ord (x0_function_field k N)
                  (IMAGE (FST(arith_frob_c k q N)) w)
                  (ring_sub (x0_function_field k N) g
                     (ring_pow (x0_function_field k N) g (q EXP 2))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `N:num`; `k:A ring`;
                `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    EXISTS_COEFF_POW_EQ_AND_ORD_EQ_ONE_OF_MEM_SS_PLACES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:((1->num)->A)#((1->num)->A)->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `1 < (q:num) EXP 2` ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[EXP_2] THEN
    MP_TAC(SPECL [`2`; `q:num`; `1`; `q:num`] LE_MULT2) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,x0_function_field k N) (laurent_const (k:A ring))
      (IMAGE (FST(arith_frob_c k q N)) w)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`;
                  `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      ARITH_FROB_C_SMUL_MEM_SS_PLACES) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    SIMP_TAC[SS_PLACES; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CURVE_ORD_SUB_POW_EQ_ONE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := modcurve_sssubpow_saved_interface;;
