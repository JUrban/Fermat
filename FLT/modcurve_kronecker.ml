(* ========================================================================= *)
(* Kronecker's congruence for modular polynomial data of prime level.        *)
(* MODULAR_POLYNOMIAL_DATA_MAP_INT_CAST_EQ_OF_CHAR: for p prime, integer     *)
(* data c, m of a modular polynomial of level p (the hypotheses of           *)
(* MODULAR_POLYNOMIAL_DATA_EVAL_SYMM_OF_PRIME) and any ring r of             *)
(* characteristic p, the image of c in r is the coefficient array of         *)
(* (X - Y^p) (X^p - Y), coefficient a of the outer variable X and b of       *)
(* the inner variable Y. Route: over the field Z/p, Phi(j, j^p) = 0          *)
(* (j(q^p) = j^p in characteristic p) and j is transcendental, so every      *)
(* digit sum of the array c in base p vanishes                               *)
(* (TRANSCENDENTAL_RING_SUM_POW_DIGITS_EQ_0); a symmetric array that         *)
(* vanishes beyond p + 1, has the monic top row and zero digit sums is the   *)
(* Kronecker array (RING_ARRAY_KRONECKER_OF_DIGIT_SUMS); then congruence     *)
(* mod p transfers the identity from Z/p to r (RING_OF_INT_EQ). The file     *)
(* needs FLT/modcurve_jqnsep.ml (POLY_RING_OF_COEFFS; through                *)
(* FLT/modcurve_heckeprime.ml MODULAR_POLYNOMIAL_DATA_COEFF_SWAP).           *)
(* ========================================================================= *)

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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_jqnsep.ml";;
type_invention_error := true;;

let modcurve_kronecker_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: transcendental elements and digit sums.                   *)
(* ------------------------------------------------------------------------- *)

(* For x transcendental over k (through h), a sum of the powers x^i,         *)
(* i <= n, with coefficients h(e i) is zero only if every e i is zero.       *)
let TRANSCENDENTAL_RING_SUM_POW_EQ_0 = prove
 (`!k l (h:A->B) x (e:num->A) n.
     ring_homomorphism(k,l) h /\ transcendental_over (k,l) h x /\
     x IN ring_carrier l /\ (!i. i <= n ==> e i IN ring_carrier k) /\
     ring_sum l (0..n) (\i. ring_mul l (h(e i)) (ring_pow l x i)) =
     ring_0 l
     ==> !i. i <= n ==> e i = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\i. if i <= n then (e:num->A) i else ring_0 k`;
                 `n:num`] POLY_RING_OF_COEFFS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `P = \m:1->num. (\i. if i <= n then (e:num->A) i
                                   else ring_0 k) (m one)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `P:(1->num)->A`]
   (prove
     (`!k l (h:A->B) x p.
         transcendental_over (k,l) h x /\
         p IN ring_carrier(poly_ring k (:1)) /\
         poly_extend (k,l) h (\v. x) p = ring_0 l
         ==> p = ring_0(poly_ring k (:1))`,
      REWRITE_TAC[transcendental_over; algebraic_over] THEN MESON_TAC[]))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\v:1. (x:B)`;
                   `P:(1->num)->A`; `n:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  FIRST_X_ASSUM(SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[POLY_RING; poly_0; poly_const; coeff; COND_ID]);;

(* For x transcendental over k, if sum over a, b <= m of h(e a b) x^b        *)
(* (x^p)^a is zero then every base-p digit sum of e vanishes: for each       *)
(* n the sum of e a (n - p a) over a <= m with p a <= n, n - p a <= m.       *)
let TRANSCENDENTAL_RING_SUM_POW_DIGITS_EQ_0 = prove
 (`!k l (h:A->B) t (e:num->num->A) m p.
     ring_homomorphism(k,l) h /\ transcendental_over (k,l) h t /\
     t IN ring_carrier l /\ (!a b. e a b IN ring_carrier k) /\
     ring_sum l (0..m)
      (\a. ring_mul l (ring_sum l (0..m)
                        (\b. ring_mul l (h(e a b)) (ring_pow l t b)))
                      (ring_pow l (ring_pow l t p) a)) = ring_0 l
     ==> !n. ring_sum k (0..m)
               (\a. if p * a <= n /\ n - p * a <= m then e a (n - p * a)
                    else ring_0 k) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN ring_carrier k ==> (h:A->B) y IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (h:A->B)((e:num->num->A) a b) IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `s = \n. ring_sum k (0..m)
              (\a. if p * a <= n /\ n - p * a <= m
                   then (e:num->num->A) a (n - p * a) else ring_0 k)` THEN
  SUBGOAL_THEN `!n. (s:num->A) n IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "s" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a <= m
        ==> ring_mul l (ring_sum l (0..m)
                         (\b. ring_mul l ((h:A->B)(e a b)) (ring_pow l t b)))
                       (ring_pow l (ring_pow l t p) a) =
            ring_sum l (0..m + p * m)
             (\n. if p * a <= n /\ n - p * a <= m
                  then ring_mul l (h(e a (n - p * a))) (ring_pow l t n)
                  else ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_POW; RING_MUL; FINITE_NUMSEG] THEN
    MP_TAC(ISPECL [`l:B ring`;
     `\n. if p * a <= n /\ n - p * a <= m
          then ring_mul l ((h:A->B)(e a (n - p * a))) (ring_pow l t n)
          else ring_0 l`; `p * a..m + p * a`; `0..m + p * m`]
     RING_SUM_SUPERSET) THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
      SUBGOAL_THEN `(p:num) * a <= p * m` MP_TAC THENL
       [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`(p:num) * a`; `l:B ring`;
     `\n. if p * a <= n /\ n - p * a <= m
          then ring_mul l ((h:A->B)(e a (n - p * a))) (ring_pow l t n)
          else ring_0 l`; `0`; `m:num`] RING_SUM_OFFSET) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `(p:num) * a <= b + p * a`;
                ARITH_RULE `((b:num) + p * a) - p * a = b`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_POW; RING_POW_ADD; GSYM RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l (0..m)
      (\a. ring_mul l (ring_sum l (0..m)
                        (\b. ring_mul l ((h:A->B)(e a b)) (ring_pow l t b)))
                      (ring_pow l (ring_pow l t p) a)) =
    ring_sum l (0..m + p * m)
      (\n. ring_mul l (h((s:num->A) n)) (ring_pow l t n))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum l (0..m) (\a. ring_sum l (0..m + p * m)
             (\n. if p * a <= n /\ n - p * a <= m
                  then ring_mul l ((h:A->B)(e a (n - p * a))) (ring_pow l t n)
                  else ring_0 l))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
    MP_TAC(ISPECL
     [`\a. if p * a <= n /\ n - p * a <= m then (e:num->num->A) a (n - p * a)
          else ring_0 k`; `0..m`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; o_THM] THEN ASM_SIMP_TAC[RING_POW] THEN
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN COND_CASES_TAC THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
                 (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i <= m + p * m ==> (s:num->A) i = ring_0 k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSCENDENTAL_RING_SUM_POW_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `t:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(n:num) <= m + p * m` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN EXPAND_TAC "s" THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(p:num) * a <= p * m` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (is_neg o concl)) THEN
    REPEAT DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

(* For p >= 2 and an array e in a ring that vanishes when an index           *)
(* exceeds p + 1, the digit sum at n = b + p a (b < p) is e a b plus,        *)
(* for a > 0, e (a - 1) (b + p).                                             *)
let RING_ARRAY_DIGIT_SUM_SPLIT = prove
 (`!(k:A ring) (e:num->num->A) m p a b.
     2 <= p /\ p + 1 <= m /\ (!a b. e a b IN ring_carrier k) /\
     (!a b. p + 1 < a \/ p + 1 < b ==> e a b = ring_0 k) /\ b < p
     ==> ring_sum k (0..m)
           (\i. if p * i <= b + p * a /\ (b + p * a) - p * i <= m
                then e i ((b + p * a) - p * i) else ring_0 k) =
         ring_add k (e a b) (if a = 0 then ring_0 k else e (a - 1) (b + p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. x <= y ==> (p:num) * x <= p * y` (LABEL_TAC "mono")
  THENL [REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `c:num` SUBST_ALL_TAC)
   (SPEC `a:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1] THENL
   [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN TRANS_TAC EQ_TRANS
     `ring_sum k (0..m) (\i. if i = 0 then (e:num->num->A) 0 b
                             else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 0` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; LE_0; SUB_0] THENL
       [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "mono" (MP_TAC o SPECL [`1`; `i:num`]) THEN
        ASM_ARITH_TAC];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_ADD_RZERO] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `n = b + p * SUC c` THEN
  SUBGOAL_THEN `p * SUC c <= n /\ n - p * SUC c = b /\
                p * c <= n /\ n - p * c = b + p` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (0..m)
     (\i. ring_add k (if i = SUC c then (e:num->num->A) (SUC c) b
                      else ring_0 k)
                     (if i = c then e c (b + p) else ring_0 k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `i = SUC c` THENL
     [ASM_REWRITE_TAC[ARITH_RULE `~(SUC c = c)`] THEN
      ASM_SIMP_TAC[RING_ADD_RZERO] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i:num = c` THENL
     [ASM_REWRITE_TAC[ARITH_RULE `~(c = SUC c)`] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `SUC c < i \/ i < c` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;
      USE_THEN "mono" (MP_TAC o SPECL [`SUC(SUC c)`; `i:num`]) THEN
      UNDISCH_TAC `b + p * SUC c = n` THEN
      REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
      USE_THEN "mono" (MP_TAC o SPECL [`SUC i`; `c:num`]) THEN
      UNDISCH_TAC `b + p * SUC c = n` THEN
      REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
  BINOP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* A symmetric array e in a ring, p >= 2, that vanishes beyond p + 1,        *)
(* has top row e (p + 1) b = [b = 0] and all digit sums zero, is the         *)
(* coefficient array of (X - Y^p) (X^p - Y): 1 at (p + 1, 0) and             *)
(* (0, p + 1), -1 at (1, 1) and (p, p), 0 elsewhere.                         *)
let RING_ARRAY_KRONECKER_OF_DIGIT_SUMS = prove
 (`!(k:A ring) (e:num->num->A) m p.
     2 <= p /\ p + 1 <= m /\
     (!a b. e a b IN ring_carrier k) /\
     (!a b. e a b = e b a) /\
     (!a b. p + 1 < a ==> e a b = ring_0 k) /\
     (!b. e (p + 1) b = if b = 0 then ring_1 k else ring_0 k) /\
     (!n. ring_sum k (0..m)
            (\a. if p * a <= n /\ n - p * a <= m then e a (n - p * a)
                 else ring_0 k) = ring_0 k)
     ==> !a b. e a b =
               if a = p + 1 /\ b = 0 \/ a = 0 /\ b = p + 1 then ring_1 k
               else if a = 1 /\ b = 1 \/ a = p /\ b = p
               then ring_neg k (ring_1 k) else ring_0 k`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "S") THEN
  FIRST_X_ASSUM(LABEL_TAC "SYM" o check
    (fun th -> concl th = `!a b. (e:num->num->A) a b = e b a`)) THEN
  SUBGOAL_THEN
   `!a b. p + 1 < a \/ p + 1 < b ==> (e:num->num->A) a b = ring_0 k`
  (LABEL_TAC "V") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (e:num->num->A) a (p + 1) = if a = 0 then ring_1 k else ring_0 k`
  (LABEL_TAC "C") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. b < p
          ==> ring_add k ((e:num->num->A) a b)
                (if a = 0 then ring_0 k else e (a - 1) (b + p)) = ring_0 k`
  (LABEL_TAC "D") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e:num->num->A`; `m:num`; `p:num`;
                   `a:num`; `b:num`] RING_ARRAY_DIGIT_SUM_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. 2 <= b /\ b < p ==> (e:num->num->A) a b = ring_0 k`
  (LABEL_TAC "Z1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "D" (MP_TAC o SPECL [`a:num`; `b:num`]) THEN
    REMOVE_THEN "D" (K ALL_TAC) THEN REMOVE_THEN "S" (K ALL_TAC) THEN
    REMOVE_THEN "SYM" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
    SUBGOAL_THEN `(e:num->num->A) (a - 1) (b + p) = ring_0 k` SUBST1_TAC THENL
     [USE_THEN "V" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_ADD_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. 2 <= a /\ a < p ==> (e:num->num->A) a b = ring_0 k`
  (LABEL_TAC "Z2") THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ASSUME `!a b. (e:num->num->A) a b = e b a`] THEN
    USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) 0 0 = ring_0 k` ASSUME_TAC THENL
   [USE_THEN "D" (MP_TAC o SPECL [`0`; `0`]) THEN
    REMOVE_THEN "D" (K ALL_TAC) THEN REMOVE_THEN "S" (K ALL_TAC) THEN
    REMOVE_THEN "SYM" (K ALL_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= (p:num) ==> 0 < p`; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) 0 1 = ring_0 k` ASSUME_TAC THENL
   [USE_THEN "D" (MP_TAC o SPECL [`0`; `1`]) THEN
    REMOVE_THEN "D" (K ALL_TAC) THEN REMOVE_THEN "S" (K ALL_TAC) THEN
    REMOVE_THEN "SYM" (K ALL_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= (p:num) ==> 1 < p`; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) 1 0 = ring_0 k` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ASSUME `!a b. (e:num->num->A) a b = e b a`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) 1 1 = ring_neg k (ring_1 k)` ASSUME_TAC THENL
   [USE_THEN "D" (MP_TAC o SPECL [`1`; `1`]) THEN
    REMOVE_THEN "D" (K ALL_TAC) THEN REMOVE_THEN "S" (K ALL_TAC) THEN
    REMOVE_THEN "SYM" (K ALL_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= (p:num) ==> 1 < p`; ARITH_EQ; SUB_REFL;
                 ARITH_RULE `1 + (p:num) = p + 1`; RING_ADD_EQ_0; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) 0 p = ring_0 k` ASSUME_TAC THENL
   [USE_THEN "D" (MP_TAC o SPECL [`1`; `0`]) THEN
    REMOVE_THEN "D" (K ALL_TAC) THEN REMOVE_THEN "S" (K ALL_TAC) THEN
    REMOVE_THEN "SYM" (K ALL_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= (p:num) ==> 0 < p`; ARITH_EQ; SUB_REFL;
                 ADD_CLAUSES; RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) p 0 = ring_0 k` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ASSUME `!a b. (e:num->num->A) a b = e b a`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) p 1 = ring_0 k` ASSUME_TAC THENL
   [USE_THEN "D" (MP_TAC o SPECL [`p:num`; `1`]) THEN
    REMOVE_THEN "D" (K ALL_TAC) THEN REMOVE_THEN "S" (K ALL_TAC) THEN
    REMOVE_THEN "SYM" (K ALL_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= (p:num) ==> 1 < p`;
                 ARITH_RULE `2 <= (p:num) ==> ~(p = 0)`;
                 ARITH_RULE `2 <= (p:num) ==> ~(p - 1 = 0)`;
                 ARITH_RULE `1 + (p:num) = p + 1`; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) 1 p = ring_0 k` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ASSUME `!a b. (e:num->num->A) a b = e b a`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->num->A) p p = ring_neg k (ring_1 k)` ASSUME_TAC THENL
   [USE_THEN "D" (MP_TAC o SPECL [`p + 1`; `0`]) THEN
    REMOVE_THEN "D" (K ALL_TAC) THEN REMOVE_THEN "S" (K ALL_TAC) THEN
    REMOVE_THEN "SYM" (K ALL_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= (p:num) ==> 0 < p`;
                 ARITH_RULE `~((p:num) + 1 = 0) /\ (p + 1) - 1 = p`;
                 ADD_CLAUSES; RING_ADD_EQ_0; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "SYM" (K ALL_TAC) THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `p + 1 < a \/ p + 1 < b` THENL
   [USE_THEN "V" (fun th -> ASM_SIMP_TAC[th]) THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x <= p + 1
        ==> x = 0 \/ x = 1 \/ (2 <= x /\ x < p) \/ x = p \/ x = p + 1`
  (LABEL_TAC "cls") THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a <= p + 1 /\ b <= p + 1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "cls" (fun th -> MP_TAC(MATCH_MP th (ASSUME `a <= p + 1`))) THEN
  USE_THEN "cls" (fun th -> MP_TAC(MATCH_MP th (ASSUME `b <= p + 1`))) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (fun th -> SUBST_ALL_TAC th ORELSE ASSUME_TAC th)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (fun th -> SUBST_ALL_TAC th ORELSE ASSUME_TAC th)) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Kronecker's congruence.                                                   *)
(* ------------------------------------------------------------------------- *)

(* In characteristic p the relation Phi(j, j(q^p)) = 0 of modular            *)
(* polynomial data of level p reads Phi(j, j^p) = 0.                         *)
let MODULAR_POLYNOMIAL_DATA_RELATION_CHAR = prove
 (`!p (c:num->num->int) m (k:A ring).
     field k /\ prime p /\ ring_char k = p /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field p (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> laurent_zpoly2 k c m (modular_jq k)
           (ring_pow (laurent_field k) (modular_jq k) p) =
         ring_0 (laurent_field k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `p:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; ARITH_EQ; MULT_CLAUSES; LAURENT_QEXPAND_1;
               MODULAR_JQ; MODULAR_JQ_QEXPAND_CHAR]);;

(* For p prime and modular polynomial data                                   *)
(* of level p, the image of Phi in R[X][Y] for a ring R of                   *)
(* characteristic p is (X - Y^p) (X^p - Y), coefficientwise.                 *)
let MODULAR_POLYNOMIAL_DATA_MAP_INT_CAST_EQ_OF_CHAR = prove
 (`!p (c:num->num->int) m (r:A ring).
     prime p /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi p < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field p (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field) /\
     ring_char r = p
     ==> !a b. ring_of_int r (c a b) =
               ring_of_int r (((if a = p + 1 /\ b = 0 then &1 else &0) +
                               (if a = 0 /\ b = p + 1 then &1 else &0)) -
                              ((if a = 1 /\ b = 1 then &1 else &0) +
                               (if a = p /\ b = p then &1 else &0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `K = integer_mod_ring p` THEN
  SUBGOAL_THEN `field (K:int ring) /\ ring_char K = p` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= p /\ dedekind_psi p = p + 1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2; DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `p + 1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi p) b = if b = 0 then &1 else &0` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. ring_of_int (K:int ring) ((c:num->num->int) a b) =
          if a = p + 1 /\ b = 0 \/ a = 0 /\ b = p + 1 then ring_1 K
          else if a = 1 /\ b = 1 \/ a = p /\ b = p
          then ring_neg K (ring_1 K) else ring_0 K`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:int ring`;
                   `\a b. ring_of_int (K:int ring) ((c:num->num->int) a b)`;
                   `m:num`; `p:num`] RING_ARRAY_KRONECKER_OF_DIGIT_SUMS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`p:num`; `c:num->num->int`; `m:num`]
        MODULAR_POLYNOMIAL_DATA_COEFF_SWAP) THEN
      ASM_SIMP_TAC[ARITH_RULE `2 <= (p:num) ==> 1 < p`];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(c:num->num->int) a b = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o
          CONV_RULE(ONCE_DEPTH_CONV(REWR_CONV(ASSUME
            `dedekind_psi p = p + 1`))) o
          ASSUME o check (fun t -> t =
           `!a b. dedekind_psi p < a ==> (c:num->num->int) a b = &0`) o
          concl) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0]];
      UNDISCH_TAC
       `!b. (c:num->num->int) (dedekind_psi p) b =
            if b = 0 then &1 else &0` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN GEN_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_OF_NUM_1];
      MP_TAC(ISPECL [`K:int ring`; `laurent_field (K:int ring)`;
                     `laurent_const (K:int ring)`; `modular_jq (K:int ring)`;
                     `\a b. ring_of_int (K:int ring) ((c:num->num->int) a b)`;
                     `m:num`; `p:num`]
        TRANSCENDENTAL_RING_SUM_POW_DIGITS_EQ_0) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ_TRANSCENDENTAL; MODULAR_JQ;
                   RING_OF_INT] THEN
      MP_TAC(ISPECL [`p:num`; `c:num->num->int`; `m:num`; `K:int ring`]
        MODULAR_POLYNOMIAL_DATA_RELATION_CHAR) THEN
      ASM_REWRITE_TAC[LAURENT_ZPOLY2]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. ring_of_int (K:int ring) ((c:num->num->int) a b) =
          ring_of_int (K:int ring) (((if a = p + 1 /\ b = 0 then &1 else &0) +
                          (if a = 0 /\ b = p + 1 then &1 else &0)) -
                         ((if a = 1 /\ b = 1 then &1 else &0) +
                          (if a = p /\ b = p then &1 else &0)))`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC) THEN
    CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
    REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_OF_NUM; RING_OF_NUM_1;
                RING_OF_NUM_0];
    ASM_REWRITE_TAC[RING_OF_INT_EQ]]);;

the_interface := modcurve_kronecker_saved_interface;;
