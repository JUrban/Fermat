(* ========================================================================= *)
(* Reduction mod a valuation of the level-N modular function field: every f  *)
(* in the field generated over l by the constants, j(q) and j(q^N) lies in   *)
(* the localized modular ring or has its inverse there, under the monic      *)
(* modular relation and the degree hypothesis over the residue field         *)
(* k. Proof: f = r/s with r, s in the modular ring; r = a r',                *)
(* s = b s' with a, b in the valuation ring and r', s' outside the kernel    *)
(* of the reduction; then a/b or b/a lies in the valuation ring.             *)
(*                                                                           *)
(* No new definitions, overloads or infixes; no numeral priority is pinned.  *)
(* The seven lemmas before the main theorem are top-level copies of the      *)
(* local lemmas of MEM_MODULAR_LOCALIZED_OF_EVAL2_MONIC                      *)
(* (FLT/modcurve_charpredval.ml); the proof of the main theorem follows the  *)
(* final proof of that theorem.                                              *)
(* ========================================================================= *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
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
needs "FLT/modcurve_charpredval.ml";;

(* A monic relation of degree n in Y with lower coefficients from the        *)
(* integers gives Y^n as a sum of lower monomials.                           *)
let LAURENT_ZPOLY2_MONIC_POW_EQ_SUM = prove
 (`!(l:B ring) (c:num->num->int) m n X Y.
     field l /\ X IN ring_carrier(laurent_field l) /\
     Y IN ring_carrier(laurent_field l) /\ n <= m /\
     (!b. c n b = if b = 0 then &1 else &0) /\
     (!a b. n < a ==> c a b = &0) /\
     laurent_zpoly2 l c m X Y = ring_0 (laurent_field l)
     ==> ring_pow (laurent_field l) Y n =
         ring_sum (laurent_field l) {q:num#num | FST q <= m /\ SND q < n}
          (\q. ring_mul (laurent_field l)
                (laurent_const l (ring_of_int l (--(c (SND q) (FST q)))))
                (ring_mul (laurent_field l) (ring_pow (laurent_field l) X (FST
                    q))
                   (ring_pow (laurent_field l) Y (SND q))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_ZPOLY2] THEN
  ASM_CASES_TAC `field(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (CONJUNCT1 th)]) THEN
  DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `L = laurent_field (l:B ring)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum (L:(((1->num)->B)#((1->num)->B)->bool)ring) (0..m)
     (\a. ring_mul L (ring_sum L (0..m)
            (\b. ring_mul L (ring_of_int L ((c:num->num->int) a b))
                   (ring_pow L (X:((1->num)->B)#((1->num)->B)->bool) b)))
          (ring_pow L (Y:((1->num)->B)#((1->num)->B)->bool) a)) =
    ring_add L (ring_pow L Y n)
     (ring_sum L {a | a < n}
       (\a. ring_mul L (ring_sum L (0..m)
              (\b. ring_mul L (ring_of_int L (c a b)) (ring_pow L X b)))
            (ring_pow L Y a)))`
  (fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o check (fun th ->
     is_eq(concl th) && (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
     "ring_sum" with Failure _ -> false)))) THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (L:(((1->num)->B)#((1->num)->B)->bool)ring) (n INSERT {a | a <
         n})
       (\a. ring_mul L (ring_sum L (0..m)
              (\b. ring_mul L (ring_of_int L ((c:num->num->int) a b))
                     (ring_pow L (X:((1->num)->B)#((1->num)->B)->bool) b)))
            (ring_pow L (Y:((1->num)->B)#((1->num)->B)->bool) a))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM; IN_NUMSEG] THEN
        UNDISCH_TAC `n:num <= m` THEN ARITH_TAC;
        X_GEN_TAC `a:num` THEN
        REWRITE_TAC[IN_INSERT; IN_ELIM_THM; IN_NUMSEG] THEN STRIP_TAC THEN
        SUBGOAL_THEN `n < a:num` ASSUME_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_POW; RING_SUM_0] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]
          THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `ring_sum (L:(((1->num)->B)#((1->num)->B)->bool)ring) (0..m)
          (\b. ring_mul L (ring_of_int L ((c:num->num->int) n b))
                 (ring_pow L (X:((1->num)->B)#((1->num)->B)->bool) b)) = ring_1
                     L`
      MP_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum (L:(((1->num)->B)#((1->num)->B)->bool)ring) (0..m)
            (\b. if b = 0 then ring_1 L else ring_0 L)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[ring_pow; RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID;
                       RING_MUL_LZERO; RING_POW; RING_1];
          REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0; RING_POW; RING_SUM] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ring_neg
      (L:(((1->num)->B)#((1->num)->B)->bool)ring)`) THEN
  ASM_SIMP_TAC[RING_NEG_NEG; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_NEG; GSYM RING_MUL_LNEG; GSYM RING_OF_INT_NEG;
               GSYM RING_SUM_RMUL; FINITE_NUMSEG; FINITE_NUMSEG_LT; RING_MUL;
               RING_SUM; RING_POW; RING_OF_INT; GSYM RING_MUL_ASSOC; RING_NEG]
                   THEN
  SUBGOAL_THEN
   `!a. ring_neg (L:(((1->num)->B)#((1->num)->B)->bool)ring) (ring_sum L (0..m)
      (\b. ring_mul L (ring_of_int L ((c:num->num->int) a b))
        (ring_mul L (ring_pow L (X:((1->num)->B)#((1->num)->B)->bool) b)
                    (ring_pow L (Y:((1->num)->B)#((1->num)->B)->bool) a)))) =
    ring_sum L (0..m) (\b. ring_mul L (ring_of_int L (--(c a b)))
        (ring_mul L (ring_pow L X b) (ring_pow L Y a)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_INT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_LNEG; RING_OF_INT_NEG; RING_MUL; RING_POW;
                 RING_OF_INT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_NUMSEG;
                IN_ELIM_THM; LE_0; FST; SND];
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]]);;

(* The modular ring is spanned over v by the monomials j^a j(q^N)^b with     *)
(* b < psi(N).                                                               *)
let MODULAR_RING_MONOMIAL_SPAN = prove
 (`!(l:B ring) v N (c:num->num->int) m r.
     field l /\ v subring_of l /\ ~(N = 0) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 l c m (modular_jq l) (laurent_qexpand l N (modular_jq l)) =
     ring_0 (laurent_field l) /\
     r IN modular_ring l v N
     ==> ?s e. FINITE s /\ s SUBSET {q:num#num | SND q < dedekind_psi N} /\
               (!q. e q IN v) /\
               r = ring_sum (laurent_field l) s (\q. ring_mul (laurent_field l)
                     (laurent_const l (e q))
                     (ring_mul (laurent_field l)
                       (ring_pow (laurent_field l) (modular_jq l) (FST q))
                       (ring_pow (laurent_field l)
                          (laurent_qexpand l N (modular_jq l)) (SND q))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_psi N <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `!b. (c:num->num->int) (dedekind_psi N) b =
                     if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    UNDISCH_TAC `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0` THEN
    DISCH_THEN(MP_TAC o SPECL [`dedekind_psi N`; `0`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (l:B ring) IN ring_carrier(laurent_field l) /\
    laurent_qexpand l N (modular_jq l) IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `l:B ring` MODULAR_JQ_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `N:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (l:B ring)`; `subring_generated (l:B ring) v`;
    `laurent_const (l:B ring)`; `modular_jq (l:B ring)`;
    `laurent_qexpand (l:B ring) N (modular_jq l)`; `dedekind_psi N`;
    `\q:num#num. ring_of_int (l:B ring) (--((c:num->num->int) (SND q) (FST
        q)))`;
    `{q:num#num | FST q <= m /\ SND q < dedekind_psi N}`;
    `r:((1->num)->B)#((1->num)->B)->bool`]
    SUBRING_GENERATED_MONOMIAL_SPAN) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(0..m) CROSS (0..dedekind_psi N)` THEN
      SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; SUBSET; FORALL_PAIR_THM; LE_0;
                  IN_CROSS; IN_ELIM_THM; IN_NUMSEG; FST; SND] THEN ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`subring_generated (l:B ring) v`;
        `--((c:num->num->int) (SND(q:num#num)) (FST q))`] RING_OF_INT) THEN
      ASM_SIMP_TAC[RING_OF_INT_SUBRING_GENERATED;
                   CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_ZPOLY2_MONIC_POW_EQ_SUM THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    UNDISCH_TAC `(r:((1->num)->B)#((1->num)->B)->bool) IN modular_ring l v N`
        THEN
    REWRITE_TAC[MODULAR_RING];
    REWRITE_TAC[]]);;

(* The powers of j(q) are linearly independent over the constants.           *)
let MODULAR_JQ_POWERS_INDEPENDENT = prove
 (`!(k:C ring) u (g:num->C).
     field k /\ FINITE u /\ (!a. g a IN ring_carrier k) /\
     ring_sum (laurent_field k) u
       (\a. ring_mul (laurent_field k) (laurent_const k (g a))
              (ring_pow (laurent_field k) (modular_jq k) a)) =
     ring_0 (laurent_field k)
     ==> !a. a IN u ==> g a = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[num_FINITE] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "FINITE" with Failure _ -> false)) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(ISPECL [`k:C ring`; `\a. if a IN u then (g:num->C) a else ring_0 k`;
                 `n:num`] MODULAR_JQ_SUM_POW_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_sum"
         with Failure _ -> false))) THEN
    TRANS_TAC EQ_TRANS `ring_sum (laurent_field k) u (\a. ring_mul
        (laurent_field k)
       (laurent_const k (if a IN u then (g:num->C) a else ring_0 k))
       (ring_pow (laurent_field k) (modular_jq k) a))` THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]] THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SIMP_TAC[ring_homomorphism] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_POW THEN
    MP_TAC(ISPEC `k:C ring` MODULAR_JQ_TRANSCENDENTAL) THEN
    ASM_SIMP_TAC[transcendental_over];
    DISCH_TAC THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num`) THEN ASM_SIMP_TAC[]]);;

(* j(q) and j(q^N) are Laurent series.                                       *)
let MODULAR_JQ_QEXPAND_CARRIER = prove
 (`!(z:A ring) N.
     field z /\ ~(N = 0)
     ==> modular_jq z IN ring_carrier(laurent_field z) /\
         laurent_qexpand z N (modular_jq z) IN ring_carrier(laurent_field z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `z:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`z:A ring`; `N:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

(* A v-combination of the spanning monomials with zero reduction has         *)
(* coefficients in the kernel of the reduction.                              *)
let MODULAR_MONOMIALS_REDUCED_INDEPENDENT = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N (s:num#num->bool) (e:num#num->B).
     field l /\ field k /\ v subring_of l /\
     ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0) /\
     extension_degree
      (subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq k}),
       subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         {modular_jq k, laurent_qexpand k N (modular_jq k)})) I =
     dedekind_psi N /\
     FINITE s /\ s SUBSET {q | SND q < dedekind_psi N} /\ (!q. e q IN v) /\
     laurent_coeffmap (l,k) red
      (ring_sum (laurent_field l) s (\q. ring_mul (laurent_field l)
        (laurent_const l (e q))
        (ring_mul (laurent_field l)
          (ring_pow (laurent_field l) (modular_jq l) (FST q))
          (ring_pow (laurent_field l) (laurent_qexpand l N (modular_jq l))
                    (SND q))))) =
     ring_0 (laurent_field k)
     ==> !q. q IN s ==> red (e q) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`] MODULAR_JQ_QEXPAND_CARRIER) THEN
  MP_TAC(ISPECL [`k:C ring`; `N:num`] MODULAR_JQ_QEXPAND_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_ring (l:B ring) v N subring_of laurent_field l /\
    modular_ring l v N SUBSET laurent_integral_coeffs l v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `modular_ring (l:B ring) v N`]
    LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!q. laurent_const (l:B ring) ((e:num#num->B) q) IN modular_ring l v N) /\
    modular_jq l IN modular_ring l v N /\
    laurent_qexpand l N (modular_jq l) IN modular_ring l v N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT; IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL
     [ALL_TAC; DISJ1_TAC THEN ASM_SMT_TAC[]]) THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN modular_ring (l:B ring) v N /\ b IN modular_ring l v N
          ==> laurent_coeffmap (l,k) (red:B->C) (ring_mul (laurent_field l) a b)
              =
              ring_mul (laurent_field k) (laurent_coeffmap (l,k) red a)
                (laurent_coeffmap (l,k) red b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (laurent_field (l:B ring)) (modular_ring l v N)`;
      `laurent_field (k:C ring)`; `laurent_coeffmap (l,k) (red:B->C)`]
     RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a n. a IN modular_ring (l:B ring) v N
          ==> laurent_coeffmap (l,k) (red:B->C) (ring_pow (laurent_field l) a n)
              =
              ring_pow (laurent_field k) (laurent_coeffmap (l,k) red a) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (laurent_field (l:B ring)) (modular_ring l v N)`;
      `laurent_field (k:C ring)`; `laurent_coeffmap (l,k) (red:B->C)`]
     RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    LAURENT_COEFFMAP_INTEGRAL_CONST) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`laurent_field (l:B ring)`; `laurent_field (k:C ring)`;
                 `laurent_coeffmap (l,k) (red:B->C)`;
                 `modular_ring (l:B ring) v N`; `s:num#num->bool`;
                 `\q. ring_mul (laurent_field l)
                   (laurent_const l ((e:num#num->B) q))
                   (ring_mul (laurent_field l)
                     (ring_pow (laurent_field l) (modular_jq (l:B ring)) (FST
                         q))
                     (ring_pow (laurent_field l)
                       (laurent_qexpand l N (modular_jq l)) (SND q)))`]
    RING_HOMOMORPHISM_SUBRING_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:C ring`; `laurent_field (k:C ring)`; `laurent_const (k:C
      ring)`;
                 `modular_jq (k:C ring)`;
                 `laurent_qexpand (k:C ring) N (modular_jq k)`;
                 `dedekind_psi N`; `s:num#num->bool`;
                 `\q:num#num. (red:B->C) ((e:num#num->B) q)`]
    MONOMIALS_INDEPENDENT_OF_EXTENSION_DEGREE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
  [ALL_TAC;
   DISCH_THEN(MP_TAC o SPEC `q:num#num`) THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD];
    ASM_SIMP_TAC[LAURENT_CONST];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
    MODULAR_JQ_POWERS_INDEPENDENT THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ARITH_RULE `0 < n ==> ~(n = 0)`) THEN
    ASM_SIMP_TAC[DEDEKIND_PSI_POS];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `p:num#num` THEN
    UNDISCH_TAC `ring_homomorphism(subring_generated l v,k) (red:B->C)` THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
                 SUBSET; FORALL_IN_IMAGE];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `ring_0(laurent_field(k:C ring))` (concl th))) THEN
    MATCH_MP_TAC(MESON[] `!x y z:A. x = y ==> x = z ==> y = z`) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num#num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]]);;

(* A nonzero element of the modular ring is a constant from v times an       *)
(* element outside the kernel of the reduction.                              *)
let MODULAR_RING_CONTENT_FACTOR = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N (c:num->num->int) m
    (r:((1->num)->B)#((1->num)->B)->bool).
     valuation_subring l v /\ field k /\
     ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 l c m (modular_jq l) (laurent_qexpand l N (modular_jq l)) =
     ring_0 (laurent_field l) /\
     extension_degree
      (subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq k}),
       subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         {modular_jq k, laurent_qexpand k N (modular_jq k)})) I =
     dedekind_psi N /\
     r IN modular_ring l v N /\ ~(r = ring_0 (laurent_field l))
     ==> ?a r'. a IN v /\ r' IN modular_ring l v N /\
                ~(laurent_coeffmap (l,k) red r' = ring_0 (laurent_field k)) /\
                r = ring_mul (laurent_field l) (laurent_const l a) r'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `N:num`; `c:num->num->int`;
                 `m:num`; `r:((1->num)->B)#((1->num)->B)->bool`]
                 MODULAR_RING_MONOMIAL_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num#num->bool`
    (X_CHOOSE_THEN `e:num#num->B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(s:num#num->bool = {})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(r = ring_0 (laurent_field (l:B ring)))` THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (l:B ring) v`; `e:num#num->B`;
                 `s:num#num->bool`] VALUATION_RING_EXISTS_DIVIDES_ALL) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_IMP_VALUATION_RING;
               CARRIER_SUBRING_GENERATED_SUBRING; ring_divides] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. ?y. (y:B) IN v /\
            (j IN s ==> ring_mul l ((e:num#num->B) i) y = e j)`
  MP_TAC THENL
   [X_GEN_TAC `j:num#num` THEN ASM_CASES_TAC `(j:num#num) IN s` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[];
      EXISTS_TAC `ring_0 (l:B ring)` THEN ASM_SMT_TAC[IN_SUBRING_0]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num#num->B`)] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN `q:num#num` o CONJUNCT1 o SPEC `q:num#num`) THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`] MODULAR_JQ_QEXPAND_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_ring (l:B ring) v N subring_of laurent_field l /\
    (!q. laurent_const (l:B ring) ((d:num#num->B) q) IN modular_ring l v N) /\
    modular_jq l IN modular_ring l v N /\
    laurent_qexpand l N (modular_jq l) IN modular_ring l v N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `r' = ring_sum (laurent_field l) s (\q. ring_mul (laurent_field l)
          (laurent_const l ((d:num#num->B) q))
          (ring_mul (laurent_field l)
            (ring_pow (laurent_field l) (modular_jq (l:B ring)) (FST q))
            (ring_pow (laurent_field l)
              (laurent_qexpand l N (modular_jq l)) (SND q))))` THEN
  SUBGOAL_THEN `r' IN modular_ring (l:B ring) v N` ASSUME_TAC THENL
   [EXPAND_TAC "r'" THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r = ring_mul (laurent_field l) (laurent_const l ((e:num#num->B) i)) r'`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "r'" THEN
    MP_TAC(ISPECL
     [`laurent_field (l:B ring)`;
      `\q. ring_mul (laurent_field l)
          (laurent_const l ((d:num#num->B) q))
          (ring_mul (laurent_field l)
            (ring_pow (laurent_field l) (modular_jq (l:B ring)) (FST q))
            (ring_pow (laurent_field l)
              (laurent_qexpand l N (modular_jq l)) (SND q)))`;
      `laurent_const (l:B ring) ((e:num#num->B) i)`; `s:num#num->bool`]
     RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num#num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:num#num->B) p = ring_mul l (e i) (d p)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
      `ring_homomorphism(l,laurent_field l) (laurent_const (l:B ring))`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(e:num#num->B) i`;
      `r':((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~((e:num#num->B) i = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(r = ring_0 (laurent_field (l:B ring)))` THEN
    SUBST1_TAC(ASSUME `r = ring_mul (laurent_field l)
      (laurent_const l ((e:num#num->B) i)) r'`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `laurent_const l (ring_0 (l:B ring)) = ring_0 (laurent_field
        l)`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:num#num->B) i = ring_1 l` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `(e:num#num->B) i`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL_RID] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`;
                 `s:num#num->bool`; `d:num#num->B`]
                 MODULAR_MONOMIALS_REDUCED_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num#num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
    `ring_homomorphism(subring_generated (l:B ring) v,k) (red:B->C)`)) THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

(* An element of the modular function field is a fraction of elements        *)
(* of the modular ring.                                                      *)
let MODULAR_RING_FRACTION = prove
 (`!(l:B ring) v N (x:((1->num)->B)#((1->num)->B)->bool).
     valuation_subring l v /\ ~(N = 0) /\
     x IN ring_carrier
      (subfield_generated (laurent_field l)
        (IMAGE (laurent_const l) (ring_carrier l) UNION
         {modular_jq l, laurent_qexpand l N (modular_jq l)}))
     ==> ?r s. r IN modular_ring l v N /\ s IN modular_ring l v N /\
               ~(s = ring_0 (laurent_field l)) /\
               ring_mul (laurent_field l) x s = r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!y:B. y IN v ==> y IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`] MODULAR_JQ_QEXPAND_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_ring (l:B ring) v N subring_of laurent_field l /\
    (!c. c IN v ==> laurent_const (l:B ring) c IN modular_ring l v N) /\
    modular_jq l IN modular_ring l v N /\
    laurent_qexpand l N (modular_jq l) IN modular_ring l v N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN modular_ring (l:B ring) v N ==> y IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated (laurent_field l) (modular_ring (l:B ring) v N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier
     (subfield_generated (laurent_field l) (modular_ring (l:B ring) v N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t x:A. s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC
     `ring_carrier
       (subfield_generated (laurent_field l)
         (IMAGE (laurent_const l) (ring_carrier l) UNION
          {modular_jq l, laurent_qexpand l N (modular_jq (l:B ring))}))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_SIMP_TAC[]] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(c:B) IN v` THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(c = ring_0 (l:B ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (c:B) IN v` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const l (c:B) =
      ring_inv (laurent_field l) (laurent_const l (ring_inv l c))`
    SUBST1_TAC THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_INV (ASSUME
       `ring_homomorphism(l,laurent_field l) (laurent_const (l:B ring))`)) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_inv l (c:B)`) THEN
      ASM_SIMP_TAC[RING_UNIT_INV; FIELD_UNIT; RING_INV_INV; FIELD_INV_EQ_0];
      MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (l:B ring)`; `modular_ring (l:B ring) v N`;
                 `x:((1->num)->B)#((1->num)->B)->bool`]
    SUBFIELD_GENERATED_QUOTIENTS) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `a:((1->num)->B)#((1->num)->B)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:((1->num)->B)#((1->num)->B)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_div (laurent_field (l:B ring)) a b = x` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID]);;

(* The main theorem: f or its inverse lies in the localized modular ring.    *)
let MEM_OR_INV_MEM_MODULAR_LOCALIZED = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N (c:num->num->int) m f.
        valuation_subring l v /\ field k /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        extension_degree
         (subfield_generated (laurent_field k)
           (IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq k}),
          subfield_generated (laurent_field k)
           (IMAGE (laurent_const k) (ring_carrier k) UNION
            {modular_jq k, laurent_qexpand k N (modular_jq k)})) I =
        dedekind_psi N /\
        f IN ring_carrier
         (subfield_generated (laurent_field l)
           (IMAGE (laurent_const l) (ring_carrier l) UNION
            {modular_jq l, laurent_qexpand l N (modular_jq l)}))
        ==> f IN modular_localized (l,k) v red N \/
            ring_inv (laurent_field l) f IN modular_localized (l,k) v red N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_LOCALIZED]) THEN
  REWRITE_TAC[MODULAR_LOCALIZED] THEN
  MP_TAC(ISPECL [`l:B ring`; `N:num`] MODULAR_JQ_QEXPAND_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `c:num->num->int`; `m:num`; `N:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES; LAURENT_QEXPAND_1] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `modular_ring (l:B ring) v N subring_of laurent_field l`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `N:num`]
    MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `modular_ring (l:B ring) v N`]
    LAURENT_LOCALIZED_AT_KER_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN modular_ring (l:B ring) v N ==> y IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN v ==> y IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN v ==> laurent_const l y IN modular_ring l v N`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(laurent_field l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (l:B ring)`;
                   `(IMAGE (laurent_const l) (ring_carrier l) UNION
          {modular_jq l, laurent_qexpand l N (modular_jq (l:B ring))})`]
      SUBFIELD_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[subfield_of; subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `N:num`;
      `f:((1->num)->B)#((1->num)->B)->bool`] MODULAR_RING_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
      `s:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `r = ring_0 (laurent_field (l:B ring))` THENL
   [SUBGOAL_THEN `f = ring_0 (laurent_field (l:B ring))` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul (laurent_field l) f s =
         (r:((1->num)->B)#((1->num)->B)->bool)` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      DISJ1_TAC THEN ASM_SMT_TAC[IN_SUBRING_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`;
                 `c:num->num->int`; `m:num`;
                     `r:((1->num)->B)#((1->num)->B)->bool`]
                     MODULAR_RING_CONTENT_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN
      `r':((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`;
                 `c:num->num->int`; `m:num`;
                     `s:((1->num)->B)#((1->num)->B)->bool`]
                     MODULAR_RING_CONTENT_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN
      `s':((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(laurent_const l (a:B) = ring_0 (laurent_field l)) /\
                ~(laurent_const l (b:B) = ring_0 (laurent_field l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(r = ring_0 (laurent_field (l:B ring)))`;
      UNDISCH_TAC `~(s = ring_0 (laurent_field (l:B ring)))`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a = ring_0 (l:B ring)) /\ ~(b = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field l) f
     (ring_mul (laurent_field l) (laurent_const l (b:B)) s') =
    ring_mul (laurent_field l) (laurent_const l a) r'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul (laurent_field l) f s =
       (r:((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_div l (a:B) b` THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier l /\ ring_mul l q b = a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; GSYM RING_MUL_ASSOC; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(a = ring_0 (l:B ring))` THEN
    UNDISCH_TAC `ring_mul l q b = (a:B)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field l) (laurent_const l q) (laurent_const l b) =
    laurent_const l (a:B)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
      `ring_homomorphism(l,laurent_field l) (laurent_const (l:B ring))`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`q:B`; `b:B`]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:B) IN v \/ ring_inv l q IN v` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    DISJ1_TAC THEN REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (laurent_field l) (laurent_const l (q:B)) r'`;
         `s':((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`laurent_field (l:B ring)`; `laurent_const l (b:B)`]
        THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!r f b s a t q:A.
        ring_mul r f (ring_mul r b s) = ring_mul r a t /\ ring_mul r q b = a
        ==> ring_mul r b (ring_mul r f s) = ring_mul r b (ring_mul r q t)`))
            THEN
    EXISTS_TAC `laurent_const l (a:B)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(f = ring_0 (laurent_field (l:B ring)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(r = ring_0 (laurent_field (l:B ring)))` THEN
    UNDISCH_TAC `ring_mul (laurent_field l) f s =
        (r:((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (ring_inv l q) (a:B) = b` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul l q b = (a:B)` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (laurent_field l) (laurent_const l (ring_inv l q:B)) s'`;
    `r':((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field l) (laurent_const l (ring_inv l q))
      (laurent_const l a) = laurent_const l (b:B)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
      `ring_homomorphism(l,laurent_field l) (laurent_const (l:B ring))`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv l (q:B)`; `a:B`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`laurent_field (l:B ring)`; `laurent_const l (a:B)`]
      THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_INV] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `!r f b s a t p y:A.
      ring_mul r f (ring_mul r b s) = ring_mul r a t /\
      ring_mul r p a = b /\ ring_mul r f y = ring_1 r
      ==> ring_mul r a (ring_mul r y t) = ring_mul r a (ring_mul r p s)`)) THEN
  MAP_EVERY EXISTS_TAC [`f:((1->num)->B)#((1->num)->B)->bool`; `laurent_const l
      (b:B)`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;
