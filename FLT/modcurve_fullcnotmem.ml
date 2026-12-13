(* -------------------------------------------------------------------------- *)
(* The q-expansion j(q^p) of prime level p (p not dividing M, k any field     *)
(* with an element z of order M p) is not in the full modular function field  *)
(* of level M when it is not in k(j), by the embeddings of k(j)(j(q^M)) over  *)
(* the substitution q -> q^(M p); with general helpers on simple algebraic    *)
(* extensions and coset polynomials.                                         *)
(* Main statement: JQNMODC_PRIME_NOT_MEM_FULLC.                              *)
(* -------------------------------------------------------------------------- *)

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
needs "FLT/modcurve_fullcdeg.ml";;
needs "FLT/modcurve_prodslots.ml";;
needs "FLT/modcurve_x0degree.ml";;

let modcurve_fullcnotmem_saved_interface = !the_interface;;
prioritize_num();;

(* An element x of k[a] (a algebraic over k) lies in k when all the
   extensions g of s : k -> l' to k[a] with g a in a set B of
   CARD B = deg(minpoly a) roots of s(minpoly a) take one value at x. *)
let SIMPLE_ALGEBRAIC_IN_BASE_OF_EXTENSIONS_AGREE = prove
 (`!(h:A->B) (s:A->C) k l l' a x (B:C->bool) c.
        field_extension (k,l) h /\ algebraic_over (k,l) h a /\
        integral_domain l' /\ ring_homomorphism (k,l') s /\
        x IN ring_carrier
              (subring_generated l (a INSERT IMAGE h (ring_carrier k))) /\
        FINITE B /\ B SUBSET ring_carrier l' /\
        CARD B = poly_deg k (minimal_polynomial (k,l) h a) /\
        (!b. b IN B
             ==> poly_eval l' (s o minimal_polynomial (k,l) h a) b =
                 ring_0 l') /\
        (!b g. b IN B /\
               ring_homomorphism
                (subring_generated l (a INSERT IMAGE h (ring_carrier k)),l')
                g /\
               (!y. y IN ring_carrier k ==> g(h y) = s y) /\ g a = b
               ==> g x = c)
        ==> x IN IMAGE h (ring_carrier k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `!y. y IN ring_carrier k ==> (h:A->B) y IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k:A ring,l:B ring) h` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (k,subring_generated l (a INSERT IMAGE (h:A->B) (ring_carrier k))) h /\
    a IN ring_carrier
          (subring_generated l (a INSERT IMAGE (h:A->B) (ring_carrier k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [X_GEN_TAC `y:A` THEN DISCH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = minimal_polynomial (k:A ring,l:B ring) h a` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(poly_deg (k:A ring) (m:(1->num)->A) = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:(1->num)->A`] POLY_DEG_EQ_0) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `poly_extend (k,l) (h:A->B) (\v:1. a) m = ring_0 l` THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN DISCH_TAC THEN
    SUBGOAL_THEN `c0:A = ring_0 k` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ASM_SMT_TAC[POLY_CONST_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. t IN ring_carrier(poly_ring (k:A ring) (:1)) /\
        poly_deg k t < poly_deg k (m:(1->num)->A) /\
        x = poly_extend (k,l) (h:A->B) (\v. a) t`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:B`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:(1->num)->A`; `m:(1->num)->A`]
      POLY_DIVISION) THEN
    ASM_REWRITE_TAC[el 1 (CONJUNCTS POLY_RING_CLAUSES)] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:(1->num)->A`
     (X_CHOOSE_THEN `t:(1->num)->A` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
    THEN EXISTS_TAC `t:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[el 1 (CONJUNCTS POLY_RING_CLAUSES); POLY_DEG_0] THEN
      ASM_ARITH_TAC;
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`;
                     `\v:1. (a:B)`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
        ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
        MP_TAC(CONJUNCT1(REWRITE_RULE[ring_homomorphism] th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `g0:(1->num)->A`)) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. b IN B ==> poly_eval l' ((s:A->C) o (t:(1->num)->A)) b = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `s:A->C`;
                   `a:B`; `b:C`] SIMPLE_ALGEBRAIC_EXTEND_HOMOMORPHISM_ROOT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->C` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:C`; `g:B->C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                   `a INSERT IMAGE (h:A->B) (ring_carrier k)`; `h:A->B`;
                   `(:1)`; `\v:1. (a:B)`; `t:(1->num)->A`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `subring_generated l (a INSERT IMAGE (h:A->B)
                                                (ring_carrier k))`;
                   `l':C ring`; `h:A->B`; `(:1)`; `\v:1. (a:B)`; `g:B->C`;
                   `t:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `poly_extend (k,l') (s:A->C) (\v:1. b) t` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; poly_eval]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_REWRITE_TAC[o_THM; IN_UNIV] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l':C ring) s` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SMT_TAC[integral_domain; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(B:C->bool = {})` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[CARD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:C`) THEN
  SUBGOAL_THEN `(c:C) IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_EVAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->C) o t IN ring_carrier(poly_ring l' (:1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_const l' (c:C) IN ring_carrier(poly_ring l' (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg l' ((s:A->C) o (t:(1->num)->A)) = poly_deg k (t:(1->num)->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_MONOMORPHIC_IMAGE THEN
    ASM_SMT_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->C) o (t:(1->num)->A) = poly_const l' c` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l':C ring`;
                   `ring_sub (poly_ring l' (:1)) ((s:A->C) o (t:(1->num)->A))
                             (poly_const l' c)`] POLY_ROOT_BOUND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
    ABBREV_TAC
     `R = {y | y IN ring_carrier l' /\
               poly_eval l'
                (ring_sub (poly_ring l' (:1)) ((s:A->C) o (t:(1->num)->A))
                                      (poly_const l' c)) y = ring_0 l'}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(B:C->bool) SUBSET R` ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `b:C` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[el 5 (CONJUNCTS POLY_RING_CLAUSES)] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_SUB o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_POLYNOMIAL]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[POLY_EVAL_CONST; RING_SUB_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg l' (ring_sub (poly_ring l' (:1)) ((s:A->C) o (t:(1->num)->A))
                            (poly_const l' c)) < poly_deg k (m:(1->num)->A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[el 5 (CONJUNCTS POLY_RING_CLAUSES)] THEN
      MATCH_MP_TAC LET_TRANS THEN
      EXISTS_TAC `MAX (poly_deg l' ((s:A->C) o (t:(1->num)->A)))
                      (poly_deg l' (poly_const l' (c:C):(1->num)->C))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_DEG_SUB_LE THEN ASM_SMT_TAC[RING_POLYNOMIAL];
        ASM_REWRITE_TAC[POLY_DEG_CONST] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`B:C->bool`; `R:C->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg (k:A ring) (t:(1->num)->A) = 0` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      lhs(concl th) = `poly_deg l' ((s:A->C) o (t:(1->num)->A))`)) THEN
    ASM_REWRITE_TAC[POLY_DEG_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:(1->num)->A`] POLY_DEG_EQ_0) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; FUN_IN_IMAGE]);;

(* A homomorphism g on k[a] extending s : k -> l' maps the value of a
   polynomial p at y in k[a] to the value of s(p) at g y. *)
let HOMOMORPHISM_POLY_EXTEND_SIMPLE_EXTENSION = prove
 (`!(h:A->B) (s:A->C) (g:B->C) k l l' a y p.
        ring_homomorphism(k,l) h /\ ring_homomorphism(k,l') s /\
        a IN ring_carrier l /\
        ring_homomorphism
         (subring_generated l (a INSERT IMAGE h (ring_carrier k)),l') g /\
        (!c. c IN ring_carrier k ==> g(h c) = s c) /\
        y IN ring_carrier
              (subring_generated l (a INSERT IMAGE h (ring_carrier k))) /\
        p IN ring_carrier(poly_ring k (:1))
        ==> g(poly_extend (k,l) h (\v. y) p) = poly_eval l' (s o p) (g y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (k,subring_generated l (a INSERT IMAGE (h:A->B) (ring_carrier k))) h`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_INSERT] THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:B->C) y IN ring_carrier l'` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism
       (subring_generated l (a INSERT IMAGE (h:A->B) (ring_carrier k)),l')
       (g:B->C)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `a INSERT IMAGE (h:A->B) (ring_carrier k)`; `h:A->B`;
                 `(:1)`; `\v:1. (y:B)`; `p:(1->num)->A`]
    POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `subring_generated l (a INSERT IMAGE (h:A->B)
                                              (ring_carrier k))`;
                 `l':C ring`; `h:A->B`; `(:1)`; `\v:1. (y:B)`; `g:B->C`;
                 `p:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `poly_extend (k,l') (s:A->C) (\v:1. (g:B->C) y) p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[o_THM; IN_UNIV];
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; poly_eval]]);;

(* A twisted series f(u q^M) with a nonzero q^-1 coefficient of f is
   not a series in q^n when n does not divide M. *)
let LAURENT_QEXPAND_QTWIST_NE_QEXPAND = prove
 (`!(k:A ring) M n u (f:((1->num)->A)#((1->num)->A)->bool) w.
        field k /\ ~(M = 0) /\ ~(n = 0) /\ ~(n divides M) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        f IN ring_carrier(laurent_field k) /\
        ~(laurent_coeff k (-- &1) f = ring_0 k) /\
        w IN ring_carrier(laurent_field k)
        ==> ~(laurent_qexpand k M (laurent_qtwist k u f) =
              laurent_qexpand k n w)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&M))` o
    check (is_eq o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `f:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_QTWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
  REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides; DIVIDES_REFL] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `--(&M) div &M = -- &1` SUBST1_TAC THENL
   [SUBST1_TAC(INT_ARITH `--(&M:int) = -- &1 * &M`) THEN
    MATCH_MP_TAC(CONJUNCT1 INT_DIV_MUL) THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `u IN group_carrier(unit_group(k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MINUS1] THEN
  REWRITE_TAC[UNIT_GROUP] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV; LAURENT_COEFF_IN_CARRIER] THEN
  ASM_MESON_TAC[FIELD_INV_EQ_0]);;

(* The coset conjugates of a Laurent series are Laurent series. *)
let LAURENT_COSETCONJ_IN_CARRIER = prove
 (`!(k:A ring) c (f:((1->num)->A)#((1->num)->A)->bool) t.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        f IN ring_carrier(laurent_field k)
        ==> laurent_cosetconj k c f t IN ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAURENT_COSETCONJ] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; LAURENT_COEFF_COSETSUBST]);;

(* Each coset conjugate is a root of the coset polynomial. *)
let LAURENT_COSETPOLY_ROOT = prove
 (`!(k:A ring) c N (f:((1->num)->A)#((1->num)->A)->bool) t.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        f IN ring_carrier(laurent_field k) /\
        t IN modular_primcosetreps N
        ==> poly_eval (laurent_field k) (laurent_cosetpoly k c N f)
                      (laurent_cosetconj k c f t) =
            ring_0 (laurent_field k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. laurent_cosetconj k c f u IN ring_carrier(laurent_field(k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COSETCONJ_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[LAURENT_COSETPOLY] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_MODULAR_PRIMCOSETREPS; GSYM RING_POLYNOMIAL;
               RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `t:num#num#num` THEN
  ASM_SIMP_TAC[FINITE_MODULAR_PRIMCOSETREPS; POLY_EVAL_SUB;
               RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; POLY_EVAL_VAR;
               POLY_EVAL_CONST; RING_SUB_REFL]);;

(* For p prime not dividing M and z of order M p, j(q^p) is not in
   k(j)(j(q^M)) when it is not in k(j) (given the degrees psi(d)):
   the psi(M) embeddings of k(j)(j(q^M)) over q -> q^(M p) all send
   j(q^p) to j(q^(M p p)). *)
let JQNMODC_PRIME_NOT_MEM_ADJOIN_JQN = prove
 (`!(k:A ring) (z:A) M p.
        field k /\ z IN ring_carrier k /\ ring_order k z = M * p /\
        ~(M = 0) /\ prime p /\ ~(p divides M) /\
        (!d. d divides M /\ ~(d = 0)
             ==> extension_degree
                  (subfield_generated (laurent_field k)
                    (modular_jq k INSERT
                     IMAGE (laurent_const k) (ring_carrier k)),
                   subfield_generated (laurent_field k)
                    (laurent_qexpand k d (modular_jq k) INSERT
                     ring_carrier(subfield_generated (laurent_field k)
                      (modular_jq k INSERT
                       IMAGE (laurent_const k) (ring_carrier k))))) I =
                 dedekind_psi d /\
                 x0_function_field k d = x0_function_field_full k d) /\
        ~(laurent_qexpand k p (modular_jq k) IN
          ring_carrier(subfield_generated (laurent_field k)
                        (modular_jq k INSERT
                         IMAGE (laurent_const k) (ring_carrier k))))
        ==> ~(laurent_qexpand k p (modular_jq k) IN
              ring_carrier(subfield_generated (laurent_field k)
                (laurent_qexpand k M (modular_jq k) INSERT
                 ring_carrier(subfield_generated (laurent_field k)
                  (modular_jq k INSERT
                   IMAGE (laurent_const k) (ring_carrier k))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq k IN ring_carrier(laurent_field(k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(M * p = 0) /\ p divides (M:num) * p /\ (M * p) DIV p = M`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; NUMBER_RULE `(p:num) divides (M:num) * p`] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = (M:num) * p` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) p IN ring_carrier k /\
                ~(ring_pow k z p = ring_0 k) /\
                ring_order k (ring_pow k z p) = M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_ORDER_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `z' = ring_pow k (z:A) p` THEN
  SUBGOAL_THEN
   `!m. m < -- &1 ==> laurent_coeff k m (modular_jq (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[MODULAR_JQ] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `&0 <= (m:int) + &1` THEN UNDISCH_TAC `(m:int) < -- &1` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(laurent_coeff k (-- &1) (modular_jq (k:A ring)) =
                  ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_COEFF_NEG1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(laurent_field(k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field(k:A ring)`))) THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field(k:A ring))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier
                k)),laurent_field k) I /\
    ring_carrier(subfield_generated (laurent_field(k:A ring))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))
                subfield_of laurent_field k /\
    ring_carrier(subfield_generated (laurent_field(k:A ring))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))
                SUBSET ring_carrier(laurent_field k) /\
    modular_jq k IN ring_carrier(subfield_generated (laurent_field(k:A ring))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))) /\
    IMAGE (laurent_const k) (ring_carrier k) SUBSET
        ring_carrier(subfield_generated (laurent_field(k:A ring))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))) /\
    subfield_generated (laurent_field k) (ring_carrier(subfield_generated
        (laurent_field(k:A ring))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))) =
                subfield_generated (laurent_field(k:A ring))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    REWRITE_TAC[GSYM INSERT_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `kj = subfield_generated (laurent_field(k:A ring))
          (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))` THEN
  ABBREV_TAC `al = laurent_qexpand (k:A ring) M (modular_jq k)` THEN
  ABBREV_TAC `x = laurent_qexpand (k:A ring) p (modular_jq k)` THEN
  SUBGOAL_THEN `(al:((1->num)->A)#((1->num)->A)->bool) IN
                ring_carrier(laurent_field k) /\
                (x:((1->num)->A)#((1->num)->A)->bool) IN
                ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "x"] THEN ASM_SIMP_TAC[LAURENT_QEXPAND];
    ALL_TAC] THEN
  (* algebraicity of al over kj, via the x0 function field *)
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_SIMPLE_OVER_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    lhs(concl th) = `kj:(((1->num)->A)#((1->num)->A)->bool)ring`)) THEN
  SUBGOAL_THEN `algebraic_over (kj,laurent_field(k:A ring)) I al`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `kj:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `x0_function_field (k:A ring) M`; `laurent_field(k:A ring)`;
      `al:((1->num)->A)#((1->num)->A)->bool`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        REWRITE_TAC[x0_function_field] THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `kj:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_field(k:A ring)`; `al:((1->num)->A)#((1->num)->A)->bool`]
     SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP
    (CONJ (SPEC `M:num` DIVIDES_REFL) (ASSUME `~(M = 0)`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `m = minimal_polynomial (kj,laurent_field(k:A ring)) I al` THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `z':A`]
    MINPOLY_JQNMODC_MAP_EQ_PROD_SLOTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->
      num)->A)->bool)`; `kj:(((1->num)->A)#((1->num)->A)->bool)ring`;
          `laurent_field(k:A ring)`;
                 `al:((1->num)->A)#((1->num)->A)->bool`] MINIMAL_POLYNOMIAL)
                     THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0 kj = ring_0 (laurent_field(k:A ring))` ASSUME_TAC THENL
   [EXPAND_TAC "kj" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(kj,laurent_field(k:A ring)) I`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field k,laurent_field k)
       (laurent_qexpand (k:A ring) p) /\
    ring_homomorphism(kj,laurent_field k) (laurent_qexpand (k:A ring) M) /\
    ring_homomorphism(kj,laurent_field k)
       (laurent_qexpand (k:A ring) (M * p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    EXPAND_TAC "kj" THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring kj (:1))
        ==> (!i. (q:(1->num)->((1->num)->A)#((1->num)->A)->bool) i IN
            ring_carrier(laurent_field k)) /\
            q IN ring_carrier(poly_ring (laurent_field(k:A ring)) (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
                ring_powerseries; poly_vars] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. laurent_cosetconj k (z':A) (modular_jq k) t IN
        ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COSETCONJ_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN modular_primcosetreps M
        ==> poly_eval (laurent_field k)
              (laurent_qexpand (k:A ring) (M * p) o m)
              (laurent_qexpand k p
                (laurent_cosetconj k z' (modular_jq k) t)) =
            ring_0 (laurent_field k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand (k:A ring) (M * p) o (m:(1->num)->((1->num)->A)#((1->
         num)->A)->bool) =
      laurent_qexpand k p o (laurent_qexpand k M o m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `i:1->num` THEN
      SUBGOAL_THEN `(m:(1->num)->((1->num)->A)#((1->num)->A)->bool) i IN
                    ring_carrier(laurent_field k)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                   `laurent_cosetconj k (z':A) (modular_jq k) t`;
                   `laurent_qexpand (k:A ring) p`;
                   `laurent_cosetpoly k (z':A) M (modular_jq k)`]
      POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[LAURENT_COSETPOLY; RING_PRODUCT] THEN
    REWRITE_TAC[GSYM LAURENT_COSETPOLY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[LAURENT_COSETPOLY_ROOT] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b g. b IN IMAGE (\t. laurent_qexpand k p
                           (laurent_cosetconj k (z':A) (modular_jq k) t))
                     (modular_primcosetreps M) /\
          ring_homomorphism
           (subring_generated (laurent_field k)
             (al INSERT IMAGE I (ring_carrier kj)),laurent_field k) g /\
          (!y. y IN ring_carrier kj
               ==> g(I y) = laurent_qexpand (k:A ring) (M * p) y) /\
          g al = b
          ==> g x = laurent_qexpand k (((M:num) * p) * p) (modular_jq k)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:((1->num)->A)#((1->num)->A)->bool`; `g:(((1->num)->
       A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)->bool)`] THEN
    REWRITE_TAC[IN_IMAGE; I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:num#num#num`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `al IN ring_carrier(subring_generated (laurent_field k)
              (al INSERT IMAGE I (ring_carrier kj))) /\
      x IN ring_carrier(subring_generated (laurent_field(k:A ring))
              (al INSERT IMAGE I (ring_carrier kj)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_INSERT];
        ASM_REWRITE_TAC[IMAGE_I]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->
        num)->A)->bool)`; `kj:(((1->num)->A)#((1->num)->A)->bool)ring`;
            `laurent_field(k:A ring)`;
                   `al:((1->num)->A)#((1->num)->A)->bool`] IMAGE_POLY_EXTEND_1)
                       THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((1->num)->A)#((1->num)->A)->bool` o
        REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:(1->num)->((1->num)->A)#((1->num)->A)->bool`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `(M:num) * p`; `ring_carrier(kj:(((1->
        num)->A)#((1->num)->A)->bool)ring)`;
                   `p:num`; `1`] MODULAR_JQN_SLICE_SLOT_IN_SUBFIELD) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; ARITH_EQ; MULT_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "Proots"))))) THEN
    SUBGOAL_THEN
     `laurent_qexpand k (M * p) x =
      laurent_qexpand (k:A ring) (((M:num) * p) * p) (modular_jq k)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(M:num) * p`; `p:num`; `modular_jq (k:A
         ring)`]
        LAURENT_QEXPAND_QEXPAND) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_eval (laurent_field k) P x = ring_0 (laurent_field(k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(M:num) * p`] THEN
      ASM_REWRITE_TAC[POLY_EVAL; RING_0] THEN
      MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                     `x:((1->num)->A)#((1->num)->A)->bool`; `laurent_qexpand
                         (k:A ring) (M * p)`;
                     `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
                         POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `poly_eval (laurent_field k) (laurent_qexpand (k:A ring) (M * p) o P)
          (laurent_qexpand k (((M:num) * p) * p) (modular_jq k)) =
        ring_0 (laurent_field k)`
      SUBST1_TAC THENL
       [USE_THEN "Proots" (MP_TAC o SPEC
          `laurent_qexpand (k:A ring) (((M:num) * p) * p) (modular_jq k)`) THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0];
        ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_eval (laurent_field k) (laurent_qexpand (k:A ring) (M * p) o P)
                ((g:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->
                    num)->A)->bool)) x) = ring_0 (laurent_field k)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#
         ((1->num)->A)->bool)`; `laurent_qexpand (k:A ring) (M * p)`;
                     `g:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#
                         ((1->num)->A)->bool)`; `kj:(((1->num)->A)#((1->num)->
                             A)->bool)ring`;
                     `laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                     `al:((1->num)->A)#((1->num)->A)->bool`; `x:((1->num)->A)#
                         ((1->num)->A)->bool`; `P:(1->num)->((1->num)->A)#((1->
                             num)->A)->bool`]
        HOMOMORPHISM_POLY_EXTEND_SIMPLE_EXTENSION) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `poly_extend (kj,laurent_field k) I (\v:1. x) P =
        ring_0 (laurent_field(k:A ring))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`subring_generated (laurent_field(k:A ring))
          (al INSERT IMAGE I (ring_carrier kj))`;
        `laurent_field(k:A ring)`; `g:(((1->num)->A)#((1->num)->A)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)`] RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->
        num)->A)->bool)) x IN ring_carrier(laurent_field k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism
         (subring_generated (laurent_field k)
           (al INSERT IMAGE I (ring_carrier kj)),laurent_field(k:A ring))
         (g:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)->
             bool))` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "Proots" (MP_TAC o SPEC `(g:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
      (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    SUBGOAL_THEN
     `?w. w IN ring_carrier(laurent_field k) /\
          (g:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)->
              bool)) x = laurent_qexpand (k:A ring) p w`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#
         ((1->num)->A)->bool)`; `laurent_qexpand (k:A ring) (M * p)`;
                     `g:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#
                         ((1->num)->A)->bool)`; `kj:(((1->num)->A)#((1->num)->
                             A)->bool)ring`; `laurent_field(k:A ring)`;
                     `laurent_field(k:A ring)`; `al:((1->num)->A)#((1->num)->
                         A)->bool`; `al:((1->num)->A)#((1->num)->A)->bool`;
                     `g0:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
        HOMOMORPHISM_POLY_EXTEND_SIMPLE_EXTENSION) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC
       `poly_eval (laurent_field k) (laurent_qexpand (k:A ring) M o g0)
          (laurent_cosetconj k z' (modular_jq k) t)` THEN
      REWRITE_TAC[POLY_EVAL] THEN
      SUBGOAL_THEN
       `laurent_qexpand (k:A ring) (M * p) o (g0:(1->num)->((1->num)->A)#((1->
           num)->A)->bool) =
        laurent_qexpand k p o (laurent_qexpand k M o g0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `i:1->num` THEN
        SUBGOAL_THEN `(g0:(1->num)->((1->num)->A)#((1->num)->A)->bool) i IN
                      ring_carrier(laurent_field k)`
        ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN REWRITE_TAC[MULT_SYM];
        ALL_TAC] THEN
      MATCH_MP_TAC(GSYM POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
      ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_COMPOSE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `p:num`;
                   `ring_pow k (z:A) ((M:num) * e)`; `modular_jq (k:A ring)`;
                   `w:((1->num)->A)#((1->num)->A)->bool`]
                       LAURENT_QEXPAND_QTWIST_NE_QEXPAND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN IMAGE I (ring_carrier(kj:(((1->num)->A)#((1->num)->A)->
      bool)ring))` MP_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_qexpand (k:A ring) (M * p)`; `kj:(((1->num)->A)#((1->num)->A)->
          bool)ring`;
      `laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
      `al:((1->num)->A)#((1->num)->A)->bool`; `x:((1->num)->A)#((1->num)->A)->
          bool`;
      `IMAGE (\t. laurent_qexpand k p
                   (laurent_cosetconj k (z':A) (modular_jq k) t))
             (modular_primcosetreps M)`;
      `laurent_qexpand (k:A ring) (((M:num) * p) * p) (modular_jq k)`]
     SIMPLE_ALGEBRAIC_IN_BASE_OF_EXTENSIONS_AGREE) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IMAGE_I];
      SIMP_TAC[FINITE_IMAGE; FINITE_MODULAR_PRIMCOSETREPS];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[LAURENT_QEXPAND];
      ALL_TAC;
      REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD(modular_primcosetreps M)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[CARD_MODULAR_PRIMCOSETREPS]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_MODULAR_PRIMCOSETREPS] THEN
    MAP_EVERY X_GEN_TAC [`t:num#num#num`; `t':num#num#num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_COSETCONJ_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `M:num`; `z':A`; `modular_jq (k:A ring)`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IMAGE_I]]);;

(* For p prime not dividing M and z of order M p, j(q^p) is not in the
   full modular function field of level M when it is not in k(j). *)
let JQNMODC_PRIME_NOT_MEM_FULLC = prove
 (`!(k:A ring) (z:A) M p.
         field k /\ z IN ring_carrier k /\ ring_order k z = M * p /\
         ~(M = 0) /\ prime p /\ ~(p divides M) /\
         (!d. d divides M /\ ~(d = 0)
              ==> extension_degree
                   (subfield_generated (laurent_field k)
                     (modular_jq k INSERT
                      IMAGE (laurent_const k) (ring_carrier k)),
                    subfield_generated (laurent_field k)
                     (laurent_qexpand k d (modular_jq k) INSERT
                      ring_carrier(subfield_generated (laurent_field k)
                       (modular_jq k INSERT
                        IMAGE (laurent_const k) (ring_carrier k))))) I =
                  dedekind_psi d /\
                  x0_function_field k d = x0_function_field_full k d) /\
         ~(laurent_qexpand k p (modular_jq k) IN
           ring_carrier(subfield_generated (laurent_field k)
                         (modular_jq k INSERT
                          IMAGE (laurent_const k) (ring_carrier k))))
         ==> ~(laurent_qexpand k p (modular_jq k) IN
               ring_carrier(x0_function_field_full k M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `z:A`; `M:num`; `p:num`]
    JQNMODC_PRIME_NOT_MEM_ADJOIN_JQN) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_INSERT] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    (CONJ (SPEC `M:num` DIVIDES_REFL) (ASSUME `~(M = 0)`))) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[x0_function_field] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN SET_TAC[]);;

the_interface := modcurve_fullcnotmem_saved_interface;;
