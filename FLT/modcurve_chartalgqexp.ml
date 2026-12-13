(* ========================================================================== *)
(* The chart algebra of j and the q-expansion automorphism: for p prime, a   *)
(* DVR a with fraction field l of characteristic 0 and p in the maximal      *)
(* ideal m, kc a subfield of the Laurent field of l over the constants, j =  *)
(* j(q) in kc and aut an automor- phism of kc over the constants with aut j  *)
(* = j(q^p): membership in the chart algebra of j is aut-invariant, and for  *)
(* every valuation subring w given by power-series presentations with unit   *)
(* denominators mod m, the comap of w under aut differs from w and contains  *)
(* P(j) and 1/P(j) for every P over a nonzero mod m. Proof: integrality      *)
(* transfer (part 1) and the residue homomorphism of w into the Laurent      *)
(* field of a/m (parts 2, 3), with j(q)^p = j(q^p) in characteristic p.      *)
(* ========================================================================== *)

let modcurve_chartalgqexp_saved_interface = !the_interface;;

needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/prime.ml";;
needs "Library/iter.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Library/binomial.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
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
needs "Library/floor.ml";;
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
needs "Algebra/flatness.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/chartringspan.ml";;
needs "FLT/laurentpowserresidue.ml";;
needs "FLT/modcurve_jqdvrpres.ml";;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_heckefinite.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/modcurve_phi.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integrality under ring automorphisms and                  *)
(* adjunction, the nonunits of a presented valuation subring, and            *)
(* P(j^p) <> 0 in characteristic p.                                          *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_AUTOMORPHISM_SUBRING_GENERATED_IMAGE = prove
 (`!(l:B ring) s t x.
        ring_automorphism l s /\ t SUBSET ring_carrier l /\
        integral_element (subring_generated l t,l) I x
        ==> integral_element (subring_generated l (IMAGE s t),l) I (s x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (s:B->B)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism; ring_isomorphism;
                                ring_isomorphisms]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated l (t:B->bool)`; `l:B ring`;
    `subring_generated l (IMAGE (s:B->B) t)`; `l:B ring`;
    `I:B->B`; `I:B->B`; `s:B->B`; `s:B->B`; `x:B`]
   INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[I_THM; REWRITE_RULE[GSYM I_DEF]
                           RING_HOMOMORPHISM_INCLUSION] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `s:B->B`; `t:B->bool`]
    SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[SUBSET_REFL]);;

let INTEGRAL_ELEMENT_ADJOIN_INTEGRAL_TRANS = prove
 (`!(r:B ring) t c x.
        t SUBSET ring_carrier r /\
        integral_element (subring_generated r t,r) I c /\
        integral_element (subring_generated r (c INSERT t),r) I x
        ==> integral_element (subring_generated r t,r) I x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
    `cl = {y | integral_element (subring_generated r t,r) I (y:B)}` THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated r t,r) (I:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cl:B->bool) subring_of r` ASSUME_TAC THENL
   [EXPAND_TAC "cl" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated r t) SUBSET (cl:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cl" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated r (t:B->bool)`; `r:B ring`; `I:B->B`;
                   `y:B`] INTEGRAL_ELEMENT_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `ring_carrier(subring_generated r (c INSERT t)) SUBSET (cl:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [EXPAND_TAC "cl" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(subring_generated r (t:B->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_SUBSET_CARRIER_SUBSET; SUBSET_REFL] THEN
    ASM_MESON_TAC[SUBRING_GENERATED_INC_GEN; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated r (t:B->bool)`;
                 `subring_generated r (cl:B->bool)`; `r:B ring`;
                 `I:B->B`; `I:B->B`; `x:B`] INTEGRAL_ELEMENT_TRANS) THEN
  REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION;
               RING_HOMOMORPHISM_INTO_SUBRING_EQ; IMAGE_I] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED; IMAGE_I] THEN
    UNDISCH_TAC `(y:B) IN cl` THEN EXPAND_TAC "cl" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`subring_generated r (c INSERT t:B->bool)`; `r:B ring`;
                       `I:B->B`; `cl:B->bool`; `x:B`]
                INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I;
               REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION]);;

let INTEGRAL_ELEMENT_AUTOMORPHISM_ADJOIN_IFF =
  let mono = prove
   (`!(r:B ring) u v x.
        u SUBSET v /\
        integral_element (subring_generated r u,r) I x
        ==> integral_element (subring_generated r v,r) I x`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`subring_generated r (u:B->bool)`; `r:B ring`;
                         `I:B->B`; `v:B->bool`; `x:B`]
                  INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[IMAGE_I;
                    REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_MONO]) in
  prove
  (`!(r:B ring) s t j b.
        ring_automorphism r s /\ t SUBSET ring_carrier r /\
        (!x. x IN t ==> s x = x) /\
        j IN ring_carrier r /\ b IN ring_carrier r /\
        integral_element (subring_generated r (j INSERT t),r) I (s j) /\
        integral_element (subring_generated r (s j INSERT t),r) I j
        ==> (integral_element (subring_generated r (j INSERT t),r) I (s b) <=>
             integral_element (subring_generated r (j INSERT t),r) I b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  REWRITE_TAC[ring_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_TAC `s':B->B`) THEN
  SUBGOAL_THEN `ring_automorphism r (s':B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
    EXISTS_TAC `s:B->B` THEN ASM_SIMP_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> rand(concl th) = `s:B->B`)) THEN
  SUBGOAL_THEN `IMAGE (s:B->B) (j INSERT t) = s j INSERT t /\
                IMAGE (s':B->B) (s j INSERT t) = j INSERT t`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES] THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) j IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:B ring`; `s':B->B`; `(s:B->B) j INSERT t`;
                   `(s:B->B) b`]
                     INTEGRAL_ELEMENT_AUTOMORPHISM_SUBRING_GENERATED_IMAGE) THEN
    ASM_SIMP_TAC[INSERT_SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_ADJOIN_INTEGRAL_TRANS THEN
    EXISTS_TAC `j:B` THEN ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    MATCH_MP_TAC mono THEN EXISTS_TAC `j INSERT t:B->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC INTEGRAL_ELEMENT_ADJOIN_INTEGRAL_TRANS THEN
    EXISTS_TAC `(s:B->B) j` THEN ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    MATCH_MP_TAC mono THEN EXISTS_TAC `(s:B->B) j INSERT t` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> lhand(concl th) = `IMAGE (s:B->B) (j INSERT t)`)) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM_SUBRING_GENERATED_IMAGE THEN
    ASM_REWRITE_TAC[INSERT_SUBSET]]);;

let VALUATION_SUBRING_POWSER_PRESENTATION_NONUNITS = prove
 (`!(l:B ring) (a:A ring) (j:A->B) (m:A->bool) kc w.
        field l /\ ring_monomorphism(a,l) j /\ maximal_ideal a m /\
        kc subfield_of laurent_field l /\
        (!f. f IN kc
             ==> (f IN w <=>
                  ?x y. x IN ring_carrier(powser_ring a (:1)) /\
                        y IN ring_carrier(powser_ring a (:1)) /\
                        (?n. ~(coeff n y IN m)) /\
                        ring_mul (laurent_field l) f (laurent_embed l (j o y)) =
                        laurent_embed l (j o x)))
        ==> !f x y. f IN kc /\
                    x IN ring_carrier(powser_ring a (:1)) /\
                    y IN ring_carrier(powser_ring a (:1)) /\
                    (?n. ~(coeff n y IN m)) /\
                    ring_mul (laurent_field l) f (laurent_embed l (j o y)) =
                    laurent_embed l (j o x)
                    ==> (f IN w /\
                         (f = ring_0(laurent_field l) \/
                          ~(ring_inv (laurent_field l) f IN w)) <=>
                         !n. coeff n x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(l:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN (kc:(((1->num)->B)#((1->num)->B)->bool)->bool)
        ==> x IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field(l:B ring)`;
                   `kc:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      SUBFIELD_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal a (m:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(powser_ring (quotient_ring a (m:A->bool)) (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                 FIELD_QUOTIENT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `ring_homomorphism(a,quotient_ring a m) (ring_coset a (m:A->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring a (:1),powser_ring (quotient_ring a m) (:1))
      (\p. ring_coset a (m:A->bool) o p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_RINGS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `l:B ring`; `j:A->B`]
    LAURENT_EMBED_POWSER_MAP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u v. u IN ring_carrier(powser_ring a (:1)) /\
          v IN ring_carrier(powser_ring a (:1))
          ==> laurent_embed l ((j:A->B) o ring_mul (powser_ring a (:1)) u v) =
              ring_mul (laurent_field l) (laurent_embed l (j o u))
                (laurent_embed l (j o v))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism(powser_ring a (:1),laurent_field l)
                     (\x. laurent_embed l ((j:A->B) o x))`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(powser_ring a (:1))
        ==> laurent_embed l ((j:A->B) o u) IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(powser_ring a (:1),laurent_field l)
                   (\x. laurent_embed l ((j:A->B) o x))` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(powser_ring a (:1))
        ==> ((!n. coeff n u IN m) <=>
             ring_coset a m o u =
             ring_0(powser_ring (quotient_ring a (m:A->bool)) (:1)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER1_RING_COSET_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(powser_ring a (:1)) /\
        laurent_embed l ((j:A->B) o u) = ring_0(laurent_field l)
        ==> !n. coeff n u IN (m:A->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `u = ring_0(powser_ring (a:A ring) (:1))` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
        `ring_mul (laurent_field l) f (laurent_embed l ((j:A->B) o y)) =
                   laurent_embed l (j o x)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[] `!P. ~(?n:num. ~P n) ==> !n. P n`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(f = ring_0(laurent_field(l:B ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `?n. ~(coeff n x IN (m:A->bool))` THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
        `ring_mul (laurent_field l) f (laurent_embed l ((j:A->B) o y)) =
                   laurent_embed l (j o x)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
      `~(ring_inv (laurent_field l) f IN
        (w:(((1->num)->B)#((1->num)->B)->bool)->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv (laurent_field l) f IN
                  (kc:(((1->num)->B)#((1->num)->B)->bool)->bool)` ASSUME_TAC
                    THENL
     [ASM_SIMP_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`y:(1->num)->A`; `x:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> rand(concl th) = `laurent_embed l ((j:A->B) o x)`)) THEN
    SUBGOAL_THEN `f IN ring_carrier(laurent_field(l:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV; RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `f = ring_0(laurent_field(l:B ring))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv (laurent_field l) f IN
                (kc:(((1->num)->B)#((1->num)->B)->bool)->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_iff o concl) o C MATCH_MP (ASSUME
      `ring_inv (laurent_field l) f IN
       (kc:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x':(1->num)->A`; `y':(1->num)->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul (powser_ring a (:1)) x x' =
                ring_mul (powser_ring a (:1)) y (y':(1->num)->A)` ASSUME_TAC
                  THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `f IN ring_carrier(laurent_field(l:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> rand(concl th) = `laurent_embed l ((j:A->B) o x')`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> rand(concl th) = `laurent_embed l ((j:A->B) o x)`)) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) a c = ring_1 r
      ==> ring_mul r (ring_mul r a b) (ring_mul r c d) = ring_mul r b d`)) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u v. u IN ring_carrier(powser_ring a (:1)) /\
           v IN ring_carrier(powser_ring a (:1))
           ==> ring_coset a m o ring_mul (powser_ring a (:1)) u v =
               ring_mul (powser_ring (quotient_ring a m) (:1))
                 (ring_coset a m o u) (ring_coset a (m:A->bool) o v)) /\
    (!u. u IN ring_carrier(powser_ring a (:1))
         ==> ring_coset a m o u IN
             ring_carrier(powser_ring (quotient_ring a (m:A->bool)) (:1)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_homomorphism(powser_ring a (:1),powser_ring (quotient_ring a m) (:1))
        (\p. ring_coset a (m:A->bool) o p)`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset a m o x = ring_0(powser_ring (quotient_ring a (m:A->bool)) (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `!n. coeff n x IN (m:A->bool)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset a m o ring_mul (powser_ring a (:1)) y (y':(1->num)->A) =
    ring_0(powser_ring (quotient_ring a (m:A->bool)) (:1))` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `ring_mul (powser_ring a (:1)) x (x':(1->num)->A)`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  ASM_SMT_TAC[]);;

let MODULAR_JQ_POW_CHAR_POLY_EXTEND_NONZERO = prove
 (`!(k:A ring) p P.
     field k /\ prime p /\ ring_char k = p /\
     P IN ring_carrier(poly_ring k (:1)) /\ ~(P = ring_0(poly_ring k (:1)))
     ==> ~(poly_extend (k,laurent_field k) (laurent_const k)
             (\v. ring_pow (laurent_field k) (modular_jq k) p) P =
           ring_0(laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] MODULAR_JQ_QEXPAND_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,laurent_field k) (laurent_const(k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                 `laurent_field(k:A ring)`; `laurent_const(k:A ring)`;
                 `(:1)`; `\v:1. modular_jq(k:A ring)`;
                 `laurent_qexpand (k:A ring) p`; `P:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; SUBSET; FORALL_IN_IMAGE;
               IN_UNIV] THEN
  SUBGOAL_THEN
   `poly_extend (k,laurent_field k)
      (laurent_qexpand k p o laurent_const k)
      (laurent_qexpand k p o (\v:1. modular_jq k)) P =
    poly_extend (k,laurent_field k) (laurent_const (k:A ring))
      (\v. laurent_qexpand k p (modular_jq k)) P`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`; `(:1)`]
      POLY_EXTEND_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[o_THM; IN_UNIV; LAURENT_QEXPAND; LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_FIELD;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                 `laurent_qexpand (k:A ring) p`;
                 `poly_extend (k,laurent_field k) (laurent_const k)
                    (\v:1. modular_jq k) (P:(1->num)->A)`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[transcendental_over; algebraic_over] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* kc is a subfield of laurent_field l containing the constants, aut is a    *)
(* ring automorphism of kc over the constants, the chart algebra of j is     *)
(* two_chart_chart_alg. Local lets:                                          *)
(* qh_cq_part1, qh_cq_red, qh_cq_part3, qh_cq_part2.                         *)
(* ------------------------------------------------------------------------- *)

let CHART_ALG_FIN_IFF_AND_COMAP_NE_OF_AUT_J_QEXPAND =
  let qh_cq_part1 = prove
   (`!p (l:C ring) (a:B ring) (h:B->C) (g:real->C) kc aut j.
       prime p /\ field l /\ ring_homomorphism(rational_field,l) g /\
       ring_homomorphism(a,l) h /\
       kc subfield_of laurent_field l /\
       IMAGE (laurent_const l) (ring_carrier l) SUBSET kc /\ j IN kc /\
       j = laurent_coeffmap (rational_field,l) g (modular_jq rational_field) /\
       ring_automorphism (subring_generated (laurent_field l) kc) aut /\
       (!c. c IN ring_carrier l ==> aut(laurent_const l c) = laurent_const l
         c) /\
       aut j = laurent_coeffmap (rational_field,l) g
                (laurent_qexpand rational_field p (modular_jq rational_field))
       ==> !b. b IN kc
               ==> (b IN ring_carrier
                       (two_chart_chart_alg
                         (a,subring_generated (laurent_field l) kc)
                         (laurent_const l o h) {j}) <=>
                    aut b IN ring_carrier
                       (two_chart_chart_alg
                         (a,subring_generated (laurent_field l) kc)
                         (laurent_const l o h) {j}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC
      `b:((1->num)->C)#((1->num)->C)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(l:C ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `kc subring_of laurent_field(l:C ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBFIELD_IMP_SUBRING_OF; subfield_of]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `j = modular_jq(l:C ring)` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `modular_jq(l:C ring)`)) THEN
    SUBGOAL_THEN `(aut:(((1->num)->C)#((1->num)->C)->bool)->
                   (((1->num)->C)#((1->num)->C)->bool)) (modular_jq l) =
                  laurent_qexpand l p (modular_jq (l:C ring))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_JQ_COEFFMAP_QEXPAND THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `laurent_coeffmap (rational_field,l) (g:real->C)
         (laurent_qexpand rational_field p (modular_jq rational_field))`)) THEN
    MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
    ABBREV_TAC `T0 = IMAGE (laurent_const l o (h:B->C)) (ring_carrier a)` THEN
    SUBGOAL_THEN `(T0:(((1->num)->C)#((1->num)->C)->bool)->bool) SUBSET kc`
    ASSUME_TAC THENL
     [EXPAND_TAC "T0" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(T0:(((1->num)->C)#((1->num)->C)->bool)->bool) SUBSET
      ring_carrier(laurent_field l)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `kc:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN
      ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated (laurent_field l) kc) =
                  (kc:(((1->num)->C)#((1->num)->C)->bool)->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_qexpand l p (modular_jq (l:C ring)) IN kc`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> rand(concl th) =
         `laurent_qexpand l p (modular_jq (l:C ring))`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism; ring_isomorphism;
         ring_isomorphisms; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[TWO_CHART_CHART_ALG_CARRIER_INTEGRAL; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[SET_RULE
     `!s (x:((1->num)->C)#((1->num)->C)->bool). s UNION {x} = x INSERT s`] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM_ADJOIN_IFF THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "T0" THEN REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[];
      ALL_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED_SUBRING_TRANSFER;
                 INSERT_SUBSET] THENL
     [MP_TAC(ISPECL [`l:C ring`; `modular_jq (l:C ring) INSERT T0`; `p:num`;
                     `c:num->num->int`; `m:num`; `1`]
        MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL) THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; MULT_CLAUSES; IN_INSERT;
                   ARITH_EQ; INSERT_SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`l:C ring`;
        `laurent_qexpand l p (modular_jq (l:C ring)) INSERT T0`;
                     `p:num`; `c:num->num->int`; `m:num`; `1`]
        MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_OF_MUL) THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; MULT_CLAUSES; IN_INSERT;
                   ARITH_EQ; INSERT_SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND;
        MODULAR_JQ]]) in
  let qh_cq_red = prove
   (`!p (l:C ring) (a:B ring) (h:B->C) (g:real->C) m kc aut j w.
       prime p /\ field l /\ ring_char l = 0 /\
       ring_homomorphism(rational_field,l) g /\
       DVR a /\ field_of_fractions (a,l) h /\
       maximal_ideal a m /\ ring_of_num a p IN m /\
       kc subfield_of laurent_field l /\
       IMAGE (laurent_const l) (ring_carrier l) SUBSET kc /\ j IN kc /\
       j = laurent_coeffmap (rational_field,l) g (modular_jq rational_field) /\
       ring_automorphism (subring_generated (laurent_field l) kc) aut /\
       aut j = laurent_coeffmap (rational_field,l) g
                (laurent_qexpand rational_field p (modular_jq rational_field))
                  /\
       valuation_subring (subring_generated (laurent_field l) kc) w /\
       (!f. f IN kc
            ==> (f IN w <=>
                 ?x y. x IN ring_carrier(powser_ring a (:1)) /\
                       y IN ring_carrier(powser_ring a (:1)) /\
                       ~(ring_coset a m o y =
                         ring_0(powser_ring (quotient_ring a m) (:1))) /\
                       ring_mul (laurent_field l) f (laurent_embed l (h o y)) =
                       laurent_embed l (h o x)))
       ==> ?red. ring_homomorphism
                  (subring_generated (laurent_field l) w,
                   laurent_field(quotient_ring a m)) red /\
                 ring_kernel(subring_generated (laurent_field l) w,
                             laurent_field(quotient_ring a m)) red =
                 {f | f IN w /\ (f = ring_0(laurent_field l) \/
                                 ~(ring_inv (laurent_field l) f IN w))} /\
                 (!x. x IN kc ==> aut x IN kc) /\
                 j IN w /\ aut j IN w /\
                 red j = modular_jq (quotient_ring a m) /\
                 red (aut j) = ring_pow (laurent_field (quotient_ring a m))
                                 (modular_jq (quotient_ring a m)) p /\
                 (!c. c IN ring_carrier a
                      ==> laurent_const l (h c) IN w /\
                          red (laurent_const l (h c)) =
                          laurent_const (quotient_ring a m) (ring_coset a m
                            c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal a (m:B->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism(a,l) (h:B->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(a,l) (h:B->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(l:C ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `field(quotient_ring a (m:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `kc subring_of laurent_field(l:C ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(?x y. x IN ring_carrier(powser_ring a (:1)) /\
             y IN ring_carrier(powser_ring a (:1)) /\
             ~(ring_coset a m o y =
               ring_0(powser_ring (quotient_ring a m) (:1))) /\
             ring_mul (laurent_field l) j (laurent_embed l ((h:B->C) o y)) =
             laurent_embed l (h o x) /\
             ring_div (laurent_field (quotient_ring a m))
               (laurent_embed (quotient_ring a m) (ring_coset a m o x))
               (laurent_embed (quotient_ring a m) (ring_coset a m o y)) =
             modular_jq (quotient_ring a (m:B->bool))) /\
      (?x y. x IN ring_carrier(powser_ring a (:1)) /\
             y IN ring_carrier(powser_ring a (:1)) /\
             ~(ring_coset a m o y =
               ring_0(powser_ring (quotient_ring a m) (:1))) /\
             ring_mul (laurent_field l) (aut j)
               (laurent_embed l ((h:B->C) o y)) =
             laurent_embed l (h o x) /\
             ring_div (laurent_field (quotient_ring a m))
               (laurent_embed (quotient_ring a m) (ring_coset a m o x))
               (laurent_embed (quotient_ring a m) (ring_coset a m o y)) =
             ring_pow (laurent_field (quotient_ring a m))
               (modular_jq (quotient_ring a (m:B->bool))) p)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC
        EXISTS_POWSER_COEFFEMB_JQ_MUL_EQ_AND_DIV_EQ_JQ_MOD_C_AND_QEXPAND THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x0:(1->num)->B` (X_CHOOSE_THEN `y0:(1->num)->B`
        STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `x1:(1->num)->B` (X_CHOOSE_THEN `y1:(1->num)->B`
        STRIP_ASSUME_TAC))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in is_eq c &&
      (let f,_ = strip_comb(rhs c) in
       is_const f && fst(dest_const f) = "laurent_coeffmap")))) THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(powser_ring a (:1))
          ==> (~(ring_coset a m o y =
                 ring_0(powser_ring (quotient_ring a m) (:1))) <=>
               ?n. ~(coeff n y IN (m:B->bool)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[POWSER1_RING_COSET_EQ_0; NOT_FORALL_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. f IN kc
          ==> (f IN w <=>
               ?x y. x IN ring_carrier(powser_ring a (:1)) /\
                     y IN ring_carrier(powser_ring a (:1)) /\
                     (?n. ~(coeff n y IN (m:B->bool))) /\
                     ring_mul (laurent_field l) f
                       (laurent_embed l ((h:B->C) o y)) =
                     laurent_embed l (h o x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `f:((1->num)->C)#((1->num)->C)->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN EQ_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->B`
        (X_CHOOSE_THEN `y:(1->num)->B` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`x:(1->num)->B`; `y:(1->num)->B`] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:C ring`; `a:B ring`; `h:B->C`; `m:B->bool`;
                   `kc:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                   `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
      VALUATION_SUBRING_POWSER_PRESENTATION_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:C ring`; `a:B ring`; `h:B->C`; `m:B->bool`;
                   `kc:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                   `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
      VALUATION_SUBRING_POWSER_PRESENTATION_RESIDUE_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `red:(((1->num)->C)#((1->num)->C)->bool)->
                   (((1->num)->B->bool)#((1->num)->B->bool)->bool)` THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
      `!x. x IN (kc:(((1->num)->C)#((1->num)->C)->bool)->bool) ==>
        ((aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C
          )->bool)) x) IN kc` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_automorphism (subring_generated (laurent_field l) kc)
          (aut:(((1->num)->C)#((1->num)->C)->bool)->
               (((1->num)->C)#((1->num)->C)->bool))` THEN
      ASM_SIMP_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms;
                   ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `j IN (w:(((1->num)->C)#((1->num)->C)->bool)->bool) /\
                  aut j IN w` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_div (laurent_field (quotient_ring a m))
          (laurent_embed (quotient_ring a m) (ring_coset a m o x0))
          (laurent_embed (quotient_ring a (m:B->bool)) (ring_coset a m o y0))`
            THEN
      CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
                      ASM_REWRITE_TAC[]];
      TRANS_TAC EQ_TRANS
       `ring_div (laurent_field (quotient_ring a m))
          (laurent_embed (quotient_ring a m) (ring_coset a m o x1))
          (laurent_embed (quotient_ring a (m:B->bool)) (ring_coset a m o y1))`
            THEN
      CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
                      ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:B->C) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_const l ((h:B->C) c) IN kc` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (laurent_const l) (ring_carrier l) SUBSET
                   (kc:(((1->num)->C)#((1->num)->C)->bool)->bool)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d. d IN ring_carrier a
          ==> poly_const a d IN ring_carrier(powser_ring a (:1)) /\
              (h:B->C) o (poly_const a d:(1->num)->B) = poly_const l (h d) /\
              ring_coset a m o (poly_const a d:(1->num)->B) =
              poly_const (quotient_ring a m) (ring_coset a (m:B->bool) d)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `a:B ring` THEN
        ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
        REWRITE_TAC[FUN_EQ_THM; o_THM; poly_const] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
        GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `mm:1->num` THEN
        REWRITE_TAC[o_THM; poly_const] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 a IN (m:B->bool))` ASSUME_TAC THENL
     [UNDISCH_TAC `maximal_ideal a (m:B->bool)` THEN
      SIMP_TAC[maximal_ideal; PROPER_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?n. ~(coeff n (poly_const a (ring_1 a)) IN (m:B->bool))`
    ASSUME_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[coeff; poly_const; monomial_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_coset a m o poly_const a (ring_1 a) =
        ring_0(powser_ring (quotient_ring a (m:B->bool)) (:1)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_embed l ((h:B->C) o poly_const a (ring_1 a)) =
      ring_1(laurent_field l) /\
      laurent_embed l (h o poly_const a c) = laurent_const l (h c)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(h:B->C)(ring_1 a) = ring_1 l` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
        `laurent_const l (ring_1 l) = ring_1(laurent_field(l:C ring))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_SIMP_TAC[LAURENT_CONST];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_1; GSYM laurent_const];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const l ((h:B->C) c) IN ring_carrier(laurent_field l)`
    ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_CONST]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`poly_const a (c:B):(1->num)->B`;
                            `poly_const a (ring_1 a:B):(1->num)->B`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID];
      DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_div (laurent_field (quotient_ring a m))
        (laurent_embed (quotient_ring a m) (ring_coset a m o poly_const a c))
        (laurent_embed (quotient_ring a (m:B->bool))
           (ring_coset a m o poly_const a (ring_1 a)))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; GSYM laurent_const] THEN
    SUBGOAL_THEN
      `ring_coset a m (ring_1 a) = ring_1(quotient_ring a (m:B->bool))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset a m c IN ring_carrier(quotient_ring a (m:B->bool))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `a:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const (quotient_ring a m) (ring_1(quotient_ring a m)) =
      ring_1(laurent_field(quotient_ring a (m:B->bool)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_DIV_1 THEN ASM_SIMP_TAC[LAURENT_CONST]) in
  let qh_cq_part3 = prove
   (`!p (l:C ring) (a:B ring) (h:B->C) (g:real->C) m kc aut j w.
       prime p /\ field l /\ ring_char l = 0 /\
       ring_homomorphism(rational_field,l) g /\
       DVR a /\ field_of_fractions (a,l) h /\
       maximal_ideal a m /\ ring_of_num a p IN m /\
       kc subfield_of laurent_field l /\
       IMAGE (laurent_const l) (ring_carrier l) SUBSET kc /\ j IN kc /\
       j = laurent_coeffmap (rational_field,l) g (modular_jq rational_field) /\
       ring_automorphism (subring_generated (laurent_field l) kc) aut /\
       (!c. c IN ring_carrier l ==> aut(laurent_const l c) = laurent_const l
         c) /\
       aut j = laurent_coeffmap (rational_field,l) g
                (laurent_qexpand rational_field p (modular_jq rational_field))
                  /\
       valuation_subring (subring_generated (laurent_field l) kc) w /\
       (!f. f IN kc
            ==> (f IN w <=>
                 ?x y. x IN ring_carrier(powser_ring a (:1)) /\
                       y IN ring_carrier(powser_ring a (:1)) /\
                       ~(ring_coset a m o y =
                         ring_0(powser_ring (quotient_ring a m) (:1))) /\
                       ring_mul (laurent_field l) f (laurent_embed l (h o y)) =
                       laurent_embed l (h o x)))
       ==> !P. P IN ring_carrier(poly_ring a (:1)) /\
               ~(ring_coset a m o P =
                 ring_0(poly_ring (quotient_ring a m) (:1)))
               ==> poly_extend (a,laurent_field l) (laurent_const l o h)
                     (\v. j) P IN {f | f IN kc /\ aut f IN w} /\
                   ring_inv (laurent_field l)
                     (poly_extend (a,laurent_field l) (laurent_const l o h)
                       (\v. j) P) IN {f | f IN kc /\ aut f IN w}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `l:C ring`; `a:B ring`; `h:B->C`; `g:real->C`;
                   `m:B->bool`;
                   `kc:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                   `aut:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)`;
                   `j:((1->num)->C)#((1->num)->C)->bool`;
                   `w:(((1->num)->C)#((1->num)->C)->bool)->bool`] qh_cq_red)
                     THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `red:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->B->bool)#((1->num)->B->bool)->bool)` STRIP_ASSUME_TAC)
            THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in is_eq c &&
      (let f,_ = strip_comb(rhs c) in
       is_const f && fst(dest_const f) = "laurent_coeffmap")))) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in is_forall c &&
      (let b = snd(dest_forall c) in is_imp b && is_iff(rand b)))) THEN
    X_GEN_TAC `P:(1->num)->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal a (m:B->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(a,l) (h:B->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier a ==> (h:B->C) c IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(l:C ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `field(quotient_ring a (m:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `kc subring_of laurent_field(l:C ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `w subring_of laurent_field(l:C ring) /\
      (w:(((1->num)->C)#((1->num)->C)->bool)->bool) SUBSET kc`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `valuation_subring (subring_generated (laurent_field l) kc)
          (w:(((1->num)->C)#((1->num)->C)->bool)->bool)` THEN
      ASM_SIMP_TAC[valuation_subring; SUBRING_OF_SUBRING_GENERATED_SUBRING_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!d. (P:(1->num)->B) d IN ring_carrier a` ASSUME_TAC THENL
     [UNDISCH_TAC `(P:(1->num)->B) IN ring_carrier(poly_ring a (:1))` THEN
      SIMP_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier a ==> laurent_const l ((h:B->C) c) IN kc`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `IMAGE (laurent_const l) (ring_carrier l) SUBSET
                   (kc:(((1->num)->C)#((1->num)->C)->bool)->bool)` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(a,laurent_field l) (laurent_const l o (h:B->C))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:C ring` THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier a
          ==> (aut:(((1->num)->C)#((1->num)->C)->bool)->
                   (((1->num)->C)#((1->num)->C)->bool))
                (laurent_const l ((h:B->C) c)) = laurent_const l (h c)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_SIMP_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t x. t subring_of laurent_field l /\ x IN t /\
            (!c. c IN ring_carrier a ==> laurent_const l ((h:B->C) c) IN t)
            ==> poly_extend (a,laurent_field l) (laurent_const l o h)
                  (\v. x) (P:(1->num)->B) IN t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_EXTEND_IN_SUBRING THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    ABBREV_TAC
      `pj = poly_extend (a,laurent_field l) (laurent_const l o (h:B->C))
                       (\v. j) (P:(1->num)->B)` THEN
    ABBREV_TAC
      `pa = poly_extend (a,laurent_field l) (laurent_const l o (h:B->C))
                       (\v.
                         (aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num
                           )->C)#((1->num)->C)->bool)) j) (P:(1->num)->B)` THEN
    SUBGOAL_THEN
     `pj IN kc /\ pa IN kc /\
      (pa:((1->num)->C)#((1->num)->C)->bool) IN w`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["pj"; "pa"] THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(subring_generated (laurent_field l) kc,
                        subring_generated (laurent_field l) kc)
        (aut:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->C)#((1->num)->C)->bool))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subring_generated (laurent_field l) kc) =
      (kc:(((1->num)->C)#((1->num)->C)->bool)->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(a,subring_generated (laurent_field l) kc)
        (laurent_const l o (h:B->C))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; SUBSET; FORALL_IN_IMAGE;
                   o_THM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:C ring` THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN kc
          ==> poly_extend (a,subring_generated (laurent_field l) kc)
                (laurent_const l o (h:B->C)) (\v. x) (P:(1->num)->B) =
              poly_extend (a,laurent_field l) (laurent_const l o h) (\v. x) P`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
      EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `red(pa:((1->num)->C)#((1->num)->C)->bool) =
      poly_extend (quotient_ring a m,laurent_field(quotient_ring a m))
        (laurent_const (quotient_ring a m))
        (\v. ring_pow (laurent_field (quotient_ring a m))
               (modular_jq (quotient_ring a m)) p)
        (ring_coset a (m:B->bool) o (P:(1->num)->B))`
    ASSUME_TAC THENL
     [EXPAND_TAC "pa" THEN
      MP_TAC(ISPECL [`a:B ring`; `laurent_field(l:C ring)`;
                     `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                     `laurent_const l o (h:B->C)`; `(:1)`;
                     `\v:1. (aut:(((1->num)->C)#((1->num)->C)->bool)->
                                (((1->num)->C)#((1->num)->C)->bool)) j`;
                     `P:(1->num)->B`]
        POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                     CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                     FORALL_IN_IMAGE; o_THM; IN_UNIV] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:C ring` THEN
        ASM_SIMP_TAC[LAURENT_CONST];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`a:B ring`;
        `subring_generated (laurent_field (l:C ring)) w`;
                     `laurent_field(quotient_ring a (m:B->bool))`;
                     `laurent_const l o (h:B->C)`; `(:1)`;
                     `\v:1. (aut:(((1->num)->C)#((1->num)->C)->bool)->
                                (((1->num)->C)#((1->num)->C)->bool)) j`;
                     `red:(((1->num)->C)#((1->num)->C)->bool)->
                          (((1->num)->B->bool)#((1->num)->B->bool)->bool)`;
                     `P:(1->num)->B`]
        POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                     CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                     FORALL_IN_IMAGE; o_THM; IN_UNIV] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:C ring` THEN
        ASM_SIMP_TAC[LAURENT_CONST];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`a:B ring`; `quotient_ring a (m:B->bool)`;
                     `laurent_field(quotient_ring a (m:B->bool))`;
                     `ring_coset a (m:B->bool)`;
                     `laurent_const(quotient_ring a (m:B->bool))`;
                     `\v:1. ring_pow (laurent_field (quotient_ring a m))
                              (modular_jq (quotient_ring a (m:B->bool))) p`;
                     `P:(1->num)->B`]
        POLY_EXTEND_COMPOSE_COEFFS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; LAURENT_CONST];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`a:B ring`; `laurent_field(quotient_ring a (m:B->bool))`;
                     `(:1)`] POLY_EXTEND_EQ) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[o_THM; IN_UNIV; RING_POW; MODULAR_JQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `(aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C
        )->bool))(pj:((1->num)->C)#((1->num)->C)->bool) = pa`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["pj"; "pa"] THEN
      MP_TAC(ISPECL [`a:B ring`;
        `subring_generated (laurent_field (l:C ring)) kc`;
                     `subring_generated (laurent_field (l:C ring)) kc`;
                     `laurent_const l o (h:B->C)`; `(:1)`;
                     `\v:1. (j:((1->num)->C)#((1->num)->C)->bool)`;
                     `aut:(((1->num)->C)#((1->num)->C)->bool)->
                          (((1->num)->C)#((1->num)->C)->bool)`;
                     `P:(1->num)->B`]
        POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_extend (a,subring_generated (laurent_field l) kc)
          (aut o laurent_const l o (h:B->C)) (aut o (\v:1. j)) P =
        poly_extend (a,subring_generated (laurent_field l) kc)
          (laurent_const l o h) (\v. aut j) P`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`a:B ring`;
         `subring_generated (laurent_field (l:C ring)) kc`;
                       `(:1)`] POLY_EXTEND_EQ) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[o_THM; IN_UNIV];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(red(pa:((1->num)->C)#((1->num)->C)->bool) =
        ring_0(laurent_field(quotient_ring a (m:B->bool))))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC MODULAR_JQ_POW_CHAR_POLY_EXTEND_NONZERO THEN
      ASM_SIMP_TAC[RING_CHAR_QUOTIENT_RING_MAXIMAL_IDEAL_NUM] THEN
      MP_TAC(ISPECL [`poly_ring (a:B ring) (:1)`;
                     `poly_ring (quotient_ring a (m:B->bool)) (:1)`;
                     `\q:(1->num)->B. ring_coset a (m:B->bool) o q`;
                     `P:(1->num)->B`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS;
         RING_HOMOMORPHISM_RING_COSET];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(pa = ring_0(laurent_field l)) /\
      ring_inv (laurent_field l) pa IN
      (w:(((1->num)->C)#((1->num)->C)->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(red(pa:((1->num)->C)#((1->num)->C)->bool) =
          ring_0(laurent_field(quotient_ring a (m:B->bool))))` THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(pa:((1->num)->C)#((1->num)->C)->bool) IN
        ring_kernel(subring_generated (laurent_field l) w,
                    laurent_field(quotient_ring a (m:B->bool))) red`
      MP_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM]; REWRITE_TAC[ring_kernel;
         IN_ELIM_THM]] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(pj = ring_0(laurent_field(l:C ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(pa = ring_0(laurent_field(l:C ring)))` THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> rand(concl th) = `pa:((1->num)->C)#((1->num)->C)->bool`)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) kc`;
                     `subring_generated (laurent_field (l:C ring)) kc`;
                     `aut:(((1->num)->C)#((1->num)->C)->bool)->
                          (((1->num)->C)#((1->num)->C)->bool)`]
        RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (laurent_field l) pj =
      ring_inv (subring_generated (laurent_field l) kc)
        (pj:((1->num)->C)#((1->num)->C)->bool)`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_INV_SUBRING_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) kc`;
                   `subring_generated (laurent_field (l:C ring)) kc`;
                   `aut:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)`]
      RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `pj:((1->num)->C)#((1->num)->C)->bool`) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `field(subring_generated (laurent_field l)
                     (kc:(((1->num)->C)#((1->num)->C)->bool)->bool))`
      MP_TAC THENL
       [ASM_SMT_TAC[subfield_of]; ALL_TAC] THEN
      SIMP_TAC[FIELD_UNIT] THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_INV_SUBRING_GENERATED]) in
  let qh_cq_part2 = prove
   (`!p (l:C ring) (a:B ring) (h:B->C) (g:real->C) m kc aut j w.
       prime p /\ field l /\ ring_char l = 0 /\
       ring_homomorphism(rational_field,l) g /\
       DVR a /\ field_of_fractions (a,l) h /\
       maximal_ideal a m /\ ring_of_num a p IN m /\
       kc subfield_of laurent_field l /\
       IMAGE (laurent_const l) (ring_carrier l) SUBSET kc /\ j IN kc /\
       j = laurent_coeffmap (rational_field,l) g (modular_jq rational_field) /\
       ring_automorphism (subring_generated (laurent_field l) kc) aut /\
       aut j = laurent_coeffmap (rational_field,l) g
                (laurent_qexpand rational_field p (modular_jq rational_field))
                  /\
       valuation_subring (subring_generated (laurent_field l) kc) w /\
       (!f. f IN kc
            ==> (f IN w <=>
                 ?x y. x IN ring_carrier(powser_ring a (:1)) /\
                       y IN ring_carrier(powser_ring a (:1)) /\
                       ~(ring_coset a m o y =
                         ring_0(powser_ring (quotient_ring a m) (:1))) /\
                       ring_mul (laurent_field l) f (laurent_embed l (h o y)) =
                       laurent_embed l (h o x)))
       ==> ~({f | f IN kc /\ aut f IN w} = w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `l:C ring`; `a:B ring`; `h:B->C`; `g:real->C`;
                   `m:B->bool`;
                   `kc:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                   `aut:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)`;
                   `j:((1->num)->C)#((1->num)->C)->bool`;
                   `w:(((1->num)->C)#((1->num)->C)->bool)->bool`] qh_cq_red)
                     THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `red:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->B->bool)#((1->num)->B->bool)->bool)` STRIP_ASSUME_TAC)
            THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in is_eq c &&
      (let f,_ = strip_comb(rhs c) in
       is_const f && fst(dest_const f) = "laurent_coeffmap")))) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in is_forall c &&
      (let b = snd(dest_forall c) in is_imp b && is_iff(rand b)))) THEN
    SUBGOAL_THEN `ring_ideal a (m:B->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(a,l) (h:B->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier a ==> (h:B->C) c IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(l:C ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `field(quotient_ring a (m:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `kc subring_of laurent_field(l:C ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `w subring_of laurent_field(l:C ring) /\
      (w:(((1->num)->C)#((1->num)->C)->bool)->bool) SUBSET kc`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `valuation_subring (subring_generated (laurent_field l) kc)
          (w:(((1->num)->C)#((1->num)->C)->bool)->bool)` THEN
      ASM_SIMP_TAC[valuation_subring; SUBRING_OF_SUBRING_GENERATED_SUBRING_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subring_generated (laurent_field l) kc) =
      (kc:(((1->num)->C)#((1->num)->C)->bool)->bool) /\
      ring_carrier(subring_generated (laurent_field l) w) =
      (w:(((1->num)->C)#((1->num)->C)->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(subring_generated (laurent_field l) kc,
                        subring_generated (laurent_field l) kc)
        (aut:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->C)#((1->num)->C)->bool))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?gi. ring_homomorphism(subring_generated (laurent_field l) kc,
                             subring_generated (laurent_field l) kc) gi /\
           (!x. x IN kc ==> gi(aut x) = x) /\
           (!y. y IN kc ==>
                (aut:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool)) (gi y) = y)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_automorphism (subring_generated (laurent_field l) kc)
          (aut:(((1->num)->C)#((1->num)->C)->bool)->
               (((1->num)->C)#((1->num)->C)->bool))` THEN
      ASM_REWRITE_TAC[ring_automorphism; ring_isomorphism;
        ring_isomorphisms] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(gi:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) j IN kc /\ gi j IN w`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `hh = ring_sub (laurent_field l)
             (ring_pow (laurent_field l)
               ((gi:(((1->num)->C)#((1->num)->C)->bool)->
                    (((1->num)->C)#((1->num)->C)->bool)) j) p) j` THEN
    SUBGOAL_THEN `(hh:((1->num)->C)#((1->num)->C)->bool) IN w` ASSUME_TAC THENL
     [EXPAND_TAC "hh" THEN ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hh:((1->num)->C)#((1->num)->C)->bool) IN kc` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `aut(hh:((1->num)->C)#((1->num)->C)->bool) =
      ring_sub (laurent_field l) (ring_pow (laurent_field l) j p) (aut j)`
    ASSUME_TAC THENL
     [
      MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) kc`;
                     `subring_generated (laurent_field (l:C ring)) kc`;
                     `aut:(((1->num)->C)#((1->num)->C)->bool)->
                          (((1->num)->C)#((1->num)->C)->bool)`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) kc`;
                     `subring_generated (laurent_field (l:C ring)) kc`;
                     `aut:(((1->num)->C)#((1->num)->C)->bool)->
                          (((1->num)->C)#((1->num)->C)->bool)`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED;
        RING_POW_SUBRING_GENERATED] THEN
      REPEAT STRIP_TAC THEN EXPAND_TAC "hh" THEN ASM_SIMP_TAC[IN_SUBRING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C
       )->bool))(hh:((1->num)->C)#((1->num)->C)->bool) IN
         (w:(((1->num)->C)#((1->num)->C)->bool)->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x y. x IN w /\ y IN w
            ==> red(ring_sub (laurent_field l) x y) =
                ring_sub (laurent_field(quotient_ring a (m:B->bool)))
                  (red x) (red y)) /\
      (!x n. x IN w
             ==> red(ring_pow (laurent_field l) x n) =
                 ring_pow (laurent_field(quotient_ring a (m:B->bool)))
                   (red (x:((1->num)->C)#((1->num)->C)->bool)) n) /\
      (!x. x IN w
           ==> red x IN ring_carrier(laurent_field(quotient_ring a m)))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) w`;
                     `laurent_field(quotient_ring a (m:B->bool))`;
                     `red:(((1->num)->C)#((1->num)->C)->bool)->
                          (((1->num)->B->bool)#((1->num)->B->bool)->bool)`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) w`;
                     `laurent_field(quotient_ring a (m:B->bool))`;
                     `red:(((1->num)->C)#((1->num)->C)->bool)->
                          (((1->num)->B->bool)#((1->num)->B->bool)->bool)`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED;
        RING_POW_SUBRING_GENERATED] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN (w:(((1->num)->C)#((1->num)->C)->bool)->bool)
          ==> (x IN ring_kernel(subring_generated (laurent_field (l:C ring)) w,
                                laurent_field(quotient_ring a m))
                                  (red:(((1->num)->C)#((1->num)->C)->bool)->(((
                                    1->num)->B->bool)#((1->num)->B->bool)->bool
                                      )) <=>
               red x = ring_0(laurent_field(quotient_ring a (m:B->bool))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(red:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->B->bool)#((1->num
       )->B->bool)->bool))((aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num
         )->C)#((1->num)->C)->bool))(hh:((1->num)->C)#((1->num)->C)->bool)) =
      ring_0(laurent_field(quotient_ring a (m:B->bool)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_POW] THEN MATCH_MP_TAC RING_SUB_REFL THEN
      ASM_SIMP_TAC[RING_POW; MODULAR_JQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rand(lhs(concl th)) = `hh:((1->num)->C)#((1->num)->C)->bool` &&
      is_var(rator(lhs(concl th))))) THEN
    SUBGOAL_THEN
     `red(hh:((1->num)->C)#((1->num)->C)->bool) =
      ring_0(laurent_field(quotient_ring a (m:B->bool)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(hh:((1->num)->C)#((1->num)->C)->bool) IN
        ring_kernel(subring_generated (laurent_field l) w,
                    laurent_field(quotient_ring a (m:B->bool))) red`
      MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `hh = ring_0(laurent_field(l:C ring))` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C
         )->bool))(hh:((1->num)->C)#((1->num)->C)->bool) IN
        ring_kernel(subring_generated (laurent_field (l:C ring)) w,
                    laurent_field(quotient_ring a (m:B->bool)))
                      (red:(((1->num)->C)#((1->num)->C)->bool)->(((1->num
                        )->B->bool)#((1->num)->B->bool)->bool))`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `~((aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C
         )->bool))(hh:((1->num)->C)#((1->num)->C)->bool) =
          ring_0(laurent_field (l:C ring)))`
      ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(hh = ring_0(laurent_field(l:C ring)))` THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `hh = (gi:(((1->num)->C)#((1->num)->C)->bool)->
                  (((1->num)->C)#((1->num)->C)->bool)) (aut hh)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) kc`;
                       `subring_generated (laurent_field (l:C ring)) kc`;
                       `gi:(((1->num)->C)#((1->num)->C)->bool)->
                           (((1->num)->C)#((1->num)->C)->bool)`]
          RING_HOMOMORPHISM_0) THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `field(subring_generated (laurent_field l)
               (kc:(((1->num)->C)#((1->num)->C)->bool)->bool))`
      ASSUME_TAC THENL [ASM_SMT_TAC[subfield_of]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_inv (laurent_field l)
          (aut(hh:((1->num)->C)#((1->num)->C)->bool)) =
        aut(ring_inv (laurent_field l) hh)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_inv (laurent_field l) (hh:((1->num)->C)#((1->num)->C)->bool) =
          ring_inv (subring_generated (laurent_field l) kc) hh /\
          ring_inv (laurent_field l)
            ((aut:(((1->num)->C)#((1->num)->C)->bool)->
                  (((1->num)->C)#((1->num)->C)->bool)) hh) =
          ring_inv (subring_generated (laurent_field l) kc) (aut hh)`
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [CONJ_TAC THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC RING_INV_SUBRING_GENERATED THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`subring_generated (laurent_field (l:C ring)) kc`;
                       `subring_generated (laurent_field (l:C ring)) kc`;
                       `aut:(((1->num)->C)#((1->num)->C)->bool)->
                            (((1->num)->C)#((1->num)->C)->bool)`]
          RING_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBRING_GENERATED];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_inv (laurent_field l) (hh:((1->num)->C)#((1->num)->C)->bool) IN kc`
      ASSUME_TAC THENL [ASM_SMT_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `z =
       (red:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->B->bool)#((1->num
         )->B->bool)->bool))((gi:(((1->num)->C)#((1->num)->C)->bool)->
                 (((1->num)->C)#((1->num)->C)->bool)) j)` THEN
    SUBGOAL_THEN
     `z IN ring_carrier(laurent_field(quotient_ring a (m:B->bool))) /\
      ring_pow (laurent_field(quotient_ring a m)) z p =
      modular_jq(quotient_ring a m)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [EXPAND_TAC "z" THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
      UNDISCH_TAC
       `red(hh:((1->num)->C)#((1->num)->C)->bool) =
        ring_0(laurent_field(quotient_ring a (m:B->bool)))` THEN
      EXPAND_TAC "hh" THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; MODULAR_JQ];
      ALL_TAC] THEN
    MP_TAC(ISPEC `quotient_ring a (m:B->bool)` LAURENT_ORD_MODULAR_JQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(z = ring_0(laurent_field(quotient_ring a (m:B->bool))))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_pow (laurent_field(quotient_ring a m)) z p =
        modular_jq(quotient_ring a (m:B->bool))` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_ring a (m:B->bool)`;
                   `z:((1->num)->B->bool)#((1->num)->B->bool)->bool`;
                   `p:num`] LAURENT_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&p * --(laurent_ord (quotient_ring a (m:B->bool)) z) = &1`
    MP_TAC THENL
     [ASM_REWRITE_TAC[INT_MUL_RNEG] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[INT_NEG_NEG];
      ALL_TAC] THEN
    REWRITE_TAC[INT_MUL_EQ_1; INT_OF_NUM_EQ] THEN
    ASM_SMT_TAC[PRIME_1; INT_ARITH `!n. ~(&n:int = --(&1))`]) in
  prove
 (`!p (l:C ring) (a:B ring) (h:B->C) (g:real->C) m kc aut j.
     prime p /\ field l /\ ring_char l = 0 /\
     ring_homomorphism(rational_field,l) g /\
     DVR a /\ field_of_fractions (a,l) h /\
     maximal_ideal a m /\ ring_of_num a p IN m /\
     kc subfield_of laurent_field l /\
     IMAGE (laurent_const l) (ring_carrier l) SUBSET kc /\ j IN kc /\
     j = laurent_coeffmap (rational_field,l) g (modular_jq rational_field) /\
     ring_automorphism (subring_generated (laurent_field l) kc) aut /\
     (!c. c IN ring_carrier l ==> aut(laurent_const l c) = laurent_const l c) /\
     aut j = laurent_coeffmap (rational_field,l) g
              (laurent_qexpand rational_field p (modular_jq rational_field))
     ==> (!b. b IN kc
              ==> (b IN ring_carrier
                      (two_chart_chart_alg
                        (a,subring_generated (laurent_field l) kc)
                        (laurent_const l o h) {j}) <=>
                   aut b IN ring_carrier
                      (two_chart_chart_alg
                        (a,subring_generated (laurent_field l) kc)
                        (laurent_const l o h) {j}))) /\
         (!w. valuation_subring (subring_generated (laurent_field l) kc) w /\
              (!f. f IN kc
                   ==> (f IN w <=>
                        ?x y. x IN ring_carrier(powser_ring a (:1)) /\
                              y IN ring_carrier(powser_ring a (:1)) /\
                              ~(ring_coset a m o y =
                                ring_0(powser_ring (quotient_ring a m) (:1))) /\
                              ring_mul (laurent_field l) f
                                (laurent_embed l (h o y)) =
                              laurent_embed l (h o x)))
              ==> ~({f | f IN kc /\ aut f IN w} = w) /\
                  (!P. P IN ring_carrier(poly_ring a (:1)) /\
                       ~(ring_coset a m o P =
                         ring_0(poly_ring (quotient_ring a m) (:1)))
                       ==> poly_extend (a,laurent_field l) (laurent_const l o h)
                             (\v. j) P IN {f | f IN kc /\ aut f IN w} /\
                           ring_inv (laurent_field l)
                             (poly_extend (a,laurent_field l)
                               (laurent_const l o h) (\v. j) P) IN
                           {f | f IN kc /\ aut f IN w}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `l:C ring`; `a:B ring`; `h:B->C`; `g:real->C`;
                   `kc:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                   `aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((
                     1->num)->C)->bool)`;
                   `j:((1->num)->C)#((1->num)->C)->bool`] qh_cq_part1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field_of_fractions;
       ring_monomorphism];
      DISCH_THEN ACCEPT_TAC];
    X_GEN_TAC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN
      STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`p:num`; `l:C ring`; `a:B ring`; `h:B->C`; `g:real->C`;
       `m:B->bool`;
                   `kc:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                   `aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((
                     1->num)->C)->bool)`;
                   `j:((1->num)->C)#((1->num)->C)->bool`;
                     `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
                       qh_cq_part2);
      MP_TAC(ISPECL [`p:num`; `l:C ring`; `a:B ring`; `h:B->C`; `g:real->C`;
        `m:B->bool`;
                   `kc:(((1->num)->C)#((1->num)->C)->bool)->bool`;
                   `aut:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((
                     1->num)->C)->bool)`;
                   `j:((1->num)->C)#((1->num)->C)->bool`;
                     `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
                       qh_cq_part3)] THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

the_interface := modcurve_chartalgqexp_saved_interface;;
