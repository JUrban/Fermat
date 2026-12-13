(* ========================================================================= *)
(* Basic facts for fibre models of the modular curve X_0(N) at a place:      *)
(* three general lemmas (integral closures in a subring that generates a     *)
(* field are integrally closed; integrality over a ring with one adjoined    *)
(* generator by monic bivariate polynomials; elements of a generated         *)
(* subfield are fractions), then the facts on the two affine bases (finite   *)
(* and at infinity), the localized ring of the reduction and its             *)
(* homomorphism, and fractions in the reduced function field that the        *)
(* fibre-model existence theorems build on. No new definitions.              *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

let modcurve_fmbasics_saved_interface = !the_interface;;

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
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/agm.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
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
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_eqfull.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modredlockernelinv.ml";;
needs "FLT/modcurve_charpredval.ml";;
needs "FLT/modcurve_fibremodel.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integrality over a ring with one adjoined generator g: y is a root of     *)
(* a monic polynomial in y whose coefficients are polynomials in g.          *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_ADJOIN_EQ_BIVARIATE_MONIC = prove
 (`!(r:A ring) (l:B ring) (c:A->B) g y.
        ring_homomorphism(r,l) c /\ g IN ring_carrier l
        ==> (integral_element
              (subring_generated l (IMAGE c (ring_carrier r) UNION {g}),l)
              I y <=>
             y IN ring_carrier l /\
             ?P. P IN ring_carrier(poly_ring (poly_ring r (:1)) (:1)) /\
                 monic (poly_ring r (:1)) P /\
                 poly_extend (poly_ring r (:1),l)
                   (poly_extend (r,l) c (\u:1. g)) (\u:1. y) P =
                 ring_0 l)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = poly_extend (r,l) (c:A->B) (\u:1. g)` THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring r (:1),l) (E:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated l (IMAGE c (ring_carrier r) UNION {g:B}) =
    subring_generated l (IMAGE (E:((1->num)->A)->B)
                               (ring_carrier(poly_ring r (:1))))`
  SUBST1_TAC THENL
   [EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[IMAGE_POLY_EXTEND_1; SUBRING_GENERATED_BY_SUBRING_GENERATED]
      THEN
    AP_TERM_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s = subring_generated l (IMAGE (E:((1->num)->A)->B)
                               (ring_carrier(poly_ring r (:1))))` THEN
  SUBGOAL_THEN `IMAGE (E:((1->num)->A)->B) (ring_carrier(poly_ring r (:1)))
                subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[IMAGE_POLY_EXTEND_1; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring r (:1),s) (E:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(s,l) (I:B->B)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element (s,l) (I:B->B) y <=>
    integral_element (poly_ring r (:1),l) (E:((1->num)->A)->B) y`
  SUBST1_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `(E:((1->num)->A)->B) = I o E` SUBST1_TAC THENL
       [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
      MATCH_MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `s:B ring`; `l:B ring`;
                           `E:((1->num)->A)->B`; `I:B->B`]
                          INTEGRAL_ELEMENT_TRANS) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_carrier s =
                    IMAGE (E:((1->num)->A)->B) (ring_carrier(poly_ring r (:1)))`
      SUBST1_TAC THENL
       [EXPAND_TAC "s" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[INTEGRAL_ELEMENT_IMAGE];
      MATCH_MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `s:B ring`; `l:B ring`;
                           `E:((1->num)->A)->B`; `I:B->B`]
                          INTEGRAL_ELEMENT_INTERMEDIATE) THEN
      ASM_REWRITE_TAC[I_O_ID]];
    REWRITE_TAC[integral_element]]);;

(* ------------------------------------------------------------------------- *)
(* The base change to l of the full function field of X_0(N) over Q is       *)
(* the function field x0_function_field l N.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_BASE_CHANGE_X0_FULL_EQ_X0_FUNCTION_FIELD = prove
 (`!(l:B ring) (h:real->B) N.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(N = 0)
        ==> laurent_base_change (rational_field,l) h
              (x0_function_field_full rational_field N) =
            x0_function_field l N`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_X0_FULL_ADJOIN_JQ_PAIR; MODULAR_JQ_COEFFEMB;
               MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD;
               x0_function_field]);;

(* ------------------------------------------------------------------------- *)
(* The modular ring, the inverse of j and both affine bases lie in the       *)
(* localized ring of the reduction.                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_AFFINEBASE_SUBSET_MODULAR_LOCALIZED = prove
 (`!(l:B ring) (h:real->B) N v (k:C ring) (red:B->C).
        field l /\ ring_homomorphism(rational_field,l) h /\
        valuation_subring l v /\ field k /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0)
        ==> modular_ring l v N SUBSET modular_localized (l,k) v red N /\
            ring_inv (laurent_field l) (modular_jq l) IN
            modular_localized (l,k) v red N /\
            ring_carrier(modular_affinebase_fin l h v) SUBSET
            modular_localized (l,k) v red N /\
            ring_carrier(modular_affinebase_inf l h v) SUBSET
            modular_localized (l,k) v red N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `v subring_of (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:C ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `R = modular_ring (l:B ring) v N` THEN
  SUBGOAL_THEN
   `R subring_of laurent_field (l:B ring) /\ R SUBSET laurent_integral_coeffs l
     v`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
      MATCH_MP_TAC MODULAR_RING_SUBSET_INTEGRAL_COEFFS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_localized (l,k:C ring) v (red:B->C) N subring_of laurent_field (l:B
     ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_LOCALIZED] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated (laurent_field l) R,laurent_field k)
      (laurent_coeffmap (l:B ring,k:C ring) red)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (l:B ring)`;
                    `R:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                    `laurent_integral_coeffs (l:B ring) v`]
      SUBRING_GENERATED_IDEMPOT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (l:B ring) IN R /\ ring_1(laurent_field l) IN R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_1] THEN EXPAND_TAC "R" THEN
    REWRITE_TAC[MODULAR_RING] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l:B ring,k:C ring) red (modular_jq l) = modular_jq k /\
    laurent_coeffmap (l,k) red (ring_1(laurent_field l)) =
    ring_1(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL THEN
      EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`subring_generated (laurent_field l) (R:(((1->num)->B)#((1->num)->B)->
         bool)->bool)`;
        `laurent_field (k:C ring)`; `laurent_coeffmap (l:B ring,k:C ring) red`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `R SUBSET modular_localized (l,k) v (red:B->C) N`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER;
                IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`x:((1->num)->B)#((1->num)->B)->bool`; `ring_1(laurent_field(l:B ring))`]
       THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
    MATCH_MP_TAC RING_MUL_RID THEN ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (laurent_field l) (modular_jq l) IN
    modular_localized (l,k) v (red:B->C) N`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `modular_jq (l:B ring) IN ring_carrier(laurent_field l) /\
                  ~(modular_jq l = ring_0(laurent_field l))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ; MODULAR_JQ_NONZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1(laurent_field(l:B ring))`; `modular_jq (l:B ring)`] THEN
    ASM_SIMP_TAC[MODULAR_JQ_NONZERO] THEN
    ASM_SMT_TAC[FIELD_MUL_LINV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `modular_jbar (l:B ring) h = modular_jq l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JQ_COEFFEMB]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (laurent_const l) v SUBSET (R:(((1->num)->B)#((1->num)->B)
    ->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[MODULAR_RING] THEN
    MP_TAC(ISPECL [`laurent_field (l:B ring)`;
                   `IMAGE (laurent_const l) v UNION
                    {modular_jq (l:B ring), laurent_qexpand l N (modular_jq l)
                      }`]
      SUBRING_GENERATED_SUBSET_CARRIER) THEN
    MATCH_MP_TAC(SET_RULE
     `(s:A->bool) SUBSET c /\ s SUBSET g ==> c INTER g SUBSET t ==> s SUBSET t`)
       THEN
    REWRITE_TAC[SUBSET_UNION] THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of] o
      check (fun th -> rand(concl th) = `l:B ring`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_AFFINEBASE_FIN; MODULAR_AFFINEBASE_INF] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate jbar(q^N) is integral over the finite affine base, and      *)
(* jbar(q^N) times jbar^(-N) over the affine base at infinity.               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_JNBAR_TBAR_INTEGRAL_AFFINEBASE = prove
 (`!(l:B ring) (h:real->B) N v (c:num->num->int) d.
        field l /\ ring_homomorphism(rational_field,l) h /\ v subring_of l /\
        ~(N = 0) /\
        (!i j. d < i \/ d < j ==> c i j = &0) /\
        (!j. c (dedekind_psi N) j = if j = 0 then &1 else &0) /\
        (!i j. dedekind_psi N < i ==> c i j = &0) /\
        (!i j. N * (dedekind_psi N - i) < j ==> c i j = &0) /\
        laurent_zpoly2 rational_field c d (modular_jq rational_field)
         (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)
        ==> integral_element (modular_affinebase_fin l h v,laurent_field l) I
              (modular_jnbar l h N) /\
            integral_element (modular_affinebase_inf l h v,laurent_field l) I
              (ring_mul (laurent_field l) (modular_jnbar l h N)
                 (ring_pow (laurent_field l)
                    (ring_inv (laurent_field l) (modular_jbar l h)) N))`,
  INTRO_TAC "!l h N v c d; hl hh hv hN hcd hcn hcz hcx hphi" THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jbar (l:B ring) h = modular_jq l /\
    modular_jnbar l h N = laurent_qexpand l N (modular_jq l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFEMB;
                 MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (l:B ring) IN ring_carrier(laurent_field l) /\
    laurent_qexpand l N (modular_jq l) IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_JQ; LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_zpoly2 l c d (modular_jq l)
      (laurent_qexpand l N (modular_jq (l:B ring))) =
    ring_0(laurent_field l)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `c:num->num->int`; `d:num`; `N:num`; `1`]
      MODULAR_JQ_PHI_QEXPAND) THEN
    ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES; LAURENT_QEXPAND_1];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_ZPOLY2] THEN
  SUBGOAL_THEN
   `!z. laurent_const l (ring_of_int l z) =
        ring_of_int (laurent_field (l:B ring)) z`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `ring_carrier(subring_generated l v) = (v:B->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(subring_generated l v,laurent_field l)
        (laurent_const (l:B ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `c:num->num->int`;
                   `d:num`; `dedekind_psi N`]
      (INST_TYPE [`:((1->num)->B)#((1->num)->B)->bool`,`:B`]
        EXISTS_MONIC_BIVAR_POLY_INT_COEFFS_EXPLICIT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:(1->num)->(1->num)->B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`laurent_field (l:B ring)`; `laurent_const (l:B ring)`;
      `modular_jq (l:B ring)`;
      `laurent_qexpand l N (modular_jq (l:B ring))`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(modular_jq (l:B ring) = ring_0 (laurent_field l))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ_NONZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subring_generated l (v:B->bool)`; `laurent_field (l:B ring)`;
      `laurent_const (l:B ring)`; `P0:(1->num)->(1->num)->B`; `N:num`;
      `modular_jq (l:B ring)`; `laurent_qexpand l N (modular_jq (l:B ring))`]
     EXISTS_MONIC_EVAL2_INV_MUL_INV_POW_EQ_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC POLY_DEG_LE_COEFF THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
        REWRITE_TAC[RING_POLYNOMIAL] THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
        ASM_REWRITE_TAC[RING_POLYNOMIAL];
        X_GEN_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM NOT_LT] THEN
        MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
        MATCH_MP_TAC(MESON[RING_OF_INT_0]
         `(x:int) = &0 ==> ring_of_int (a:B ring) x = ring_0 a`) THEN
        USE_THEN "hcx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(1->num)->(1->num)->B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[MODULAR_AFFINEBASE_INF] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subring_generated l (v:B->bool)`; `laurent_field (l:B ring)`;
      `laurent_const (l:B ring)`;
      `ring_inv (laurent_field l) (modular_jq (l:B ring))`;
      `ring_mul (laurent_field l) (laurent_qexpand l N (modular_jq l))
         (ring_pow (laurent_field l)
            (ring_inv (laurent_field l) (modular_jq (l:B ring))) N)`]
     INTEGRAL_ELEMENT_ADJOIN_EQ_BIVARIATE_MONIC) THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV]; ALL_TAC] THEN
    EXISTS_TAC `Q:(1->num)->(1->num)->B` THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[MODULAR_AFFINEBASE_FIN] THEN
  MATCH_MP_TAC RING_ZPOLY2_MONIC_ROOT_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC
   [`c:num->num->int`; `d:num`; `dedekind_psi N`; `modular_jq (l:B ring)`] THEN
  ASM_REWRITE_TAC[IN_UNION; IN_INSERT] THEN
  REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of] o
    check (fun th -> rand(concl th) = `l:B ring`)) THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The localized reduction homomorphism and its values on constants,         *)
(* jbar, jbar(q^N), the inverse of jbar and jbar(q^N) times jbar^(-N).       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_RED_LOC_HOM_AFFINEBASE_VALUES = prove
 (`!(l:B ring) (h:real->B) N v (k:C ring) (red:B->C).
        field l /\ ring_homomorphism(rational_field,l) h /\
        valuation_subring l v /\ field k /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0)
        ==> ring_homomorphism
             (subring_generated (laurent_field l)
                (modular_localized (l,k) v red N),
              laurent_field k)
             (modular_red_loc_hom (l,k) v red N) /\
            (!a. a IN v
                 ==> modular_red_loc_hom (l,k) v red N (laurent_const l a) =
                     laurent_const k (red a)) /\
            modular_red_loc_hom (l,k) v red N (modular_jbar l h) =
            modular_jq k /\
            modular_red_loc_hom (l,k) v red N (modular_jnbar l h N) =
            laurent_qexpand k N (modular_jq k) /\
            modular_red_loc_hom (l,k) v red N
              (ring_inv (laurent_field l) (modular_jbar l h)) =
            ring_inv (laurent_field k) (modular_jq k) /\
            modular_red_loc_hom (l,k) v red N
              (ring_mul (laurent_field l) (modular_jnbar l h N)
                 (ring_pow (laurent_field l)
                    (ring_inv (laurent_field l) (modular_jbar l h)) N)) =
            ring_mul (laurent_field k) (laurent_qexpand k N (modular_jq k))
              (ring_pow (laurent_field k)
                 (ring_inv (laurent_field k) (modular_jq k)) N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `v subring_of (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:C ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `N:num`; `v:B->bool`; `k:C ring`;
                 `red:B->C`] MODULAR_AFFINEBASE_SUBSET_MODULAR_LOCALIZED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jbar (l:B ring) h = modular_jq l /\
    modular_jnbar l h N = laurent_qexpand l N (modular_jq l)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFEMB;
                 MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `RLH = modular_red_loc_hom (l,k) v (red:B->C) N` THEN
  ABBREV_TAC `L = modular_localized (l,k) v (red:B->C) N` THEN
  SUBGOAL_THEN `L subring_of laurent_field (l:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[MODULAR_LOCALIZED] THEN
    MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS; MODULAR_RING;
                 SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated (laurent_field l) L,laurent_field k)
      (RLH:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
        bool))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["RLH"; "L"] THEN
    REWRITE_TAC[MODULAR_LOCALIZED; MODULAR_RED_LOC_HOM] THEN
    MATCH_MP_TAC LAURENT_RED_LOC_HOMOMORPHISM THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS; MODULAR_RING;
                 SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!f. f IN modular_ring l v N
        ==> (RLH:(((1->num)->B)#((1->num)->B)->bool)->
               (((1->num)->C)#((1->num)->C)->bool)) f =
            laurent_coeffmap (l,k) red f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "RLH" THEN
    MATCH_MP_TAC MODULAR_RED_LOC_HOM_EQ_COEFF_RED THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN v ==> laurent_const l a IN modular_ring (l:B ring) v N) /\
    modular_jq l IN modular_ring l v N /\
    laurent_qexpand l N (modular_jq l) IN modular_ring l v N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; FUN_IN_IMAGE] THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[subring_of;
      SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(RLH:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
     bool))
      (modular_jq l) = modular_jq k /\
    RLH (laurent_qexpand l N (modular_jq l)) =
    laurent_qexpand k N (modular_jq k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL;
      MATCH_MP_TAC MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL] THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_CONST THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field l) L) =
    (L:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq (l:B ring) = ring_0(laurent_field l)) /\
    ~(modular_jq (k:C ring) = ring_0(laurent_field k)) /\
    modular_jq l IN ring_carrier(laurent_field l) /\
    modular_jq k IN ring_carrier(laurent_field k) /\
    laurent_qexpand l N (modular_jq l) IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_NONZERO; MODULAR_JQ; LAURENT_QEXPAND]; ALL_TAC] THEN
  ABBREV_TAC `ji = ring_inv (laurent_field l) (modular_jq (l:B ring))` THEN
  SUBGOAL_THEN
   `(ji:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field l) /\
    ring_mul (laurent_field l) (modular_jq l) ji = ring_1 (laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ji" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. ring_pow (subring_generated (laurent_field l) L) x n =
          ring_pow (laurent_field (l:B ring)) x n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (laurent_field l)
       (L:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `laurent_field (k:C ring)`;
    `RLH:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
      bool)`]
   RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL
   [`subring_generated (laurent_field l)
       (L:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `laurent_field (k:C ring)`;
    `RLH:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
      bool)`]
   RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL
   [`subring_generated (laurent_field l)
       (L:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `laurent_field (k:C ring)`;
    `RLH:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
      bool)`]
   RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(RLH:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
     bool))
      ji IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism(subring_generated (laurent_field l) L,laurent_field k)
        (RLH:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool))` THEN
    REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(RLH:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
     bool))
      ji = ring_inv (laurent_field k) (modular_jq k)`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(RLH:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->C)#((1->num)->C)->bool)) (modular_jq l) =
                  modular_jq k`)) THEN
    SUBGOAL_THEN `modular_jq (l:B ring) IN L /\
                  (ji:((1->num)->B)#((1->num)->B)->bool) IN L`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k)
        ((RLH:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->C)#((1->num)->C)->bool)) (modular_jq l)) (RLH ji) =
      RLH (ring_mul (laurent_field l) (modular_jq l) ji)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `modular_jq (l:B ring) IN L /\
                (ji:((1->num)->B)#((1->num)->B)->bool) IN L /\
                laurent_qexpand l N (modular_jq l) IN L` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field l) (ji:((1->num)->B)#((1->num)->B)->bool) N IN L`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The localized ring of the reduction lies in the function field.           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LOCALIZED_SUBSET_X0_FUNCTION_FIELD = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0)
        ==> modular_localized (l,k) v red N SUBSET
            ring_carrier(x0_function_field l N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_ring (l:B ring) v N SUBSET ring_carrier(x0_function_field l N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING; x0_function_field] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(subring_generated (laurent_field l)
        (IMAGE (laurent_const l) (ring_carrier l) UNION
         {modular_jq (l:B ring), laurent_qexpand l N (modular_jq l)}))` THEN
    REWRITE_TAC[SUBRING_SUBSET_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of] o
      check (fun th -> rand(concl th) = `l:B ring`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (l:B ring) N) subfield_of laurent_field l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[x0_function_field; SUBFIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER;
              IN_ELIM_THM] THEN
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
    `r:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
    `s:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(s = ring_0(laurent_field(l:B ring)))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(laurent_coeffmap (l:B ring,k:C ring) red (ring_0(laurent_field l)) =
        ring_0(laurent_field k))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(x0_function_field l N) /\
    s IN ring_carrier(x0_function_field l N)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field l) /\
    s IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (l:B ring)`;
                   `IMAGE (laurent_const l) (ring_carrier l) UNION
                    {modular_jq (l:B ring), laurent_qexpand l N (modular_jq l)
                      }`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[GSYM x0_function_field] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f = ring_mul (laurent_field l) r
          (ring_inv (laurent_field (l:B ring))
             (s:((1->num)->B)#((1->num)->B)->bool))`
  SUBST1_TAC THENL
   [EXPAND_TAC "r" THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN
  MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the reduced function field is a fraction of              *)
(* reductions of elements of the integral closure of an affine base          *)
(* (finite or at infinity) in the function field.                            *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;
the_interface := modcurve_fmbasics_saved_interface;;
