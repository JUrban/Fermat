(* ========================================================================== *)
(* The node-localized coefficient descent statement (stacked on              *)
(* FLT/laurentratfamily.ml).                                                 *)
(*                                                                            *)
(* The main statement:                                                       *)
(* NODE_EXISTS_MEM_FIELD_OVER_COEFFMAP_EQ_OF_RED_RESTRICT_EQ_INTEGRAL. Two   *)
(* helpers and one general lemma; no new definitions; one local copy: the    *)
(* q-expansion j(q^n) integral over k[j] (X0_JQN_INTEGRAL_OVER_JQ_SUBRING of *)
(* FLT/modcurve_coeffmapintegral.ml) inside                                  *)
(* MODULAR_RATIONAL_INTEGRAL_ADJOIN_JQ_OF_COEFFMAP. Numeral priority: real,  *)
(* pinned after the needs; prioritize_real at the end, then the interface is *)
(* restored.                                                                 *)
(* ========================================================================== *)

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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/ring_groups.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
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
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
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
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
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
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "Algebra/hopf.ml";;
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "100/perfect.ml";;
needs "FLT/laurentratfamily.ml";;
needs "FLT/qbar.ml";;
needs "FLT/modcurve_basechangefix.ml";;
needs "FLT/nodelocalized.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_integraldescent.ml";;
needs "FLT/modcurve_fieldgen.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/laurentratechelon.ml";;
needs "FLT/modcurve_chartalgqexp.ml";;
needs "FLT/modcurve_x0gen.ml";;
needs "FLT/fieldpolybasis.ml";;
needs "FLT/modcurve_charpredinv.ml";;

let nodelocalized_card_saved_interface = !the_interface;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* RAT_LOCALIZED_AT_IN_VALUATION_SUBRING: a rational number integral at q    *)
(* lies in every valuation subring whose residue field has characteristic q. *)
(* -------------------------------------------------------------------------- *)
let RAT_LOCALIZED_AT_IN_VALUATION_SUBRING = prove
 (`!(l:B ring) (k:C ring) (h:real->B) v red q r.
        valuation_subring l v /\ ring_homomorphism(rational_field,l) h /\
        field k /\ prime q /\ ring_char k = q /\
        ring_homomorphism(subring_generated l v,k) red /\
        r IN rat_localized_at rational_field q
        ==> h r IN v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rat_localized_at; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ABBREV_TAC `bb = ring_of_int (l:B ring) b` THEN
  ABBREV_TAC `qq = ring_of_int (l:B ring) (&q:int)` THEN
  SUBGOAL_THEN `(bb:B) IN v /\ (qq:B) IN v` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["bb"; "qq"] THEN ASM_SIMP_TAC[IN_SUBRING_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(bb:B) IN ring_carrier l /\ (qq:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["bb"; "qq"] THEN REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:B->C) bb = ring_of_int k b /\ red qq = ring_of_int k (&q:int)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["bb"; "qq"] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_int k b = ring_0 (k:C ring)) /\
    ring_of_int k (&q:int) = ring_0 (k:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bb = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_int k b = ring_0 (k:C ring))` THEN
    UNDISCH_TAC `(red:B->C) bb = ring_of_int k b` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:real->B)
    (ring_div rational_field (ring_of_int rational_field a)
                             (ring_of_int rational_field b)) =
    ring_mul l (ring_of_int l a) (ring_inv l bb)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_unit rational_field (ring_of_int rational_field b)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
      DISCH_TAC THEN UNDISCH_TAC `~(bb = ring_0 (l:B ring))` THEN
      EXPAND_TAC "bb" THEN REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        (ASSUME `ring_homomorphism(rational_field,l) (h:real->B)`))] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_INT; RING_INV;
                   MATCH_MP RING_HOMOMORPHISM_INV th;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th])
    (ASSUME `ring_homomorphism(rational_field,l) (h:real->B)`);
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_INT] THEN
  SUBGOAL_THEN `ring_unit l (bb:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ABBREV_TAC `x = ring_mul l (qq:B) (ring_inv l bb)` THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ ring_mul l x bb = qq`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_THEN `ring_mul l (qq:B) (ring_inv l bb) = x` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (L:B ring) y bb = ring_1 L
      ==> ring_mul L (ring_mul L qq y) bb = qq`)) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN v \/ ~(x = ring_0 l) /\ ring_inv l x IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `x = ring_0 (l:B ring)` THENL
     [ASM_SIMP_TAC[IN_SUBRING_0]; ASM_SMT_TAC[]];
    MP_TAC(SPECL [`b:int`; `&q:int`] INT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[INT_PRIME; INT_COPRIME_BEZOUT] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `t:int`)) THEN
    SUBGOAL_THEN
     `ring_inv l (bb:B) =
      ring_add l (ring_mul l x (ring_of_int l s)) (ring_of_int l t)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:B ring) x bb = qq /\
        ring_add L (ring_mul L qq s) (ring_mul L bb t) = ring_1 L
        ==> ring_mul L bb (ring_add L (ring_mul L x s) t) = ring_1 L`)) THEN
      ASM_REWRITE_TAC[RING_OF_INT] THEN
      REWRITE_TAC[GSYM(ASSUME `ring_of_int l (&q:int) = (qq:B)`);
                  GSYM(ASSUME `ring_of_int l b = (bb:B)`)] THEN
      REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD] THEN
      ASM_REWRITE_TAC[RING_OF_INT_1];
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_INT]];
    SUBGOAL_THEN `bb = ring_mul l (qq:B) (ring_inv l x)` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_unit l (x:B)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:B ring) x bb = qq /\ ring_mul L x y = ring_1 L
        ==> bb = ring_mul L qq y`)) THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_RINV];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ring_of_int k b = ring_0 (k:C ring))` THEN
    UNDISCH_TAC `(red:B->C) bb = ring_of_int k b` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `bb = ring_mul l (qq:B) (ring_inv l x)` THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `k:C ring`;
                   `red:B->C`] RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN(MP_TAC o SPECL [`qq:B`; `ring_inv l (x:B)`]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    UNDISCH_TAC `ring_homomorphism(subring_generated l (v:B->bool),k:C ring)
                                  red` THEN
    REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE]]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_RATIONAL_INTEGRAL_ADJOIN_JQ_OF_COEFFMAP: descent of integrality   *)
(* over Q[j] from l to Q.                                                    *)
(* -------------------------------------------------------------------------- *)
let MODULAR_RATIONAL_INTEGRAL_ADJOIN_JQ_OF_COEFFMAP =
  let jqn_integral_over_jq = prove
   (`!(k:A ring) n.
       field k /\ ~(n = 0)
       ==> integral_element
            (subring_generated (laurent_field k)
               (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
             laurent_field k) I
            (laurent_qexpand k n (modular_jq k))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c:num->num->int`
     (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) o
     MATCH_MP MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)`;
      `n:num`; `c:num->num->int`; `m:num`; `1`]
     MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; IN_INSERT] THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_CONST]) in
  prove
 (`!(l:B ring) (h:real->B) N Y.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(N = 0) /\
        Y IN ring_carrier(laurent_field rational_field) /\
        integral_element
         (subring_generated (laurent_field l)
           (modular_jq l INSERT laurent_qexpand l N (modular_jq l) INSERT
            IMAGE (laurent_const l) (ring_carrier l)),
          laurent_field l) I
         (laurent_coeffmap (rational_field,l) h Y)
        ==> integral_element
             (subring_generated (laurent_field rational_field)
               (modular_jq rational_field INSERT
                IMAGE (laurent_const rational_field)
                      (ring_carrier rational_field)),
              laurent_field rational_field) I Y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_ADJOIN THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `h:real->B`] THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; MODULAR_JQ] THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `ring_carrier rational_field`;
                 `h:real->B`] MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; CARRIER_SUBRING_OF;
                  SUBRING_GENERATED_RING_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_ADJOIN_INTEGRAL_TRANS THEN
  EXISTS_TAC `laurent_qexpand l N (modular_jq (l:B ring))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  SUBGOAL_THEN
   `(modular_jq (l:B ring) INSERT IMAGE (laurent_const l) (ring_carrier l))
    SUBSET ring_carrier(laurent_field l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; MODULAR_JQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[jqn_integral_over_jq] THEN
  ONCE_REWRITE_TAC[INSERT_COMM] THEN ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* NODE_FIELD_OVER_COEFFMAP_X0_FULL.                                         *)
(* -------------------------------------------------------------------------- *)
let NODE_FIELD_OVER_COEFFMAP_X0_FULL = prove
 (`!(l:B ring) (h:real->B) N K x.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(N = 0) /\
        K subfield_of l /\ IMAGE h (ring_carrier rational_field) SUBSET K /\
        x IN ring_carrier(x0_function_field_full rational_field N)
        ==> laurent_coeffmap (rational_field,l) h x IN node_field_over l N K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `x0_function_field_full rational_field N =
                x0_function_field rational_field N` MP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `N:num`]
      X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; X0_FUNCTION_FIELD_GENERATION];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field rational_field,laurent_field l)
                     (laurent_coeffmap (rational_field,l) (h:real->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field (l:B ring)`;
                   `laurent_coeffmap (rational_field,l) (h:real->B)`]
                  FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD;
                 LAURENT_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field rational_field)`) THEN
    REWRITE_TAC[RING_1] THEN
    MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,l) (h:real->B) x IN
    ring_carrier(subfield_generated (laurent_field l)
     (IMAGE (laurent_coeffmap (rational_field,l) h)
      (IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
       {modular_jq rational_field,
        laurent_qexpand rational_field N (modular_jq rational_field)})))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field rational_field`; `laurent_field (l:B ring)`;
      `laurent_coeffmap (rational_field,l) (h:real->B)`;
      `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
       {modular_jq rational_field,
        laurent_qexpand rational_field N (modular_jq rational_field)}`]
     SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD;
                   FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ_QEXPAND_CARRIER;
                   MODULAR_JQ; FIELD_RATIONAL_FIELD];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[GSYM x0_function_field]];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `s SUBSET t ==> (x:((1->num)->B)#((1->num)->B)->bool) IN s ==> x IN t`) THEN
  REWRITE_TAC[node_field_over] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `ring_carrier rational_field`;
                 `h:real->B`] MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `ring_carrier rational_field`;
                 `h:real->B`; `N:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; CARRIER_SUBRING_OF;
                  SUBRING_GENERATED_RING_CARRIER] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET; IN_UNION;
              IN_INSERT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION] THEN
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN DISJ1_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_RATIONAL_FIELD] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM SET_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* NODE_EXISTS_MEM_FIELD_OVER_COEFFMAP_EQ_OF_RED_RESTRICT_EQ_INTEGRAL: an    *)
(* integral h0 with coefficients in the node coefficient ring agreeing mod   *)
(* the valuation with some integral y1 is matched by an integral y in the    *)
(* field over K with the same reductions.                                    *)
(* -------------------------------------------------------------------------- *)
let NODE_EXISTS_MEM_FIELD_OVER_COEFFMAP_EQ_OF_RED_RESTRICT_EQ_INTEGRAL = prove
 (`!(l:B ring) (h:real->B) (k:C ring) v K red q N h0 y1.
        algebraically_closed_field l /\
        algebraic_extension(rational_field,l) h /\
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        valuation_subring l v /\ K subfield_of l /\
        IMAGE h (ring_carrier rational_field) SUBSET K /\
        ring_homomorphism (subring_generated l v,k) red /\
        h0 IN ring_carrier(laurent_field l) /\
        (!i. laurent_coeff l i h0 IN coeff_subring v K) /\
        y1 IN ring_carrier(modular_function_field_bar l h N) /\
        (!i. laurent_coeff l i y1 IN v) /\
        (!i. red(laurent_coeff l i h0) = red(laurent_coeff l i y1)) /\
        integral_element
         (subring_generated (laurent_field l)
           (modular_jq l INSERT laurent_qexpand l N (modular_jq l) INSERT
            IMAGE (laurent_const l) (ring_carrier l)),
          laurent_field l) I y1
        ==> ?y. y IN ring_carrier(modular_function_field_bar l h N) /\
                y IN node_field_over l N K /\
                (!i. laurent_coeff l i y IN coeff_subring v K) /\
                (!i. red(laurent_coeff l i h0) = red(laurent_coeff l i y)) /\
                integral_element
                 (subring_generated (laurent_field l)
                   (modular_jq l INSERT laurent_qexpand l N (modular_jq l)
                    INSERT IMAGE (laurent_const l) (ring_carrier l)),
                  laurent_field l) I y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ ring_homomorphism(rational_field,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(rational_field,l) (h:real->B)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC NUMBER_FIELD_ALGEBRAIC_CLOSURE_GALOIS THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char rational_field = 0` ASSUME_TAC THENL
   [REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of l /\ (K:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subfield_of]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `ring_carrier rational_field`;
                 `h:real->B`] MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `ring_carrier rational_field`;
                 `h:real->B`; `N:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; CARRIER_SUBRING_OF;
                  SUBRING_GENERATED_RING_CARRIER] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `N:num`;
                 `y1:((1->num)->B)#((1->num)->B)->bool`]
    MODULAR_FUNCTION_FIELD_BAR_INTEGRAL_RATIONAL_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Y:(((1->num)->real)#((1->num)->real)->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full rational_field N) subfield_of
    laurent_field rational_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full rational_field N) subring_of
    laurent_field rational_field`
  ASSUME_TAC THENL [ASM_SMT_TAC[subfield_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) SUBSET
    ring_carrier(x0_function_field_full rational_field N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full rational_field N) SUBSET
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subfield_of; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN Y
        ==> ?n. ~(n = 0) /\
                ring_mul (laurent_field rational_field)
                  (ring_of_num (laurent_field rational_field) n) y IN
                laurent_integral_coeffs rational_field
                  (rat_localized_at rational_field q)`
  MP_TAC THENL
   [X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_FULL_FIELD_INTEGRAL_RAT_LOCALIZED_MULTIPLE THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_RATIONAL_INTEGRAL_ADJOIN_JQ_OF_COEFFMAP THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:real->B`; `N:num`] THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `nn:(((1->num)->real)#((1->num)->real)->bool)->num`) THEN
  ABBREV_TAC `D = nproduct Y
    (nn:(((1->num)->real)#((1->num)->real)->bool)->num)` THEN
  SUBGOAL_THEN `~(D = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_integral_coeffs rational_field
      (rat_localized_at rational_field q) subring_of
    laurent_field rational_field`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_INTEGRAL_COEFFS_SUBRING THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    MP_TAC(ISPECL [`rational_field`; `q:num`] RAT_LOCALIZED_AT_DVR) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN Y
        ==> ring_mul (laurent_field rational_field)
              (ring_of_num (laurent_field rational_field) D) y IN
            laurent_integral_coeffs rational_field
              (rat_localized_at rational_field q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `D = nn(y:((1->num)->real)#((1->num)->real)->bool) *
                      nproduct (Y DELETE y) nn` SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN ASM_SIMP_TAC[NPRODUCT_DELETE]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[RING_OF_NUM_MUL] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field rational_field)
        (ring_mul (laurent_field rational_field)
          (ring_of_num (laurent_field rational_field)
            (nproduct (Y DELETE y) nn))
          (ring_of_num (laurent_field rational_field) (nn y))) y =
      ring_mul (laurent_field rational_field)
        (ring_of_num (laurent_field rational_field)
          (nproduct (Y DELETE y) nn))
        (ring_mul (laurent_field rational_field)
          (ring_of_num (laurent_field rational_field) (nn y)) y)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      REWRITE_TAC[RING_OF_NUM] THEN ASM SET_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num rational_field D = ring_0 rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (laurent_field rational_field) D =
      ring_0 (laurent_field rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                   `laurent_const rational_field`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num rational_field D = ring_0 rational_field)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff rational_field (&0:int)`) THEN
    MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                   `laurent_const rational_field`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = IMAGE (ring_mul (laurent_field rational_field)
                (ring_of_num (laurent_field rational_field) D)) Y` THEN
  SUBGOAL_THEN
   `FINITE(E:(((1->num)->real)#((1->num)->real)->bool)->bool) /\
    ring_independent (rational_field,laurent_field rational_field)
      (laurent_const rational_field) E /\
    (!y m. y IN E
           ==> laurent_coeff rational_field m y IN
               rat_localized_at rational_field q)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_THEN
     `IMAGE (ring_mul (laurent_field rational_field)
              (ring_of_num (laurent_field rational_field) D)) Y = E`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_INDEPENDENT_IMAGE_RING_MUL THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM];
      UNDISCH_TAC
       `!y. y IN Y
            ==> ring_mul (laurent_field rational_field)
                  (ring_of_num (laurent_field rational_field) D) y IN
                laurent_integral_coeffs rational_field
                  (rat_localized_at rational_field q)` THEN
      REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM; IN_IMAGE] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`;
                 `E:(((1->num)->real)#((1->num)->real)->bool)->bool`]
    LAURENT_RAT_LOCALIZED_ECHELON) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n = CARD(E:(((1->num)->real)#((1->num)->real)->bool)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `kappa:num->int` (X_CHOOSE_THEN
   `e:num->((1->num)->real)#((1->num)->real)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!j. j < (n:num)
        ==> e j IN ring_carrier(laurent_field rational_field) /\
            e j IN ring_carrier(x0_function_field_full rational_field N)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_span (rational_field,laurent_field rational_field)
        (laurent_const rational_field) E SUBSET
      ring_carrier(x0_function_field_full rational_field N)`
    MP_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(subring_generated (laurent_field rational_field)
          (IMAGE (laurent_const rational_field) (ring_carrier rational_field)
           UNION E))` THEN
      REWRITE_TAC[RING_SPAN_SUBSET_SUBRING_GENERATED] THEN
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[UNION_SUBSET] THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[IN_SUBRING_NUM] THEN ASM SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field l)
      (laurent_coeffmap (rational_field,l) (h:real->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(x0_function_field_full rational_field N)
        ==> laurent_coeffmap (rational_field,l) h z IN
            ring_carrier(modular_function_field_bar l (h:real->B) N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism(laurent_field rational_field,laurent_field l)
          (laurent_coeffmap (rational_field,l) (h:real->B))` THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
      ASM SET_TAC[];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(modular_function_field_bar l (h:real->B) N) subring_of
    laurent_field l /\
    IMAGE (laurent_const l) (ring_carrier l) SUBSET
    ring_carrier(modular_function_field_bar l h N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; subfield_of]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `T2 = modular_jq (l:B ring) INSERT laurent_qexpand l N (modular_jq l)
         INSERT IMAGE (laurent_const l) (ring_carrier l)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated (laurent_field l) T2,
                      laurent_field (l:B ring)) I /\
    IMAGE (laurent_const l) (ring_carrier l) SUBSET
    ring_carrier(subring_generated (laurent_field l) T2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN EXPAND_TAC "T2" THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < (n:num)
        ==> laurent_coeffmap (rational_field,l) h (e j) IN
            ring_carrier(modular_function_field_bar l h N) /\
            integral_element
             (subring_generated (laurent_field l) T2,laurent_field l) I
             (laurent_coeffmap (rational_field,l) (h:real->B) (e j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`l:B ring`; `laurent_field(l:B ring)`;
                         `laurent_const(l:B ring)`]
                 RING_SPAN_INTEGRAL_ELEMENT_SUBRING) THEN
    EXISTS_TAC `IMAGE (laurent_coeffmap (rational_field,l) (h:real->B)) E` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "E" THEN REWRITE_TAC[GSYM IMAGE_o; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN
       `y IN ring_carrier(laurent_field rational_field)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_NUM] THEN
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th])
      (ASSUME `ring_homomorphism(laurent_field rational_field,laurent_field l)
                 (laurent_coeffmap (rational_field,l) (h:real->B))`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_NUM] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
        MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL
         [`subring_generated (laurent_field l) (T2:(((1->num)->B)#
            ((1->num)->B)->bool)->bool)`;
          `laurent_field (l:B ring)`; `I:(((1->num)->B)#
            ((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->bool)`;
          `ring_of_num (laurent_field (l:B ring)) D`]
         INTEGRAL_ELEMENT_IMAGE) THEN
        ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ONCE_REWRITE_TAC[GSYM(ISPECL
         [`laurent_field (l:B ring)`;
          `T2:(((1->num)->B)#((1->num)->B)->bool)->bool`]
         RING_OF_NUM_SUBRING_GENERATED)] THEN
        REWRITE_TAC[RING_OF_NUM]];
      MATCH_MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`]
                     RING_SPAN_LIFT_IMAGE) THEN
      MAP_EVERY EXISTS_TAC [`laurent_const rational_field`; `h:real->B`] THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_RATIONAL_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < (n:num)
        ==> laurent_coeffmap (rational_field,l) (h:real->B) (e j) IN
            node_field_over l N K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NODE_FIELD_OVER_COEFFMAP_X0_FULL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN E
        ==> y IN ring_span (rational_field,laurent_field rational_field)
                  (laurent_const rational_field) (IMAGE e {j | j < (n:num)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP th
     (ASSUME `(z:((1->num)->real)#((1->num)->real)->bool) IN E`)]) THEN
    MATCH_MP_TAC RING_SPAN_SUM THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN
    SUBGOAL_THEN
     `z IN ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
     [UNDISCH_TAC `(z:((1->num)->real)#((1->num)->real)->bool) IN E` THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[RING_OF_NUM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN Y
        ==> y IN ring_span (rational_field,laurent_field rational_field)
                  (laurent_const rational_field) (IMAGE e {j | j < (n:num)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `y IN ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `y = ring_mul (laurent_field rational_field)
            (laurent_const rational_field
              (ring_inv rational_field (ring_of_num rational_field D)))
            (ring_mul (laurent_field rational_field)
              (ring_of_num (laurent_field rational_field) D) y)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                     `laurent_const rational_field`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      SUBGOAL_THEN
       `ring_unit rational_field (ring_of_num rational_field D)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_NUM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM; RING_INV] THEN
      MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                     `laurent_const rational_field`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_INV; RING_OF_NUM]) THEN
      ASM_SIMP_TAC[RING_MUL_LINV] THEN
      MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                     `laurent_const rational_field`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC RING_SPAN_MUL THEN
      ASM_SIMP_TAC[RING_INV; RING_OF_NUM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "E" THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y1 IN ring_span (l,laurent_field l) (laurent_const l)
            (IMAGE (\j. laurent_coeffmap (rational_field,l) (h:real->B)
                          (e j)) {j | j < (n:num)})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s. s SUBSET t /\ (x:((1->num)->B)#((1->num)->B)->bool) IN s
          ==> x IN t`) THEN
    EXISTS_TAC
     `ring_span (l,laurent_field l) (laurent_const l)
        (IMAGE (laurent_coeffmap (rational_field,l) (h:real->B)) Y)` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_SPAN_SPAN] THEN
    MATCH_MP_TAC RING_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `IMAGE (\j. laurent_coeffmap (rational_field,l) (h:real->B) (e j))
            {j | j < (n:num)} =
      IMAGE (laurent_coeffmap (rational_field,l) h) (IMAGE e {j | j < (n:num)})`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`]
                   RING_SPAN_LIFT_IMAGE) THEN
    MAP_EVERY EXISTS_TAC [`laurent_const rational_field`; `h:real->B`] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < (n:num) /\ j < (n:num)
          ==> laurent_coeff l (kappa i)
               (laurent_coeffmap (rational_field,l) (h:real->B) (e j)) =
              if i = j then ring_1 l else ring_0 l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
        RING_HOMOMORPHISM_1);
      MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
        RING_HOMOMORPHISM_0)] THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b i. (!m. m < (n:num) ==> b m IN ring_carrier l)
          ==> laurent_coeff l i
               (ring_sum (laurent_field l) {m | m < (n:num)}
                 (\m. ring_mul (laurent_field l) (laurent_const l (b m))
                   (laurent_coeffmap (rational_field,l) (h:real->B)
                      (e m)))) =
              ring_sum l {m | m < (n:num)}
               (\m. ring_mul l (b m)
                     (laurent_coeff l i
                       (laurent_coeffmap (rational_field,l) h (e m))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_SUM_FINITE o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; LAURENT_COEFFMAP;
                 FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFF_CONST_MUL_FIELD THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `laurent_field (l:B ring)`; `laurent_const (l:B ring)`;
    `\j. laurent_coeffmap (rational_field,l) (h:real->B)
          ((e:num->((1->num)->real)#((1->num)->real)->bool) j)`;
    `n:num`; `y1:((1->num)->B)#((1->num)->B)->bool`]
   RING_SPAN_ENUM_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `m':num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o AP_TERM `laurent_coeff (l:B ring) (kappa (m:num))`))) THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!m. m < (n:num) ==> (a:num->B) m = laurent_coeff (l:B ring) (kappa m) y1`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhs(concl th) = `y1:((1->num)->B)#((1->num)->B)->bool`
      then SUBST1_TAC th else NO_TAC) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum l {m' | m' < (n:num)}
        (\m'. ring_mul l (a m')
               (laurent_coeff l (kappa m)
                 (laurent_coeffmap (rational_field,l) (h:real->B)
                   (e m')))) =
      ring_sum l {m' | m' < (n:num)} (\m'. if m' = m then a m else ring_0 l)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `m':num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `m':num = m` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. laurent_coeff l m h0 IN v /\ laurent_coeff l m h0 IN K /\
        laurent_coeff l m (h0:((1->num)->B)#((1->num)->B)->bool) IN
        ring_carrier l`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:int` o
      check (fun th -> can (term_match [] `!i. laurent_coeff (l:B ring) i h0 IN
        coeff_subring v K`) (concl th))) THEN
    REWRITE_TAC[coeff_subring; IN_INTER] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m i. m < (n:num)
          ==> laurent_coeff l i
                (laurent_coeffmap (rational_field,l) (h:real->B) (e m))
              IN v /\
              laurent_coeff l i
                (laurent_coeffmap (rational_field,l) h (e m)) IN K`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`l:B ring`; `k:C ring`]
                   RAT_LOCALIZED_AT_IN_VALUATION_SUBRING) THEN
      MAP_EVERY EXISTS_TAC [`red:B->C`; `q:num`] THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
        check (fun th -> can (term_match []
          `IMAGE (h:real->B) (ring_carrier rational_field) SUBSET K`)
          (concl th))) THEN
      ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD]];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = ring_sum (laurent_field l) {m | m < (n:num)}
          (\m. ring_mul (laurent_field l)
                 (laurent_const l (laurent_coeff l (kappa m) h0))
                 (laurent_coeffmap (rational_field,l) (h:real->B) (e m)))` THEN
  EXISTS_TAC `g:((1->num)->B)#((1->num)->B)->bool` THEN
  SUBGOAL_THEN
   `g IN ring_carrier(modular_function_field_bar l (h:real->B) N) /\
    integral_element (subring_generated (laurent_field l) T2,laurent_field l)
      I g`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l:B ring`; `laurent_field(l:B ring)`;
                         `laurent_const(l:B ring)`]
                 RING_SPAN_INTEGRAL_ELEMENT_SUBRING) THEN
    EXISTS_TAC
     `IMAGE (\j. laurent_coeffmap (rational_field,l) (h:real->B) (e j))
            {j | j < (n:num)}` THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    TRY(CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    EXPAND_TAC "g" THEN MATCH_MP_TAC RING_SPAN_SUM THEN
    X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `node_field_over l N K subring_of laurent_field (l:B ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[node_field_over] THEN
      ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; subfield_of];
      ALL_TAC] THEN
    EXPAND_TAC "g" THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[node_field_over] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. laurent_coeff l i g =
        ring_sum l {m | m < (n:num)}
         (\m. ring_mul l (laurent_coeff l (kappa m) h0)
               (laurent_coeff l i
                 (laurent_coeffmap (rational_field,l) (h:real->B) (e m))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:int` THEN ASM_REWRITE_TAC[coeff_subring] THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[SUBRING_OF_INTER] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[SUBRING_OF_INTER; IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. (!m. m < (n:num) ==> f m IN v)
        ==> (red:B->C)(ring_sum l {m | m < (n:num)} f) =
            ring_sum k {m | m < (n:num)} (red o f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `{m:num | m < (n:num)}`; `f:num->B`]
      RING_SUM_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | x IN {m:num | m < (n:num)} /\ (f:num->B) x IN v} = {m | m < (n:num)}`
    SUBST1_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`f:num->B`; `{m:num | m < (n:num)}`]
      (MATCH_MP RING_HOMOMORPHISM_SUM
        (ASSUME `ring_homomorphism(subring_generated l (v:B->bool),k:C ring)
                                  red`))) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN
  TRANS_TAC EQ_TRANS `(red:B->C)(laurent_coeff l i y1)` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhs(concl th) = `y1:((1->num)->B)#((1->num)->B)->bool`
    then SUBST1_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try let v,bod = dest_forall(concl th) in
        let c = snd(dest_imp bod) in is_eq c && lhs c = v
    with Failure _ -> false)) THEN
  ASM_SIMP_TAC[] THEN
  W(fun (asl,w) ->
    let l1 = rand(lhand w) and r1 = rand(rand w) in
    MP_TAC(SPEC (rand l1) (ASSUME `!f. (!m. m < (n:num) ==> f m IN v)
        ==> (red:B->C)(ring_sum l {m | m < (n:num)} f) =
            ring_sum k {m | m < (n:num)} (red o f)`)) THEN
    MP_TAC(SPEC (rand r1) (ASSUME `!f. (!m. m < (n:num) ==> f m IN v)
        ==> (red:B->C)(ring_sum l {m | m < (n:num)} f) =
            ring_sum k {m | m < (n:num)} (red o f)`))) THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `k:C ring`;
                 `red:B->C`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; REWRITE_RULE[coeff_subring; IN_INTER]
    (ASSUME `!i. laurent_coeff l i (h0:((1->num)->B)#((1->num)->B)->bool) IN
                 coeff_subring (v:B->bool) K`)]));;

prioritize_real();;

the_interface := nodelocalized_card_saved_interface;;
