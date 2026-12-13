(* ========================================================================= *)
(* The generic Phi polynomial descends to Q((q)).                            *)
(*                                                                           *)
(* On top of FLT/modcurve_phigenconj.ml and through it                       *)
(* FLT/modcurve_phigen.ml (the conjugates modular_phiconj k l c i of the     *)
(* q-expansion modular_jq k, the product polynomial laurent_phiprod and the  *)
(* descent condition modular_phigen_descends), FLT/modcurve_laurent.ml and   *)
(* FLT/modcurve_jq.ml.                                                       *)
(*                                                                           *)
(* Main statement: MODULAR_PHIGEN_EXISTS_DESCENDS (for c of prime order l in *)
(* a field k and a ring homomorphism h from Q into k whose image is the      *)
(* fixed field of the automorphisms of k fixing it, the coefficients of the  *)
(* product polynomial of the conjugates are images under h of q^l-expansions *)
(* of rational Laurent series).                                              *)
(*                                                                           *)
(* General lemmas: PERMUTES_NUMSEG_SUC_LIFT, LAURENT_QEXPAND_INJECTIVE,      *)
(* LAURENT_COEFFMAP_QTWIST, LAURENT_QTWIST_FIXED_QEXPAND and                 *)
(* LAURENT_PHIPROD_COEFF_PERMUTES. Helpers of the main statement:            *)
(* MODULAR_PHICONJ_IN_CARRIER, MODULAR_PHIPROD_COEFF_QTWIST (the q-twist by  *)
(* c fixes the coefficients of the product polynomial) and                   *)
(* MODULAR_PHIPROD_COEFF_COEFFMAP (so does the coefficient map of any ring   *)
(* endomorphism of k).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 9 theorems of this file are kept.    *)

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

let modcurve_phigendesc_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: permutations, q-expansions and q-twists                   *)
(* ------------------------------------------------------------------------- *)

(* Lifting a permutation e of {b | b < l} to the permutation of 0..l that    *)
(* fixes 0 and sends i + 1 to e(i) + 1.                                      *)
let PERMUTES_NUMSEG_SUC_LIFT = prove
 (`!(e:num->num) l.
        e permutes {b | b < l}
        ==> (\i. if i = 0 then 0 else SUC(e(i - 1))) permutes (0..l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[PERMUTES_FINITE_INJECTIVE; FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [DISCH_TAC THEN COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   FIRST_ASSUM(MP_TAC o SPEC `(x:num) - 1` o CONJUNCT1 o
     GEN_REWRITE_RULE I [permutes]) THEN
   REWRITE_TAC[IN_ELIM_THM] THEN ASM_ARITH_TAC;
   DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[LE_0] THEN
   FIRST_ASSUM(MP_TAC o SPEC `(x:num) - 1` o MATCH_MP PERMUTES_IN_IMAGE) THEN
   REWRITE_TAC[IN_ELIM_THM] THEN ASM_ARITH_TAC;
   STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
   REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_cond o lhand o concl))) THEN
   REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_SUC; SUC_INJ] THEN
   ASM_ARITH_TAC]);;

(* A q-expansion (q -> q^n, n nonzero) is injective on Laurent series.       *)
let LAURENT_QEXPAND_INJECTIVE = prove
 (`!(k:A ring) n (z:((1->num)->A)#((1->num)->A)->bool) w.
        field k /\ ~(n = 0) /\
        z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        laurent_qexpand k n z = laurent_qexpand k n w
        ==> z = w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
  [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                 `laurent_qexpand (k:A ring) n`]
         FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
  [DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field(k:A ring))`) THEN
   REWRITE_TAC[RING_1] THEN
   FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
   ASM_SIMP_TAC[FIELD_NONTRIVIAL];
   ASM_MESON_TAC[]]);;

(* The coefficient map of a field homomorphism s commutes with q-twists: the *)
(* twist by u becomes the twist by s u.                                      *)
let LAURENT_COEFFMAP_QTWIST = prove
 (`!(k:A ring) (k':B ring) s u (z:((1->num)->A)#((1->num)->A)->bool).
        field k /\ field k' /\ ring_homomorphism(k,k') s /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k') s (laurent_qtwist k u z) =
            laurent_qtwist k' (s u) (laurent_coeffmap (k,k') s z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
  SUBGOAL_THEN `(u:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->B) u IN group_carrier(unit_group k')` MP_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
   REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k':B ring` THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_COEFF_QTWIST] THEN
  X_GEN_TAC `i:int` THEN
  SUBGOAL_THEN `group_zpow (unit_group k) (u:A) i IN ring_carrier k`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
   ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    LAURENT_COEFF_IN_CARRIER]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`unit_group(k:A ring)`; `unit_group(k':B ring)`; `s:A->B`]
    GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[]);;

(* A Laurent series fixed by the q-twist by an element c of order l is a     *)
(* q-expansion of exponent l.                                                *)
let LAURENT_QTWIST_FIXED_QEXPAND = prove
 (`!(k:A ring) c l (f:((1->num)->A)#((1->num)->A)->bool).
        field k /\ c IN ring_carrier k /\ ring_order k c = l /\ ~(l = 0) /\
        f IN ring_carrier(laurent_field k) /\ laurent_qtwist k c f = f
        ==> ?g. g IN ring_carrier(laurent_field k) /\
                laurent_qexpand k l g = f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_pow k (c:A) n = ring_1 k <=> l divides n`
  ASSUME_TAC THENL
  [GEN_TAC THEN MP_TAC(ISPECL [`k:A ring`; `c:A`; `n:num`]
     RING_ORDER_DIVIDES) THEN ASM_SIMP_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
   ASM_REWRITE_TAC[RING_POW_ZERO; DIVIDES_REFL] THEN
   ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order (unit_group k) (c:A) = l` ASSUME_TAC THENL
  [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE; UNIT_GROUP_POW; UNIT_GROUP];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ~(&l divides i) ==> laurent_coeff k i f = ring_0 (k:A ring)`
  ASSUME_TAC THENL
  [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `c:A`;
     `f:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFF_QTWIST) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:int`) THEN
   SUBGOAL_THEN
    `group_zpow (unit_group k) (c:A) i IN group_carrier(unit_group k) /\
     ~(group_zpow (unit_group k) (c:A) i = ring_1 k)`
   MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 UNIT_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID]; ALL_TAC] THEN
   REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
   SPEC_TAC(`group_zpow (unit_group k) (c:A) i`,`z:A`) THEN
   SUBGOAL_THEN `laurent_coeff k i f IN ring_carrier (k:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; ALL_TAC] THEN
   SPEC_TAC(`laurent_coeff k i (f:((1->num)->A)#((1->num)->A)->bool)`,
            `a:A`) THEN
   REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
   FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
   SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `ring_sub k (z:A) (ring_1 k)`; `a:A`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
   ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_1; RING_SUB_EQ_0;
                RING_SUB_RDISTRIB; RING_MUL_LID; RING_SUB_REFL];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL [`k:A ring`; `\j. laurent_coeff k (&l * j)
     (f:((1->num)->A)#((1->num)->A)->bool)`; `--abs(b:int)`] LAURENT_OF) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN X_GEN_TAC `j:int` THEN
   DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
   SUBGOAL_THEN `&0 <= (&l - &1) * --(j:int)` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_MUL THEN
    UNDISCH_TAC `~((l:num) = 0)` THEN UNDISCH_TAC `j < --abs(b:int)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    UNDISCH_TAC `j < --abs(b:int)` THEN INT_ARITH_TAC];
   ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC
   `laurent_of k (\j. laurent_coeff k (&l * j)
      (f:((1->num)->A)#((1->num)->A)->bool))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND] THEN X_GEN_TAC `i:int` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[int_divides]) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]);;

(* A ring homomorphism of laurent_field k that permutes the roots f 0, ...,  *)
(* f l fixes every coefficient of laurent_phiprod k l f.                     *)
let LAURENT_PHIPROD_COEFF_PERMUTES = prove
 (`!(k:A ring) l f
    (tw:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) p n.
        field k /\
        ring_homomorphism(laurent_field k,laurent_field k) tw /\
        (!i. i <= l ==> f i IN ring_carrier(laurent_field k)) /\
        p permutes (0..l) /\ (!i. i <= l ==> tw(f i) = f(p i))
        ==> tw(coeff n (laurent_phiprod k l f)) =
            coeff n (laurent_phiprod k l f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
  [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (laurent_field (k:A ring)) (:1),
                       poly_ring (laurent_field k) (:1)) (\p. tw o p)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  ABBREV_TAC
   `g = \i:num. poly_sub (laurent_field (k:A ring))
                  (poly_var (laurent_field k) one)
                  (poly_const (laurent_field k) (f i))` THEN
  SUBGOAL_THEN
   `!i:num. i <= l
            ==> g i IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN
   REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
   ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                RING_POLYNOMIAL_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i <= l
            ==> tw o
                (g:num->(1->num)->(((1->num)->A)#((1->num)->A)->bool)) i =
                g(p i)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN
   GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
   REWRITE_TAC[o_THM; poly_sub; poly_var; poly_const] THEN
   ASM_CASES_TAC `m:1->num = monomial_var one` THEN
   ASM_CASES_TAC `m:1->num = monomial_1` THEN ASM_REWRITE_TAC[] THEN
   TRY(UNDISCH_TAC `m:1->num = monomial_var one` THEN
       ASM_REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
       DISCH_THEN(MP_TAC o SPEC `one:1`) THEN REWRITE_TAC[] THEN
       ARITH_TAC) THEN
   ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
     `ring_homomorphism(laurent_field (k:A ring),laurent_field k) tw`);
     RING_0; RING_1] THEN
   ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
     `ring_homomorphism(laurent_field (k:A ring),laurent_field k) tw`);
                MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
     `ring_homomorphism(laurent_field (k:A ring),laurent_field k) tw`)];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `(\q. tw o q) (laurent_phiprod k l f) = laurent_phiprod (k:A ring) l f`
  MP_TAC THENL
  [REWRITE_TAC[LAURENT_PHIPROD] THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(ISPECL [`g:num->(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
                  `0..l`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT (ASSUME
       `ring_homomorphism (poly_ring (laurent_field (k:A ring)) (:1),
           poly_ring (laurent_field k) (:1)) (\p. tw o p)`))) THEN
   ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0]; ALL_TAC] THEN
   REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   GEN_REWRITE_TAC RAND_CONV [MATCH_MP RING_PRODUCT_PERMUTE
     (ASSUME `p permutes (0..l)`)] THEN
   MATCH_MP_TAC RING_PRODUCT_EQ THEN
   ASM_SIMP_TAC[IN_NUMSEG; LE_0; o_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `\v:1. (n:num)`) THEN
  REWRITE_TAC[coeff; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the product polynomial are fixed                      *)
(* ------------------------------------------------------------------------- *)

(* The conjugates lie in the Laurent field.                                  *)
let MODULAR_PHICONJ_IN_CARRIER = prove
 (`!(k:A ring) l c i.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(l = 0)
        ==> modular_phiconj k l c i IN ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  ASM_SIMP_TAC[MODULAR_PHICONJ_0; MODULAR_PHICONJ_SUC; LAURENT_QEXPAND;
               LAURENT_COEFF_QTWIST; MODULAR_JQ; MULT_EQ_0; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients descend to Q((q))                                        *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_phigendesc_saved_interface;;
