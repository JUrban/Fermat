(* ========================================================================= *)
(* Hecke correspondence on the cuspidal divisor of X_0 and the Eisenstein    *)
(* kernel of J_0. Four theorems and three definitions. F n =                 *)
(* modular_function_field_bar k h n (FLT/jzerohecke.ml); hecke_div_bar k h   *)
(* n l (FLT/modcurve_heckediv.ml) is the pushforward along hecke_alpha_bar   *)
(* of the pullback along hecke_beta_bar. There are no cusp constants, so the *)
(* two cuspidal-divisor theorems are stated for ANY two places c0, cinf of F *)
(* n with the fiber data (the divisor is (c0) - (cinf)), and the class c of  *)
(* cuspidal_class_survives is a parameter tied to the cusps by the           *)
(* hypothesis c = class of (c0) - (cinf). The file needs FLT/jzerohecke.ml   *)
(* and FLT/modcurve_heckediv.ml.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 7 theorems of this file is kept.     *)

needs "Multivariate/transcendentals.ml";;
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_heckediv.ml";;

let jzerocuspdiv_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma: if the fiber along j1 of a place v is the disjoint union   *)
(* of s and t, every place of s restricting along j2 to u1 and every place   *)
(* of t to u2, then the correspondence (pushforward along j2 of the pullback *)
(* along j1) maps v to (sum over s of e f) u1 + (sum over t of e f) u2, with *)
(* e the ramification index along j1 and f the residue degree along j2 (from *)
(* CURVE_CORRESPONDENCE_SINGLE).                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_CORRESPONDENCE_FRAG_OF_FIBER_SPLIT = prove
 (`!(k:A ring) (l:B ring) (l':C ring) (h:A->B) (j1:B->C) (j2:B->C)
    (v:B->bool) (s:(C->bool)->bool) (t:(C->bool)->bool)
    (u1:B->bool) (u2:B->bool).
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        curve_place (k,l) h v /\
        (!w. curve_place (k,l') (j1 o h) w /\
             (!x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v)) <=>
             w IN s \/ w IN t) /\
        DISJOINT s t /\
        (!w. w IN s ==> {x | x IN ring_carrier l /\ j2 x IN w} = u1) /\
        (!w. w IN t ==> {x | x IN ring_carrier l /\ j2 x IN w} = u2)
        ==> curve_divisor_pushforward (l,l') j2
              (curve_divisor_pullback (k,l,l') h j1 (frag_of v)) =
            frag_add
             (frag_cmul
               (isum s (\w. &(ramification_index
                     (subring_generated l v,subring_generated l' w) j1
                     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                   residue_degree
                     (subring_generated l
                        {x | x IN ring_carrier l /\ j2 x IN w},
                      subring_generated l' w) j2
                     {y | y IN w /\
                          (y = ring_0 l' \/ ~(ring_inv l' y IN w))})))
               (frag_of u1))
             (frag_cmul
               (isum t (\w. &(ramification_index
                     (subring_generated l v,subring_generated l' w) j1
                     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                   residue_degree
                     (subring_generated l
                        {x | x IN ring_carrier l /\ j2 x IN w},
                      subring_generated l' w) j2
                     {y | y IN w /\
                          (y = ring_0 l' \/ ~(ring_inv l' y IN w))})))
               (frag_of u2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`; `j2:B->C`;
    `v:B->bool`; `&1:int`] CURVE_CORRESPONDENCE_SINGLE) THEN
  ASM_REWRITE_TAC[FRAG_MODULE `!x:D frag. frag_cmul (&1) x = x`;
                  INT_MUL_LID] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`; `v:B->bool`]
   CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM UNION; FINITE_UNION] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ITERATE_UNION; MONOIDAL_FRAG_ADD] THEN
  BINOP_TAC THEN MATCH_MP_TAC ITERATE_FRAG_CMUL_OF THEN
  ASM_SIMP_TAC[INT_OF_NUM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* If the class c of (c0) - (cinf) is killed by eisenstein_ideal p, the      *)
(* disjointness above holds and c is not 0, then the cuspidal class          *)
(* survives. There are no primality or small-prime hypotheses.               *)
(* ------------------------------------------------------------------------- *)

the_interface := jzerocuspdiv_saved_interface;;
