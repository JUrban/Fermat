(* ========================================================================= *)
(* Prolongation tuples of the modular curve. Over a valuation subring v of   *)
(* k0 (k0 with hq from rational_field), with a reduction red from v to a     *)
(* field k and a residue field kr of v with residue map res (here            *)
(* parameters), a tuple (redbar,iota,(w1,r1),(w2,r2)) carries a ring         *)
(* homomorphism redbar from kr to k with redbar o res = red on v, the        *)
(* coefficient map iota of redbar from x0_function_field_full kr N to        *)
(* x0_function_field k N, and two regular prolongations (w1,r1), (w2,r2) of  *)
(* v to modular_function_field_bar k0 hq (N * q) with residue field          *)
(* x0_function_field_full kr N (FLT/curveprolong.ml), subject to five laws:  *)
(* integral q-expansions reduce coefficientwise, w1 is the localized modular *)
(* ring modular_localized (FLT/modcurve_charpred.ml), w2 is its preimage     *)
(* under the Atkin-Lehner involution atkin_lehner_bar, r2 is r1 after it,    *)
(* and iota o r1 is modular_red_loc_hom. At level one the Atkin-Lehner       *)
(* involution is the Fricke involution fricke_involution_bar                 *)
(* (FLT/modcurve_mazurff.ml), ATKIN_LEHNER_BAR_ONE_EQ_FRICKE, and a          *)
(* prolongation tuple at level one gives a level-one prolongation pair with  *)
(* the same prolongations.                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/card.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/matroids.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Library/frag.ml";;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "EC/misc.ml";;
type_invention_error := false;;
needs "EC/weierstrass.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "ANT/ufd.ml";;
type_invention_error := false;;
needs "ANT/integral.ml";;
type_invention_error := false;;
needs "ANT/integral_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "ANT/hensel.ml";;
type_invention_error := false;;
needs "ANT/dedekind.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "ANT/dedekind_local.ml";;
type_invention_error := false;;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "ANT/ideal_euler.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "ANT/zlattice.ml";;
type_invention_error := false;;
needs "ANT/linear_forms.ml";;
type_invention_error := false;;
needs "ANT/hermite_inequality.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/dedekind_extension.ml";;
type_invention_error := false;;
needs "ANT/ring_of_integers.ml";;
type_invention_error := false;;
needs "ANT/norm_index.ml";;
type_invention_error := false;;
needs "ANT/classgroup.ml";;
type_invention_error := false;;
needs "ANT/nf_valuation.ml";;
type_invention_error := false;;
needs "ANT/classgroup_group.ml";;
type_invention_error := false;;
needs "ANT/fractional_ideals.ml";;
type_invention_error := false;;
needs "ANT/dedekind_criteria.ml";;
type_invention_error := false;;
needs "ANT/prime_split.ml";;
type_invention_error := false;;
needs "ANT/discriminant.ml";;
type_invention_error := false;;
needs "ANT/power_basis.ml";;
type_invention_error := false;;
needs "ANT/trace_form.ml";;
type_invention_error := false;;
needs "ANT/finite_field_trace.ml";;
type_invention_error := false;;
needs "ANT/ramification.ml";;
type_invention_error := false;;
needs "ANT/relative_split.ml";;
type_invention_error := false;;
needs "ANT/relative_degree.ml";;
type_invention_error := false;;
needs "ANT/integrality.ml";;
type_invention_error := false;;
needs "ANT/different.ml";;
type_invention_error := false;;
needs "ANT/dedekind_kummer.ml";;
type_invention_error := false;;
needs "ANT/power_basis_index.ml";;
type_invention_error := false;;
needs "ANT/different_extension.ml";;
type_invention_error := false;;
needs "ANT/different_exponent.ml";;
type_invention_error := false;;
needs "ANT/eisenstein.ml";;
type_invention_error := false;;
needs "ANT/quadratic.ml";;
type_invention_error := false;;
needs "ANT/quadratic_split.ml";;
type_invention_error := false;;
needs "ANT/splitting_types.ml";;
type_invention_error := false;;
needs "ANT/decomposition.ml";;
type_invention_error := false;;
needs "ANT/nf_decomposition.ml";;
type_invention_error := false;;
needs "ANT/decomposition_field.ml";;
type_invention_error := false;;
needs "ANT/conjugate_ideals.ml";;
type_invention_error := false;;
needs "ANT/quadratic_ideals.ml";;
type_invention_error := false;;
needs "ANT/split_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm_extension.ml";;
type_invention_error := false;;
needs "ANT/discriminant_extension.ml";;
type_invention_error := false;;
needs "ANT/class_group_maps.ml";;
type_invention_error := false;;
needs "ANT/s_integers.ml";;
type_invention_error := false;;
needs "ANT/unramified_outside.ml";;
type_invention_error := false;;
needs "ANT/valuation_residue.ml";;
type_invention_error := false;;
needs "ANT/fingen_group.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_poly.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_field.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_integers.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_split.ml";;
type_invention_error := false;;
needs "Library/modmul_group.ml";;
type_invention_error := false;;
needs "Library/cyclotomic.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_galois.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_frobenius.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfields.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfield_split.ml";;
type_invention_error := false;;
needs "Library/jacobi.ml";;
type_invention_error := false;;
needs "ANT/gauss_sum.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_quadratic_split.ml";;
type_invention_error := false;;
needs "Multivariate/misc.ml";;
type_invention_error := false;;
needs "Multivariate/metric.ml";;
type_invention_error := false;;
needs "Multivariate/homology.ml";;
type_invention_error := false;;
needs "Multivariate/vectors.ml";;
type_invention_error := false;;
needs "Multivariate/determinants.ml";;
type_invention_error := false;;
needs "Multivariate/topology.ml";;
type_invention_error := false;;
needs "Multivariate/convex.ml";;
type_invention_error := false;;
needs "Multivariate/paths.ml";;
type_invention_error := false;;
needs "Multivariate/polytope.ml";;
type_invention_error := false;;
needs "Multivariate/degree.ml";;
type_invention_error := false;;
needs "Multivariate/derivatives.ml";;
type_invention_error := false;;
needs "Multivariate/integration.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
type_invention_error := false;;
needs "Multivariate/complexes.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/moretop.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "ANT/complex_embeddings.ml";;
type_invention_error := false;;
needs "ANT/complex_conjugation.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_character.ml";;
type_invention_error := false;;
needs "ANT/sunits.ml";;
type_invention_error := false;;
needs "ANT/infinite_places.ml";;
type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
type_invention_error := false;;
needs "ANT/inertia_generators.ml";;
type_invention_error := false;;
needs "ANT/discriminant_compositum.ml";;
type_invention_error := false;;
needs "ANT/hermite.ml";;
type_invention_error := false;;
needs "ANT/unit_theorem.ml";;
type_invention_error := false;;
needs "ANT/regulator.ml";;
type_invention_error := false;;
needs "ANT/roots_of_unity.ml";;
type_invention_error := false;;
needs "ANT/quadratic_units.ml";;
type_invention_error := false;;
needs "ANT/stickelberger.ml";;
type_invention_error := false;;
needs "ANT/product_formula.ml";;
type_invention_error := false;;
needs "ANT/sunit_rank.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := false;;
needs "ANT/absolute_values.ml";;
type_invention_error := false;;
needs "ANT/places.ml";;
type_invention_error := false;;
needs "ANT/ramification_groups.ml";;
type_invention_error := false;;
needs "ANT/power_basis_extension.ml";;
type_invention_error := false;;
needs "ANT/hilbert_formula.ml";;
type_invention_error := false;;
needs "ANT/dedekind_zeta.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "ANT/make.ml";;
type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Algebra/localization.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Algebra/primary.ml";;
type_invention_error := false;;
needs "Algebra/artinian.ml";;
type_invention_error := false;;
needs "Algebra/kahler.ml";;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := false;;
needs "Library/rational_field.ml";;
type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
type_invention_error := false;;
needs "Elliptic/algebra.ml";;
type_invention_error := false;;
needs "Elliptic/ecgroup.ml";;
type_invention_error := false;;
needs "Elliptic/polytop.ml";;
type_invention_error := false;;
needs "Elliptic/ratheight.ml";;
type_invention_error := false;;
needs "Elliptic/echeight.ml";;
type_invention_error := false;;
needs "Elliptic/ecmorph.ml";;
type_invention_error := false;;
needs "Elliptic/hasse.ml";;
type_invention_error := false;;
needs "Elliptic/eccomp.ml";;
type_invention_error := false;;
needs "Elliptic/ecend.ml";;
type_invention_error := false;;
needs "Elliptic/qheight.ml";;
type_invention_error := false;;
needs "Elliptic/ecqheight.ml";;
type_invention_error := false;;
needs "Elliptic/canheight.ml";;
type_invention_error := false;;
needs "Elliptic/ectors.ml";;
type_invention_error := false;;
needs "Elliptic/ecweil.ml";;
type_invention_error := false;;
needs "Elliptic/ecdivisor.ml";;
type_invention_error := false;;
needs "Algebra/integral.ml";;
type_invention_error := false;;
needs "Algebra/nullstellensatz.ml";;
type_invention_error := false;;
needs "Algebra/dimension.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "Permutation/permuted.ml";;
type_invention_error := false;;
needs "Algebra/regular.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "Algebra/dvr.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "100/perfect.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "100/fourier.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/jonehecke.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := true;;

let modcurve_prolongtuple_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The definitions                                                           *)
(* ------------------------------------------------------------------------- *)

(* An automorphism s of x0_function_field_full rational_field (n * l) is an  *)
(* Atkin-Lehner automorphism when it swaps j(q^d) and j(q^(d * l)) for every *)
(* divisor d of n.                                                           *)
let IS_ATKIN_LEHNER_AUT_FULL = new_definition
 `is_atkin_lehner_aut_full (n:num) (l:num)
    (s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)) <=>
  !d. ~(d = 0) /\ d divides n
      ==> s(laurent_qexpand rational_field d (modular_jq rational_field)) =
          laurent_qexpand rational_field (d * l)
            (modular_jq rational_field) /\
          s(laurent_qexpand rational_field (d * l)
              (modular_jq rational_field)) =
          laurent_qexpand rational_field d (modular_jq rational_field)`;;

(* The Atkin-Lehner involution over Q: an Atkin-Lehner automorphism in the   *)
(* Galois group when one exists, else the identity (as                       *)
(* fricke_involution_full).                                                  *)
let ATKIN_LEHNER_INVOLUTION_FULL = new_definition
 `atkin_lehner_involution_full (n:num) (l:num) =
    if ?s. s IN group_carrier
                 (galois_group
                   (rational_field,
                    x0_function_field_full rational_field (n * l))
                   (laurent_const rational_field)) /\
           is_atkin_lehner_aut_full n l s
    then @s. s IN group_carrier
                   (galois_group
                     (rational_field,
                      x0_function_field_full rational_field (n * l))
                     (laurent_const rational_field)) /\
             is_atkin_lehner_aut_full n l s
    else I`;;

(* Its base change to modular_function_field_bar k0 hq (n * l) by            *)
(* base_change_aut (FLT/jonehecke.ml).                                       *)
let ATKIN_LEHNER_BAR = new_definition
 `atkin_lehner_bar (k0:B ring) (hq:real->B) (n:num) (l:num) =
    base_change_aut k0 hq (x0_function_field_full rational_field (n * l))
                    (atkin_lehner_involution_full n l)`;;

(* The prolongation tuple at level N * q.                                    *)
let PROLONGATION_TUPLE = new_definition
 `prolongation_tuple (k:A ring) (k0:B ring) (hq:real->B) (q:num) (N:num)
    (v:B->bool) (red:B->A) (kr:C ring,res:B->C)
    (redbar:C->A,iota,(w1,r1),(w2,r2)) <=>
  ring_homomorphism(kr,k) redbar /\
  (!a. a IN v ==> redbar(res a) = red a) /\
  ring_homomorphism(x0_function_field_full kr N,x0_function_field k N) iota /\
  (!x. x IN ring_carrier(x0_function_field_full kr N)
       ==> iota x = laurent_coeffmap (kr,k) redbar x) /\
  regular_prolongation (k0,modular_function_field_bar k0 hq (N * q))
    (laurent_const k0) v (x0_function_field_full kr N,laurent_const kr o res)
    (w1,r1) /\
  regular_prolongation (k0,modular_function_field_bar k0 hq (N * q))
    (laurent_const k0) v (x0_function_field_full kr N,laurent_const kr o res)
    (w2,r2) /\
  (!y. y IN laurent_integral_coeffs k0 v /\
       y IN ring_carrier(modular_function_field_bar k0 hq (N * q))
       ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,kr) res y) /\
  (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
       ==> (f IN w1 <=> f IN modular_localized (k0,k) v red (N * q))) /\
  (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
       ==> (f IN w2 <=>
            atkin_lehner_bar k0 hq N q f IN
            modular_localized (k0,k) v red (N * q))) /\
  (!f. f IN w2 ==> r2 f = r1(atkin_lehner_bar k0 hq N q f)) /\
  (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
       f IN modular_localized (k0,k) v red (N * q)
       ==> f IN w1 /\
           iota(r1 f) = modular_red_loc_hom (k0,k) v red (N * q) f)`;;

(* ------------------------------------------------------------------------- *)
(* Atkin-Lehner at level one and the level-one pair                          *)
(* ------------------------------------------------------------------------- *)

(* A base-change automorphism maps the base-changed field into itself (both  *)
(* branches of base_change_aut: an element of the Galois group or the        *)
(* identity).                                                                *)
let BASE_CHANGE_AUT_IN_CARRIER = prove
 (`!(l:B ring) (h:real->B) f0 s0 x.
        x IN ring_carrier(laurent_base_change (rational_field,l) h f0)
        ==> base_change_aut l h f0 s0 x IN
            ring_carrier(laurent_base_change (rational_field,l) h f0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[base_change_aut] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[I_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]);;

the_interface := modcurve_prolongtuple_saved_interface;;
