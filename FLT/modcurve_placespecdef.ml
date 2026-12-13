(* ========================================================================= *)
(* Place specializations of the modular curve. A place specialization is     *)
(* given by its two data, a map sp from the places of                        *)
(* modular_function_field_bar k0 hq N (k0 with hq from rational_field) to    *)
(* the places of x0_function_field k N and a map sppic on the classes of     *)
(* jzero k0 hq N, and by its 13 laws, each its own predicate                 *)
(* place_spec_d0_j, ..., place_spec_sp_pic0_compat, so that a statement      *)
(* assumes only the laws it uses; place_specialization is their conjunction  *)
(* with the typing of sp (places to places) and of sppic (a group            *)
(* homomorphism into curve_pic0), and PLACE_SPECIALIZATION_ALT unfolds all   *)
(* of it. Over k0, j and j(q^N) are modular_jbar k0 hq and modular_jnbar k0  *)
(* hq N (FLT/modcurve_fibremodel.ml), over k they are modular_jq k and       *)
(* laurent_qexpand k N (modular_jq k); the order of a place is curve_ord;    *)
(* the restriction of a place W along hecke_alpha_bar and hecke_beta_bar is  *)
(* the preimage set {x | x IN ring_carrier(modular_function_field_bar k0 hq  *)
(* N) /\ hecke_alpha_bar k0 N q x IN W} (as in FLT/modcurve_gluedata.ml);    *)
(* ramification index 1 along hecke_beta_bar is the equality of the orders   *)
(* of hecke_beta_bar k0 N q x and x; the residue of x at w being tau is x -  *)
(* tau = 0 or 0 < curve_ord of x - tau. The typing of the valuation subring  *)
(* v with maximal ideal m, of red and of k are not conjuncts: statements     *)
(* assume what they use.                                                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/frag.ml";;
type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/card.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "Library/matroids.ml";;
type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "ANT/decomposition.ml";;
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
needs "100/sqrt.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "100/fourier.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckebar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := false;;
needs "FLT/curvedivisor.ml";;
type_invention_error := true;;

let modcurve_placespecdef_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The law fields of a place specialization                                  *)
(* ------------------------------------------------------------------------- *)

(* If j - a has positive order at w for a in v, then j - red a has positive  *)
(* order at sp w.                                                            *)
let place_spec_d0_j = new_definition
 `place_spec_d0_j (k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !w a. curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        a IN v /\
        &0 < curve_ord (modular_function_field_bar k0 hq N) w
               (ring_sub (modular_function_field_bar k0 hq N)
                  (modular_jbar k0 hq) (laurent_const k0 a))
        ==> &0 < curve_ord (x0_function_field k N) (sp w)
                   (ring_sub (x0_function_field k N) (modular_jq k)
                      (laurent_const k (red a)))`;;

(* If j - a has order at most 0 at w for every a in v, then j has negative   *)
(* order at sp w.                                                            *)
let place_spec_d0_j_pole = new_definition
 `place_spec_d0_j_pole (k:A ring) (k0:B ring) (hq:real->B) N v
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !w. curve_place (k0,modular_function_field_bar k0 hq N)
                  (laurent_const k0) w /\
      (!a. a IN v
           ==> curve_ord (modular_function_field_bar k0 hq N) w
                 (ring_sub (modular_function_field_bar k0 hq N)
                    (modular_jbar k0 hq) (laurent_const k0 a)) <= &0)
      ==> curve_ord (x0_function_field k N) (sp w) (modular_jq k) < &0`;;

(* If j(q^N) - a has positive order at w for a in v, then j(q^N) - red a has *)
(* positive order at sp w.                                                   *)
let place_spec_d0_jn = new_definition
 `place_spec_d0_jn (k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !w a. curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        a IN v /\
        &0 < curve_ord (modular_function_field_bar k0 hq N) w
               (ring_sub (modular_function_field_bar k0 hq N)
                  (modular_jnbar k0 hq N) (laurent_const k0 a))
        ==> &0 < curve_ord (x0_function_field k N) (sp w)
                   (ring_sub (x0_function_field k N)
                      (laurent_qexpand k N (modular_jq k))
                      (laurent_const k (red a)))`;;

(* If j(q^N) - a has order at most 0 at w for every a in v, then j(q^N) has  *)
(* negative order at sp w.                                                   *)
let place_spec_d0_jn_pole = new_definition
 `place_spec_d0_jn_pole (k:A ring) (k0:B ring) (hq:real->B) N v
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !w. curve_place (k0,modular_function_field_bar k0 hq N)
                  (laurent_const k0) w /\
      (!a. a IN v
           ==> curve_ord (modular_function_field_bar k0 hq N) w
                 (ring_sub (modular_function_field_bar k0 hq N)
                    (modular_jnbar k0 hq N) (laurent_const k0 a)) <= &0)
      ==> curve_ord (x0_function_field k N) (sp w)
            (laurent_qexpand k N (modular_jq k)) < &0`;;

(* For every place W of level N * q, the specialization of its restriction   *)
(* along hecke_alpha_bar is Frobenius of that along hecke_beta_bar, or       *)
(* conversely.                                                               *)
let place_spec_d1 = new_definition
 `place_spec_d1 (k:A ring) (k0:B ring) (hq:real->B) N q
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W
      ==> sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_alpha_bar k0 N q x IN W} =
          frob_on_places_geom_level k q N
           (sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                    hecke_beta_bar k0 N q x IN W}) \/
          frob_on_places_geom_level k q N
           (sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                    hecke_alpha_bar k0 N q x IN W}) =
          sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_beta_bar k0 N q x IN W}`;;

(* If sp u is not fixed by the square of Frobenius, u has a unique lift W0   *)
(* of level N * q along hecke_beta_bar whose restriction along               *)
(* hecke_alpha_bar specializes to Frobenius of sp u, and it is unramified    *)
(* along hecke_beta_bar.                                                     *)
let place_spec_d2 = new_definition
 `place_spec_d2 (k:A ring) (k0:B ring) (hq:real->B) N q
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !u. curve_place (k0,modular_function_field_bar k0 hq N)
                  (laurent_const k0) u /\
      ~(frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N (sp u)) = sp u)
      ==> ?W0. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W0 /\
               {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                    hecke_beta_bar k0 N q x IN W0} = u /\
               sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                       hecke_alpha_bar k0 N q x IN W0} =
               frob_on_places_geom_level k q N (sp u) /\
               (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                    ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W0
                          (hecke_beta_bar k0 N q x) =
                        curve_ord (modular_function_field_bar k0 hq N) u x) /\
               !W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W /\
                   {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                        hecke_beta_bar k0 N q x IN W} = u /\
                   sp {x | x IN ring_carrier
                                 (modular_function_field_bar k0 hq N) /\
                           hecke_alpha_bar k0 N q x IN W} =
                   frob_on_places_geom_level k q N (sp u)
                   ==> W = W0`;;

(* sp is surjective onto the places of x0_function_field k N.                *)
let place_spec_d4 = new_definition
 `place_spec_d4 (k:A ring) (k0:B ring) (hq:real->B) N
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !w'. curve_place (k,x0_function_field k N) (laurent_const k) w'
       ==> ?w. curve_place (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) w /\
               sp w = w'`;;

(* The image under sp of the divisor of a nonzero f is the divisor of some   *)
(* nonzero g.                                                                *)
let place_spec_d5 = new_definition
 `place_spec_d5 (k:A ring) (k0:B ring) (hq:real->B) N
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !f D. f IN ring_carrier(modular_function_field_bar k0 hq N) /\
        ~(f = ring_0(modular_function_field_bar k0 hq N)) /\
        D IN group_carrier(free_abelian_group
               {w | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) w}) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> dest_frag D w =
                 curve_ord (modular_function_field_bar k0 hq N) w f)
        ==> ?g. g IN ring_carrier(x0_function_field k N) /\
                ~(g = ring_0(x0_function_field k N)) /\
                !w'. curve_place (k,x0_function_field k N) (laurent_const k) w'
                     ==> dest_frag (frag_extend (frag_of o sp) D) w' =
                         curve_ord (x0_function_field k N) w' g`;;

(* sp is invariant under the inertia group of v (acting coefficientwise on   *)
(* places).                                                                  *)
let place_spec_d6_inertia = new_definition
 `place_spec_d6_inertia (k0:B ring) (hq:real->B) N v m
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !s w. s IN group_carrier(inertia_group(rational_field,k0) hq
                             (subring_generated k0 v) m) /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w
        ==> sp (IMAGE (laurent_coeffmap (k0,k0) s) w) = sp w`;;

(* A Frobenius element at (v,m) for q acts on places as Frobenius after sp.  *)
let place_spec_d6_frobenius = new_definition
 `place_spec_d6_frobenius (k:A ring) (k0:B ring) (hq:real->B) N q v m
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !s w. is_frobenius_at (rational_field,k0) hq (v,m) q s /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w
        ==> sp (IMAGE (laurent_coeffmap (k0,k0) s) w) =
            frob_on_places_geom_level k q N (sp w)`;;

(* The dictionary at infinity: at a place w where j(q^N) / j^N is integral   *)
(* with residue t and j has no zero mod v, the reduction j(q^N) / j^N - red  *)
(* t vanishes or has positive order at sp w.                                 *)
let place_spec_d7_dict_infty = new_definition
 `place_spec_d7_dict_infty (k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !w t. curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        t IN v /\
        ring_div (modular_function_field_bar k0 hq N) (modular_jnbar k0 hq N)
          (ring_pow (modular_function_field_bar k0 hq N)
             (modular_jbar k0 hq) N) IN w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jbar k0 hq) (laurent_const k0 a)) <= &0) /\
        (ring_sub (modular_function_field_bar k0 hq N)
           (ring_div (modular_function_field_bar k0 hq N)
              (modular_jnbar k0 hq N)
              (ring_pow (modular_function_field_bar k0 hq N)
                 (modular_jbar k0 hq) N))
           (laurent_const k0 t) = ring_0(modular_function_field_bar k0 hq N) \/
         &0 < curve_ord (modular_function_field_bar k0 hq N) w
                (ring_sub (modular_function_field_bar k0 hq N)
                   (ring_div (modular_function_field_bar k0 hq N)
                      (modular_jnbar k0 hq N)
                      (ring_pow (modular_function_field_bar k0 hq N)
                         (modular_jbar k0 hq) N))
                   (laurent_const k0 t)))
        ==> ring_sub (x0_function_field k N)
              (ring_div (x0_function_field k N)
                 (laurent_qexpand k N (modular_jq k))
                 (ring_pow (x0_function_field k N) (modular_jq k) N))
              (laurent_const k (red t)) = ring_0(x0_function_field k N) \/
            &0 < curve_ord (x0_function_field k N) (sp w)
                   (ring_sub (x0_function_field k N)
                      (ring_div (x0_function_field k N)
                         (laurent_qexpand k N (modular_jq k))
                         (ring_pow (x0_function_field k N) (modular_jq k) N))
                      (laurent_const k (red t)))`;;

(* The dictionary at zero: at a place w where j / j(q^N)^N is integral with  *)
(* residue t and j(q^N) has no zero mod v, the reduction j / j(q^N)^N - red  *)
(* t vanishes or has positive order at sp w.                                 *)
let place_spec_d7_dict_zero = new_definition
 `place_spec_d7_dict_zero (k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !w t. curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        t IN v /\
        ring_div (modular_function_field_bar k0 hq N) (modular_jbar k0 hq)
          (ring_pow (modular_function_field_bar k0 hq N)
             (modular_jnbar k0 hq N) N) IN w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jnbar k0 hq N) (laurent_const k0 a)) <= &0) /\
        (ring_sub (modular_function_field_bar k0 hq N)
           (ring_div (modular_function_field_bar k0 hq N)
              (modular_jbar k0 hq)
              (ring_pow (modular_function_field_bar k0 hq N)
                 (modular_jnbar k0 hq N) N))
           (laurent_const k0 t) = ring_0(modular_function_field_bar k0 hq N) \/
         &0 < curve_ord (modular_function_field_bar k0 hq N) w
                (ring_sub (modular_function_field_bar k0 hq N)
                   (ring_div (modular_function_field_bar k0 hq N)
                      (modular_jbar k0 hq)
                      (ring_pow (modular_function_field_bar k0 hq N)
                         (modular_jnbar k0 hq N) N))
                   (laurent_const k0 t)))
        ==> ring_sub (x0_function_field k N)
              (ring_div (x0_function_field k N)
                 (modular_jq k)
                 (ring_pow (x0_function_field k N)
                    (laurent_qexpand k N (modular_jq k)) N))
              (laurent_const k (red t)) = ring_0(x0_function_field k N) \/
            &0 < curve_ord (x0_function_field k N) (sp w)
                   (ring_sub (x0_function_field k N)
                      (ring_div (x0_function_field k N)
                         (modular_jq k)
                         (ring_pow (x0_function_field k N)
                            (laurent_qexpand k N (modular_jq k)) N))
                      (laurent_const k (red t)))`;;

(* sppic is compatible with sp on divisor classes of degree 0.               *)
let place_spec_sp_pic0_compat = new_definition
 `place_spec_sp_pic0_compat (k:A ring) (k0:B ring) (hq:real->B) N
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) <=>
  !D. D IN group_carrier(free_abelian_group
            {w | curve_place (k0,modular_function_field_bar k0 hq N)
                             (laurent_const k0) w}) /\
       curve_divisor_degree (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) D = &0
       ==> ?D'. D' IN group_carrier(free_abelian_group
                  {w | curve_place (k,x0_function_field k N)
                                   (laurent_const k) w}) /\
                curve_divisor_degree (k,x0_function_field k N)
                                     (laurent_const k) D' = &0 /\
                D' = frag_extend (frag_of o sp) D /\
                sppic
                 (right_coset (free_abelian_group
                    {w | curve_place
                          (k0,modular_function_field_bar k0 hq N)
                          (laurent_const k0) w})
                   (curve_principal_divisors
                     (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) INTER
                    {e | curve_divisor_degree
                          (k0,modular_function_field_bar k0 hq N)
                          (laurent_const k0) e = &0}) D) =
                right_coset (free_abelian_group
                   {w | curve_place (k,x0_function_field k N)
                                    (laurent_const k) w})
                  (curve_principal_divisors (k,x0_function_field k N)
                     (laurent_const k) INTER
                   {e | curve_divisor_degree (k,x0_function_field k N)
                          (laurent_const k) e = &0}) D'`;;

(* ------------------------------------------------------------------------- *)
(* The structure                                                             *)
(* ------------------------------------------------------------------------- *)

(* A place specialization: sp maps places to places, sppic is a group        *)
(* homomorphism from jzero k0 hq N to the degree 0 class group of            *)
(* x0_function_field k N, and the 13 law fields hold.                        *)
let place_specialization = new_definition
 `place_specialization (k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) <=>
  (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                   (laurent_const k0) w
       ==> curve_place (k,x0_function_field k N) (laurent_const k) (sp w)) /\
  group_homomorphism
   (jzero k0 hq N,curve_pic0 (k,x0_function_field k N) (laurent_const k))
   sppic /\
  place_spec_d0_j k k0 hq N v red sp /\ place_spec_d0_j_pole k k0 hq N v sp /\
  place_spec_d0_jn k k0 hq N v red sp /\
  place_spec_d0_jn_pole k k0 hq N v sp /\
  place_spec_d1 k k0 hq N q sp /\ place_spec_d2 k k0 hq N q sp /\
  place_spec_d4 k k0 hq N sp /\ place_spec_d5 k k0 hq N sp /\
  place_spec_d6_inertia k0 hq N v m sp /\
  place_spec_d6_frobenius k k0 hq N q v m sp /\
  place_spec_d7_dict_infty k k0 hq N v red sp /\
  place_spec_d7_dict_zero k k0 hq N v red sp /\
  place_spec_sp_pic0_compat k k0 hq N sp sppic`;;

(* All fields of a place specialization unfolded.                            *)
let PLACE_SPECIALIZATION_ALT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)).
  place_specialization k k0 hq N q v m red sp sppic <=>
  (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                   (laurent_const k0) w
       ==> curve_place (k,x0_function_field k N) (laurent_const k) (sp w)) /\
  group_homomorphism
   (jzero k0 hq N,curve_pic0 (k,x0_function_field k N) (laurent_const k))
   sppic /\
  (!w a. curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) w /\
         a IN v /\
         &0 < curve_ord (modular_function_field_bar k0 hq N) w
                (ring_sub (modular_function_field_bar k0 hq N)
                   (modular_jbar k0 hq) (laurent_const k0 a))
         ==> &0 < curve_ord (x0_function_field k N) (sp w)
                    (ring_sub (x0_function_field k N) (modular_jq k)
                       (laurent_const k (red a)))) /\
  (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                   (laurent_const k0) w /\
       (!a. a IN v
            ==> curve_ord (modular_function_field_bar k0 hq N) w
                  (ring_sub (modular_function_field_bar k0 hq N)
                     (modular_jbar k0 hq) (laurent_const k0 a)) <= &0)
       ==> curve_ord (x0_function_field k N) (sp w) (modular_jq k) < &0) /\
  (!w a. curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) w /\
         a IN v /\
         &0 < curve_ord (modular_function_field_bar k0 hq N) w
                (ring_sub (modular_function_field_bar k0 hq N)
                   (modular_jnbar k0 hq N) (laurent_const k0 a))
         ==> &0 < curve_ord (x0_function_field k N) (sp w)
                    (ring_sub (x0_function_field k N)
                       (laurent_qexpand k N (modular_jq k))
                       (laurent_const k (red a)))) /\
  (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                   (laurent_const k0) w /\
       (!a. a IN v
            ==> curve_ord (modular_function_field_bar k0 hq N) w
                  (ring_sub (modular_function_field_bar k0 hq N)
                     (modular_jnbar k0 hq N) (laurent_const k0 a)) <= &0)
       ==> curve_ord (x0_function_field k N) (sp w)
             (laurent_qexpand k N (modular_jq k)) < &0) /\
  (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) W
       ==> sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_alpha_bar k0 N q x IN W} =
           frob_on_places_geom_level k q N
            (sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_beta_bar k0 N q x IN W}) \/
           frob_on_places_geom_level k q N
            (sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_alpha_bar k0 N q x IN W}) =
           sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_beta_bar k0 N q x IN W}) /\
  (!u. curve_place (k0,modular_function_field_bar k0 hq N)
                   (laurent_const k0) u /\
       ~(frob_on_places_geom_level k q N
          (frob_on_places_geom_level k q N (sp u)) = sp u)
       ==> ?W0. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W0 /\
                {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_beta_bar k0 N q x IN W0} = u /\
                sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                        hecke_alpha_bar k0 N q x IN W0} =
                frob_on_places_geom_level k q N (sp u) /\
                (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                     ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W0
                           (hecke_beta_bar k0 N q x) =
                         curve_ord (modular_function_field_bar k0 hq N) u x) /\
                !W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    {x | x IN ring_carrier
                              (modular_function_field_bar k0 hq N) /\
                         hecke_beta_bar k0 N q x IN W} = u /\
                    sp {x | x IN ring_carrier
                                  (modular_function_field_bar k0 hq N) /\
                            hecke_alpha_bar k0 N q x IN W} =
                    frob_on_places_geom_level k q N (sp u)
                    ==> W = W0) /\
  (!w'. curve_place (k,x0_function_field k N) (laurent_const k) w'
        ==> ?w. curve_place (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) w /\
                sp w = w') /\
  (!f D. f IN ring_carrier(modular_function_field_bar k0 hq N) /\
         ~(f = ring_0(modular_function_field_bar k0 hq N)) /\
         D IN group_carrier(free_abelian_group
                {w | curve_place (k0,modular_function_field_bar k0 hq N)
                                 (laurent_const k0) w}) /\
         (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                          (laurent_const k0) w
              ==> dest_frag D w =
                  curve_ord (modular_function_field_bar k0 hq N) w f)
         ==> ?g. g IN ring_carrier(x0_function_field k N) /\
                 ~(g = ring_0(x0_function_field k N)) /\
                 !w'. curve_place (k,x0_function_field k N) (laurent_const k) w'
                      ==> dest_frag (frag_extend (frag_of o sp) D) w' =
                          curve_ord (x0_function_field k N) w' g) /\
  (!s w. s IN group_carrier(inertia_group(rational_field,k0) hq
                              (subring_generated k0 v) m) /\
         curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) w
         ==> sp (IMAGE (laurent_coeffmap (k0,k0) s) w) = sp w) /\
  (!s w. is_frobenius_at (rational_field,k0) hq (v,m) q s /\
         curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) w
         ==> sp (IMAGE (laurent_coeffmap (k0,k0) s) w) =
             frob_on_places_geom_level k q N (sp w)) /\
  (!w t. curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) w /\
         t IN v /\
         ring_div (modular_function_field_bar k0 hq N) (modular_jnbar k0 hq N)
           (ring_pow (modular_function_field_bar k0 hq N)
              (modular_jbar k0 hq) N) IN w /\
         (!a. a IN v
              ==> curve_ord (modular_function_field_bar k0 hq N) w
                    (ring_sub (modular_function_field_bar k0 hq N)
                       (modular_jbar k0 hq) (laurent_const k0 a)) <= &0) /\
         (ring_sub (modular_function_field_bar k0 hq N)
            (ring_div (modular_function_field_bar k0 hq N)
               (modular_jnbar k0 hq N)
               (ring_pow (modular_function_field_bar k0 hq N)
                  (modular_jbar k0 hq) N))
            (laurent_const k0 t) = ring_0(modular_function_field_bar k0 hq N) \/
          &0 < curve_ord (modular_function_field_bar k0 hq N) w
                 (ring_sub (modular_function_field_bar k0 hq N)
                    (ring_div (modular_function_field_bar k0 hq N)
                       (modular_jnbar k0 hq N)
                       (ring_pow (modular_function_field_bar k0 hq N)
                          (modular_jbar k0 hq) N))
                    (laurent_const k0 t)))
         ==> ring_sub (x0_function_field k N)
               (ring_div (x0_function_field k N)
                  (laurent_qexpand k N (modular_jq k))
                  (ring_pow (x0_function_field k N) (modular_jq k) N))
               (laurent_const k (red t)) = ring_0(x0_function_field k N) \/
             &0 < curve_ord (x0_function_field k N) (sp w)
                    (ring_sub (x0_function_field k N)
                       (ring_div (x0_function_field k N)
                          (laurent_qexpand k N (modular_jq k))
                          (ring_pow (x0_function_field k N) (modular_jq k) N))
                       (laurent_const k (red t)))) /\
  (!w t. curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) w /\
         t IN v /\
         ring_div (modular_function_field_bar k0 hq N) (modular_jbar k0 hq)
           (ring_pow (modular_function_field_bar k0 hq N)
              (modular_jnbar k0 hq N) N) IN w /\
         (!a. a IN v
              ==> curve_ord (modular_function_field_bar k0 hq N) w
                    (ring_sub (modular_function_field_bar k0 hq N)
                       (modular_jnbar k0 hq N) (laurent_const k0 a)) <= &0) /\
         (ring_sub (modular_function_field_bar k0 hq N)
            (ring_div (modular_function_field_bar k0 hq N)
               (modular_jbar k0 hq)
               (ring_pow (modular_function_field_bar k0 hq N)
                  (modular_jnbar k0 hq N) N))
            (laurent_const k0 t) = ring_0(modular_function_field_bar k0 hq N) \/
          &0 < curve_ord (modular_function_field_bar k0 hq N) w
                 (ring_sub (modular_function_field_bar k0 hq N)
                    (ring_div (modular_function_field_bar k0 hq N)
                       (modular_jbar k0 hq)
                       (ring_pow (modular_function_field_bar k0 hq N)
                          (modular_jnbar k0 hq N) N))
                    (laurent_const k0 t)))
         ==> ring_sub (x0_function_field k N)
               (ring_div (x0_function_field k N)
                  (modular_jq k)
                  (ring_pow (x0_function_field k N)
                     (laurent_qexpand k N (modular_jq k)) N))
               (laurent_const k (red t)) = ring_0(x0_function_field k N) \/
             &0 < curve_ord (x0_function_field k N) (sp w)
                    (ring_sub (x0_function_field k N)
                       (ring_div (x0_function_field k N)
                          (modular_jq k)
                          (ring_pow (x0_function_field k N)
                             (laurent_qexpand k N (modular_jq k)) N))
                       (laurent_const k (red t)))) /\
  (!D. D IN group_carrier(free_abelian_group
             {w | curve_place (k0,modular_function_field_bar k0 hq N)
                              (laurent_const k0) w}) /\
        curve_divisor_degree (k0,modular_function_field_bar k0 hq N)
                             (laurent_const k0) D = &0
        ==> ?D'. D' IN group_carrier(free_abelian_group
                   {w | curve_place (k,x0_function_field k N)
                                    (laurent_const k) w}) /\
                 curve_divisor_degree (k,x0_function_field k N)
                                      (laurent_const k) D' = &0 /\
                 D' = frag_extend (frag_of o sp) D /\
                 sppic
                  (right_coset (free_abelian_group
                     {w | curve_place
                           (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) w})
                    (curve_principal_divisors
                      (k0,modular_function_field_bar k0 hq N)
                      (laurent_const k0) INTER
                     {e | curve_divisor_degree
                           (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) e = &0}) D) =
                 right_coset (free_abelian_group
                    {w | curve_place (k,x0_function_field k N)
                                     (laurent_const k) w})
                   (curve_principal_divisors (k,x0_function_field k N)
                      (laurent_const k) INTER
                    {e | curve_divisor_degree (k,x0_function_field k N)
                           (laurent_const k) e = &0}) D')`,
  REWRITE_TAC[place_specialization; place_spec_d0_j; place_spec_d0_j_pole;
    place_spec_d0_jn; place_spec_d0_jn_pole; place_spec_d1; place_spec_d2;
    place_spec_d4; place_spec_d5; place_spec_d6_inertia;
    place_spec_d6_frobenius; place_spec_d7_dict_infty;
    place_spec_d7_dict_zero; place_spec_sp_pic0_compat]);;

the_interface := modcurve_placespecdef_saved_interface;;
