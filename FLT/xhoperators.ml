(* ========================================================================== *)
(* The rest of the Jacobian J_H(M) layer (the torsion and Tate Galois        *)
(* representations, the Tate action of endomorphisms, jacobian_xh_c) and the *)
(* J_H operators (diamond automorphisms and operators, the generator         *)
(* operators on cohcarrier_gens and their Tate action, the Hecke-diamond     *)
(* inputs), twins of the J_1 definitions of FLT/jonehecke.ml and             *)
(* FLT/jonetatecomm.ml over the J_H definitions of FLT/xhhecke.ml.           *)
(*                                                                            *)
(* Theorems proved here:                                                     *)
(*   IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR                                   *)
(*   DIAMOND_AUT_H_BAR_OF_NOT                                                 *)
(*   DIAMOND_H_BAR_APPLY                                                      *)
(*   DIAMOND_H_BAR_OF_NOT                                                     *)
(*   GEN_OP_H_T                                                               *)
(*   GEN_OP_H_U                                                               *)
(*   GEN_OP_H_DIA                                                             *)
(*   JACOBIAN_XH_TORSION_GALOIS_REP_APPLY                                     *)
(*   JACOBIAN_XH_COE_TORSION_GALOIS_REP_APPLY                                 *)
(*   JACOBIAN_XH_TATE_GALOIS_REP_APPLY_COE                                    *)
(*   JACOBIAN_XH_TATE_END_APPLY_COE                                           *)
(*   TATE_GEN_OP_H_APPLY_COE                                                  *)
(*   HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG                          *)
(*   HECKE_DIAMOND_INPUTS_H_ALL_IS_DIAMOND_AUT_H_BAR                          *)
(*                                                                            *)
(* Definitions (each in its own box below):                                  *)
(* jacobian_xh_torsion_galois_rep, jacobian_xh_tate_galois_rep,              *)
(* jacobian_xh_tate_end, jacobian_xh_c, is_diamond_aut_h_bar,                *)
(* diamond_aut_h_bar, diamond_h_bar, gen_op_h, tate_gen_op_h,                *)
(* hecke_diamond_inputs_h_all.                                               *)
(* ========================================================================== *)
(* Pruned for this repository: 3 of the 14 theorems of this file are kept.   *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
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
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
needs "100/green.ml";;
needs "FLT/xhhecke.ml";;

let xhoperators_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* jacobian_xh_c: the degree-zero Picard group of xh_function_field_c k M H  *)
(* over k (twin of jone_c).                                                  *)
(* ------------------------------------------------------------------------- *)

let jacobian_xh_c = new_definition
 `jacobian_xh_c (k:A ring) (M:num) (H:int->bool) =
        curve_pic0 (k,xh_function_field_c k M H) (laurent_const k)`;;

(* ------------------------------------------------------------------------- *)
(* is_diamond_aut_h_bar: s sends the base change of every ratio of two forms *)
(* for Gamma_H(M) with integral q-expansions to the base change of some y in *)
(* xh_function_field M H whose complex image times the slashed denominator   *)
(* (by any gm IN congruence_subgroup_0 M with upper-left entry d mod M) is   *)
(* the slashed numerator.                                                    *)
(* ------------------------------------------------------------------------- *)

let is_diamond_aut_h_bar = new_definition
 `is_diamond_aut_h_bar (k:B ring) (h:real->B) (M:num) (H:int->bool) (d:num) s
     <=>
        coprime(d,M) /\
        !w f g (pf:(1->num)->int) (pg:(1->num)->int) gm.
          modular_form w (gammaH M {n | &n IN H}) f /\
          modular_form w (gammaH M {n | &n IN H}) g /\
          is_integral_qexp f pf /\ is_integral_qexp g pg /\
          ~(int_series_c rational_field pg =
            ring_0 (laurent_field rational_field)) /\
          gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M)
          ==> ?y. y IN ring_carrier(xh_function_field M H) /\
                  s (laurent_coeffmap (rational_field,k) h
                      (ring_div (laurent_field rational_field)
                        (int_series_c rational_field pf)
                        (int_series_c rational_field pg))) =
                  laurent_coeffmap (rational_field,k) h y /\
                  ring_mul (laurent_field complex_ring)
                   (laurent_coeffmap (rational_field,complex_ring) Cx y)
                   (slash_qexp_c w g gm) =
                  slash_qexp_c w f gm`;;

(* ------------------------------------------------------------------------- *)
(* diamond_aut_h_bar: a choice of such an automorphism when one exists, else *)
(* the identity.                                                             *)
(* ------------------------------------------------------------------------- *)

let diamond_aut_h_bar = new_definition
 `diamond_aut_h_bar (k:B ring) (h:real->B) (M:num) (H:int->bool) (d:num) =
        if (?s. s IN group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k))
            /\ is_diamond_aut_h_bar k h M H d s) then @s. s IN
            group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k))
            /\ is_diamond_aut_h_bar k h M H d s
        else I`;;

(* ------------------------------------------------------------------------- *)
(* IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR: the choice is one.                *)
(* ------------------------------------------------------------------------- *)

let IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d.
        (?s. s IN group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k))
            /\ is_diamond_aut_h_bar k h M H d s)
        ==> diamond_aut_h_bar k h M H d IN group_carrier(galois_group
            (k,laurent_base_change (rational_field,k) h (xh_function_field M
            H)) (laurent_const k)) /\
            is_diamond_aut_h_bar k h M H d (diamond_aut_h_bar k h M H d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[diamond_aut_h_bar] THEN
  FIRST_X_ASSUM(ACCEPT_TAC o SELECT_RULE));;

(* ------------------------------------------------------------------------- *)
(* DIAMOND_AUT_H_BAR_OF_NOT: else the identity.                              *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_H_BAR_OF_NOT = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d.
        ~(?s. s IN group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k))
            /\ is_diamond_aut_h_bar k h M H d s) ==> diamond_aut_h_bar k h M H
            d = I`,
  SIMP_TAC[diamond_aut_h_bar]);;

(* ------------------------------------------------------------------------- *)
(* diamond_h_bar: the diamond operator on divisor classes through places     *)
(* (twin of diamond_one_bar).                                                *)
(* ------------------------------------------------------------------------- *)

let diamond_h_bar = new_definition
 `diamond_h_bar (k:B ring) (h:real->B) (M:num) (H:int->bool) (d:num) =
        IMAGE (frag_extend (frag_of o IMAGE (diamond_aut_h_bar k h M H d)))`;;

(* ------------------------------------------------------------------------- *)
(* gen_op_h: the operator of a generator of cohcarrier_gens M S              *)
(* (FLT/heckeinst.ml): the Hecke operator at INL l, the diamond operator at  *)
(* INR d.                                                                    *)
(* ------------------------------------------------------------------------- *)

let gen_op_h = define
 `(gen_op_h (k:B ring) (h:real->B) (M:num) (H:int->bool) (INL l:num+int) =
        hecke_operator_h_along k h M H l) /\
  (gen_op_h (k:B ring) (h:real->B) (M:num) (H:int->bool) (INR d:num+int) =
        diamond_h_bar k h M H (num_of_int d))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_diamond_inputs_h_all: the Hecke inputs at every prime and a diamond *)
(* automorphism for every unit d (twin of hecke_diamond_inputs_all).         *)
(* ------------------------------------------------------------------------- *)

let hecke_diamond_inputs_h_all = new_definition
 `hecke_diamond_inputs_h_all (k:B ring) (h:real->B) (M:num) (H:int->bool) <=>
        (!l. prime l ==> hecke_inputs_h_along k h M H l) /\
        (!d. coprime(d,M) ==> (?s. s IN group_carrier(galois_group
            (k,laurent_base_change (rational_field,k) h (xh_function_field M
            H)) (laurent_const k)) /\ is_diamond_aut_h_bar k h M H d s))`;;

(* ------------------------------------------------------------------------- *)
(* HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
        hecke_diamond_inputs_h_all k h M H /\ prime l
        ==> hecke_inputs_h_along k h M H l`,
  SIMP_TAC[hecke_diamond_inputs_h_all]);;

(* ------------------------------------------------------------------------- *)
(* HECKE_DIAMOND_INPUTS_H_ALL_IS_DIAMOND_AUT_H_BAR.                          *)
(* ------------------------------------------------------------------------- *)

the_interface := xhoperators_saved_interface;;
