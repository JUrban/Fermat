(* ========================================================================== *)
(* The Jacobian J_H(M) of X_H(M), the Hecke correspondences of X_H(M) and     *)
(* their operators on degree-zero divisor classes (twins of the J_1           *)
(* definitions of FLT/jonehecke.ml), the compositum degree of the two Hecke  *)
(* fields of X_H(M) (twin of the X_1 theorem of FLT/jonehecke_comm.ml, via   *)
(* Gamma_H(M) analogues of its group-theoretic lemmas) and the commutation   *)
(* of the Hecke operators of X_H(M) at two primes (twin of                   *)
(* FLT/jonehecke_opcomm.ml, through its generic lemma on divisor             *)
(* correspondences along commuting field endomorphisms). H is a set of       *)
(* integers read modulo M, a subgroup of the units by zmod_unit_subgroup M   *)
(* {n | &n IN H}, as in FLT/mf_levelhgauss.ml.                               *)
(*                                                                            *)
(* Theorems proved here:                                                     *)
(*   HECKE_OPERATOR_H_ALONG_EQ                                               *)
(*   HECKE_OPERATOR_H_ALONG_OF_NOT                                           *)
(*   RELFINRANK_XH_HECKE_COMPOSITUM_EQ_MUL                                   *)
(*   HECKE_OPERATOR_H_ALONG_COMM                                             *)
(*                                                                            *)
(* Definitions (each in its own box below): xh_top_function_field_c,         *)
(* jacobian_xh, hecke_alpha_h_bar, hecke_beta_h_defined,                     *)
(* hecke_beta_h_bar_ring_hom_of, hecke_beta_h_bar_of, hecke_beta_h_bar,      *)
(* hecke_alpha_h_bar_integral, hecke_beta_h_bar_integral, hecke_div_h_bar,   *)
(* hecke_pic0_h_bar, hecke_div_h_bar_transpose, hecke_pic0_h_bar_transpose,  *)
(* hecke_inputs_h_along, hecke_operator_h_along.                             *)
(*                                                                            *)
(* General lemmas and helpers (top-level): GAMMA0_STRETCH_INTER,             *)
(* GAMMAH_INTER_GAMMA0_STRETCH_INTER,                                        *)
(* GAMMAH_EQ_MUL_GAMMAH_INTER_GAMMA0_COPRIME,                                *)
(* GAMMAH_INTER_GAMMA0_INDEX_LE_COPRIME, FINITE_GAMMAH_COSETS,               *)
(* GAMMAH_INTER_GAMMA0_STRETCH,                                              *)
(* FORM_RATIO_FIELD_GAMMAH_SUBSET_QEXP_FUNCTION_FIELD_C,                     *)
(* QEXP_FUNCTION_FIELD_C_GAMMAH_DEGREE_LE_INDEX,                             *)
(* QEXPAND_MODULAR_JQ_IN_QEXPAND_ADJOIN_INTER,                               *)
(* XH_HECKE_COMPOSITUM_DEGREE_MUL_C, LAURENT_BASE_CHANGE_XH_HECKE_DEGREES,   *)
(* HECKE_PIC0_H_BAR_HOMOMORPHISM, HECKE_OPERATOR_H_ALONG_COMM_OF_DIV_COMM,   *)
(* HECKE_DIV_H_BAR_COMM.                                                     *)
(* ========================================================================== *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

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
needs "FLT/mf_fldefs.ml";;
needs "FLT/jonehecke_opcomm.ml";;

let xhhecke_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* xh_top_function_field_c: the field of q-expansions for Gamma_H(M) INTER   *)
(* Gamma0(t) over k (H read mod M as in xh_function_field_c).                *)
(* ------------------------------------------------------------------------- *)

let xh_top_function_field_c = new_definition
 `xh_top_function_field_c (k:A ring) (M:num) (H:int->bool) (t:num) =
    qexp_function_field_c k
        (gammaH M {n | &n IN H} INTER congruence_subgroup_0 t)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_alpha_h_bar: the degeneracy map from the base change of             *)
(* xh_function_field M H to that of xh_top_function_field_c rational_field M *)
(* H (M * m): the inclusion.                                                 *)
(* ------------------------------------------------------------------------- *)

let hecke_alpha_h_bar = new_definition
 `hecke_alpha_h_bar (l:B ring) (M:num) (H:int->bool) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) = x`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_h_defined: q-expansion along m carries xh_function_field M H   *)
(* into xh_top_function_field_c rational_field M H (M * m).                  *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_h_defined = new_definition
 `hecke_beta_h_defined (M:num) (H:int->bool) (m:num) <=>
        !y. y IN ring_carrier(xh_function_field M H)
            ==> laurent_qexpand rational_field m y IN
                ring_carrier(xh_top_function_field_c rational_field M H (M *
                    m))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_h_bar_ring_hom_of: the q-expansion map along m.                *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_h_bar_ring_hom_of = new_definition
 `hecke_beta_h_bar_ring_hom_of (l:B ring) (M:num) (H:int->bool) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) = laurent_qexpand l m x`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_h_bar_of: the same map as an algebra map.                      *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_h_bar_of = new_definition
 `hecke_beta_h_bar_of (l:B ring) (M:num) (H:int->bool) (m:num) =
        hecke_beta_h_bar_ring_hom_of l M H m`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_h_bar: the second degeneracy map: q-expansion along m when     *)
(* hecke_beta_h_defined M H m holds, else the inclusion.                     *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_h_bar = new_definition
 `hecke_beta_h_bar (l:B ring) (M:num) (H:int->bool) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) =
        if hecke_beta_h_defined M H m then hecke_beta_h_bar_of l M H m x
        else hecke_alpha_h_bar l M H m x`;;

(* ------------------------------------------------------------------------- *)
(* hecke_div_h_bar: the Hecke correspondence on divisors: the pushforward    *)
(* along hecke_alpha_h_bar of the pullback along hecke_beta_h_bar (as        *)
(* hecke_div_bar).                                                           *)
(* ------------------------------------------------------------------------- *)

let hecke_div_h_bar = new_definition
  `hecke_div_h_bar (l:B ring) (h:real->B) (M:num) (H:int->bool) (m:num)
    (d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) =
  curve_divisor_pushforward
   (laurent_base_change (rational_field,l) h
     (xh_function_field M H),
    laurent_base_change (rational_field,l) h
     (xh_top_function_field_c rational_field M H (M * m)))
   (hecke_alpha_h_bar l M H m)
   (curve_divisor_pullback
     (l,laurent_base_change (rational_field,l) h
          (xh_function_field M H),
      laurent_base_change (rational_field,l) h
       (xh_top_function_field_c rational_field M H (M * m)))
     (laurent_const l) (hecke_beta_h_bar l M H m) d)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_pic0_h_bar: the induced map on degree-zero divisor classes (as      *)
(* hecke_pic0_bar).                                                          *)
(* ------------------------------------------------------------------------- *)

let hecke_pic0_h_bar = new_definition
  `hecke_pic0_h_bar (l:B ring) (h:real->B) (M:num) (H:int->bool) (m:num)
    (c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
  right_coset
   (free_abelian_group
     {v | curve_place
           (l,laurent_base_change (rational_field,l) h
                (xh_function_field M H))
           (laurent_const l) v})
   (curve_principal_divisors
     (l,laurent_base_change (rational_field,l) h
          (xh_function_field M H))
     (laurent_const l) INTER
    {e | curve_divisor_degree
          (l,laurent_base_change (rational_field,l) h
               (xh_function_field M H))
          (laurent_const l) e = &0})
   (hecke_div_h_bar l h M H m (@d. d IN c))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_div_h_bar_transpose: the transposed correspondence: the             *)
(* pushforward along hecke_beta_h_bar of the pullback along                  *)
(* hecke_alpha_h_bar.                                                        *)
(* ------------------------------------------------------------------------- *)

let hecke_div_h_bar_transpose = new_definition
  `hecke_div_h_bar_transpose (l:B ring) (h:real->B) (M:num) (H:int->bool)
      (m:num)
    (d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) =
  curve_divisor_pushforward
   (laurent_base_change (rational_field,l) h
     (xh_function_field M H),
    laurent_base_change (rational_field,l) h
     (xh_top_function_field_c rational_field M H (M * m)))
   (hecke_beta_h_bar l M H m)
   (curve_divisor_pullback
     (l,laurent_base_change (rational_field,l) h
          (xh_function_field M H),
      laurent_base_change (rational_field,l) h
       (xh_top_function_field_c rational_field M H (M * m)))
     (laurent_const l) (hecke_alpha_h_bar l M H m) d)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_pic0_h_bar_transpose: the same on degree-zero divisor classes.      *)
(* ------------------------------------------------------------------------- *)

let hecke_pic0_h_bar_transpose = new_definition
  `hecke_pic0_h_bar_transpose (l:B ring) (h:real->B) (M:num) (H:int->bool)
      (m:num)
    (c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
  right_coset
   (free_abelian_group
     {v | curve_place
           (l,laurent_base_change (rational_field,l) h
                (xh_function_field M H))
           (laurent_const l) v})
   (curve_principal_divisors
     (l,laurent_base_change (rational_field,l) h
          (xh_function_field M H))
     (laurent_const l) INTER
    {e | curve_divisor_degree
          (l,laurent_base_change (rational_field,l) h
               (xh_function_field M H))
          (laurent_const l) e = &0})
   (hecke_div_h_bar_transpose l h M H m (@d. d IN c))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_inputs_h_along: the inputs of the Hecke correspondence at level M   *)
(* along l: hecke_beta_h_defined M H l and the inputs of hecke_inputs_along  *)
(* (FLT/jzerohecke.ml) for the two fields of level M.                        *)
(* ------------------------------------------------------------------------- *)

let hecke_inputs_h_along = new_definition
  `hecke_inputs_h_along (k:B ring) (h:real->B) (M:num) (H:int->bool) (l:num) <=>
        hecke_beta_h_defined M H l /\
        field_extension (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H))
                        (laurent_const k) /\
        finite_extension
         (laurent_base_change (rational_field,k) h (xh_function_field M H),
          laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l)))
         (hecke_beta_h_bar k M H l) /\
        algebraic_extension
         (laurent_base_change (rational_field,k) h (xh_function_field M H),
          laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l)))
         (hecke_alpha_h_bar k M H l) /\
        ring_homomorphism(rational_field,k) h /\ ~(l = 0) /\
        (!v. curve_place (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H))
                         (laurent_const k) v
             ==> nsum
                  {w | curve_place (k,laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l)))
                        (hecke_beta_h_bar k M H l o laurent_const k) w /\
                       !x. x IN ring_carrier(laurent_base_change
                           (rational_field,k) h (xh_function_field M H))
                           ==> (hecke_beta_h_bar k M H l x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated
                          (laurent_base_change (rational_field,k) h
                              (xh_function_field M H)) v,
                         subring_generated
                          (laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l))) w)
                        (hecke_beta_h_bar k M H l)
                        {y | y IN w /\
                             (y = ring_0
                                   (laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l))) \/
                              ~(ring_inv
                                 (laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l))) y IN
                                w))} *
                       curve_place_degree
                        (k,laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l)))
                        (hecke_beta_h_bar k M H l o laurent_const k) w) =
                 extension_degree
                  (laurent_base_change (rational_field,k) h (xh_function_field
                      M H),
                   laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l)))
                  (hecke_beta_h_bar k M H l) *
                 curve_place_degree (k,laurent_base_change (rational_field,k)
                     h (xh_function_field M H))
                  (laurent_const k) v) /\
        (!d. d IN curve_principal_divisors
                   (k,laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l)))
                   (hecke_alpha_h_bar k M H l o laurent_const k)
             ==> curve_divisor_pushforward
                  (laurent_base_change (rational_field,k) h (xh_function_field
                      M H),
                   laurent_base_change (rational_field,k) h
                (xh_top_function_field_c rational_field M H (M * l)))
                  (hecke_alpha_h_bar k M H l) d IN
                 curve_principal_divisors (k,laurent_base_change
                     (rational_field,k) h (xh_function_field M H))
                  (laurent_const k))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_operator_h_along: hecke_pic0_h_bar k h M H l when the inputs        *)
(* hold, else the zero map of the degree-zero Picard group.                  *)
(* ------------------------------------------------------------------------- *)

let hecke_operator_h_along = new_definition
  `hecke_operator_h_along (k:B ring) (h:real->B) (M:num) (H:int->bool) (l:num) =
        if hecke_inputs_h_along k h M H l then hecke_pic0_h_bar k h M H l
        else (\c. group_id(curve_pic0 (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k)))`;;

(* ------------------------------------------------------------------------- *)
(* HECKE_OPERATOR_H_ALONG_EQ: the operator is the correspondence when the    *)
(* inputs hold.                                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_H_ALONG_EQ = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
        hecke_inputs_h_along k h M H l
        ==> hecke_operator_h_along k h M H l = hecke_pic0_h_bar k h M H l`,
  SIMP_TAC[hecke_operator_h_along]);;

(* ------------------------------------------------------------------------- *)
(* HECKE_OPERATOR_H_ALONG_OF_NOT: and the zero map otherwise.                *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_H_ALONG_OF_NOT = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
        ~hecke_inputs_h_along k h M H l
        ==> hecke_operator_h_along k h M H l = (\c. group_id(curve_pic0
            (k,laurent_base_change (rational_field,k) h (xh_function_field M
            H)) (laurent_const k)))`,
  SIMP_TAC[hecke_operator_h_along]);;

(* Stretching a matrix of Gamma0(Mmn) into Gamma0(Mn).                        *)

let GAMMA0_STRETCH_INTER = prove
 (`!M m n A. ~(m = 0) /\ A IN congruence_subgroup_0 (M * m * n)
             ==> ?B. B IN congruence_subgroup_0 (M * n) /\
                     B$1$1 = A$1$1 /\
                     B$1$2 = &m * A$1$2 /\ &m * B$2$1 = A$2$1 /\
                     B$2$2 = A$2$2`,
  REPEAT GEN_TAC THEN SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN UNDISCH_TAC `&(M * m * n) divides (c:int)` THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `(ring_mat2 a (&m * b) (&M * &n * e) d:mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              int_divides; GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> not(is_neg(concl th))))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC);;

(* Stretching a matrix of Gamma_H(M) INTER Gamma0(Mmn) into Gamma_H(M) INTER  *)
(* Gamma0(Mn).                                                                *)

let GAMMAH_INTER_GAMMA0_STRETCH_INTER = prove
 (`!M (H:num->bool) m n A.
     ~(m = 0) /\ A IN gammaH M H INTER congruence_subgroup_0 (M * m * n)
     ==> ?B. B IN gammaH M H INTER congruence_subgroup_0 (M * n) /\
             B$1$1 = A$1$1 /\
             B$1$2 = &m * A$1$2 /\ &m * B$2$1 = A$2$1 /\
             B$2$2 = A$2$2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `m:num`; `n:num`; `A:mat2`] GAMMA0_STRETCH_INTER) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `B:mat2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `A IN gammaH M H` THEN REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`(M:num) * (n:num)`; `M:num`] GAMMA0_MONO) THEN
  ANTS_TAC THENL [SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Gamma_H(M) is the product of Gamma_H(M) INTER Gamma0(Ml) and Gamma_H(M)    *)
(* INTER Gamma0(Ml') for coprime l and l'.                                    *)

let GAMMAH_EQ_MUL_GAMMAH_INTER_GAMMA0_COPRIME = prove
 (`!M (H:num->bool) l l' g.
        1 IN H /\ ~(l = 0) /\ coprime(l,l') /\ g IN gammaH M H
        ==> ?a b. a IN gammaH M H INTER congruence_subgroup_0 (M * l) /\
                  b IN gammaH M H INTER congruence_subgroup_0 (M * l') /\
                      g = ring_matrix_mul integer_ring a b`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:mat2`,`g:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_INTER; IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              num_coprime] THEN
  MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `C:int`; `D:int`] THEN STRIP_TAC THEN
  UNDISCH_TAC `&M divides (C:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`&l:int`; `D:int`; `&M * c:int`]
    INT_COPRIME_ADD_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `A * D - B * (&M * c):int = &1` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  MP_TAC(ISPECL [`(D + t * (&M * c)) * &l':int`; `--c:int`; `&l:int`]
    INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_COPRIME_LMUL] THEN
    ASM_MESON_TAC[INT_COPRIME_SYM];
    DISCH_THEN(X_CHOOSE_TAC `s:int`)] THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_mat2 (A + (B + t * A) * (&M * &l' * s)) (B + t * A)
      (&M * c + (D + t * (&M * c)) * (&M * &l' * s)) (D + t * (&M * c)):mat2)`;
    `(ring_mat2 (&1) (--t) (--(&M * &l' * s)) (&1 + &M * &l' * s * t):mat2)`]
    THEN
  REWRITE_TAC[IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN
  (let cl = REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in
      not(is_neg c) && not(can (term_match [] `coprime(x:int,y)`) c) &&
      not(can (dest_binary "IN") c)))) THEN
     POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC in
   FIRST [cl; EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN cl;
          EXISTS_TAC `1:num` THEN ASM_REWRITE_TAC[] THEN cl]));;

(* The coset count bound for Gamma_H(M) INTER Gamma0(Ml') from that product   *)
(* decomposition.                                                             *)

let GAMMAH_INTER_GAMMA0_INDEX_LE_COPRIME = prove
 (`!M (H:num->bool) l l'.
        ~(M = 0) /\ ~(l = 0) /\ ~(l' = 0) /\ coprime(l,l') /\
        zmod_unit_subgroup M H
        ==> CARD (IMAGE (right_coset modular_group
                           (gammaH M H INTER congruence_subgroup_0 (M * l')))
                               (gammaH M H)) <=
            CARD (IMAGE (\A. right_coset modular_group
                               (congruence_subgroup_0 (l * (M * l')) INTER
                                (gammaH M H INTER
                                 congruence_subgroup_0 (M * l))) A)
                        (gammaH M H INTER congruence_subgroup_0 (M * l)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 (l * (M * l')) INTER
       (gammaH M H INTER congruence_subgroup_0 (M * l)) =
    (gammaH M H INTER congruence_subgroup_0 (M * l)) INTER
        (gammaH M H INTER congruence_subgroup_0 (M * l'))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `congruence_subgroup_0 (l * (M * l')) INTER
         congruence_subgroup_0 (M * l) =
      congruence_subgroup_0 (M * l) INTER congruence_subgroup_0 (M * l')`
    MP_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_INTER;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  GSYM INT_OF_NUM_MUL] THEN
      UNDISCH_TAC `coprime(l:num,l')` THEN REWRITE_TAC[num_coprime] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN gammaH M H
        ==> ?a b. a IN gammaH M H INTER congruence_subgroup_0 (M * l) /\
                  b IN gammaH M H INTER congruence_subgroup_0 (M * l') /\
                      g = ring_matrix_mul integer_ring a b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAH_EQ_MUL_GAMMAH_INTER_GAMMA0_COPRIME
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE (right_coset modular_group
       ((gammaH M H INTER congruence_subgroup_0 (M * l)) INTER
        (gammaH M H INTER congruence_subgroup_0 (M *
           l'))))
       (gammaH M H INTER congruence_subgroup_0 (M * l)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_cosets modular_group
        ((gammaH M H INTER congruence_subgroup_0 (M * l)) INTER
                             (gammaH M H INTER
                              congruence_subgroup_0 (M * l')))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `congruence_subgroup_1 (M * l * l')` THEN
      ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1; MULT_EQ_0;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
          GAMMAH_SUBGROUP;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_OF_INTER] THEN
      MATCH_MP_TAC(SET_RULE
       `!s t g a b. (s:mat2->bool) SUBSET t /\ t SUBSET g /\
                    s SUBSET a /\ s SUBSET b
                    ==> s SUBSET (g INTER a) INTER (g INTER b)`) THEN
      EXISTS_TAC `congruence_subgroup_1 M` THEN
      ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMAH] THEN
      REWRITE_TAC[SUBSET; FORALL_MAT2; IN_GAMMA1;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  GSYM INT_OF_NUM_MUL] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
      REWRITE_TAC[group_cosets; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[GAMMAH_SUBSET_SL2Z; SUBSET; IN_INTER]];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC RIGHT_COSETS_CARD_LE_OF_MUL_DECOMPOSITION THEN
  ASM_SIMP_TAC[SUBGROUP_OF_INTER; GAMMAH_SUBGROUP;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               SL2Z_GROUP]);;

(* Stretching a matrix of Gamma_H(M) INTER Gamma0(Mm) into Gamma_H(M).        *)

let GAMMAH_INTER_GAMMA0_STRETCH = prove
 (`!M (H:num->bool) m A. ~(m = 0) /\
  A IN gammaH M H INTER congruence_subgroup_0 (M * m)
           ==> ?B. B IN gammaH M H /\ B$1$1 = A$1$1 /\
                   B$1$2 = &m * A$1$2 /\ &m * B$2$1 = A$2$1 /\
                   B$2$2 = A$2$2`,
  REPEAT GEN_TAC THEN SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_INTER; IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN UNDISCH_TAC `&(M * m) divides (c:int)` THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `(ring_mat2 a (&m * b) (&M * e) d:mat2)` THEN
  REWRITE_TAC[IN_GAMMAH; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    not(is_neg(concl th)) && not(can (dest_binary "IN") (concl th))))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC);;

(* The field generated by ratios of modular forms of level Gamma_H(N) lies in *)
(* the q-expansion field.                                                     *)

let FORM_RATIO_FIELD_GAMMAH_SUBSET_QEXP_FUNCTION_FIELD_C = prove
 (`!N (H:int->bool). ~(N = 0) /\ zmod_unit_subgroup N {n | &n IN H}
       ==> ring_carrier(subfield_generated (laurent_field complex_ring)
            (IMAGE (\c. laurent_embed complex_ring
                          (poly_const complex_ring c)) (:complex) UNION
             {x | ?k f g. modular_form k (gammaH N {n | &n IN H}) f /\
                          modular_form k (gammaH N {n | &n IN H}) g /\
                          ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                          x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m. qcoefficient (&1) g (m one)))}))
           SUBSET ring_carrier(qexp_function_field_c complex_ring (gammaH N {n
               | &n IN H}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp_function_field_c complex_ring (gammaH N {n | &n IN H}) =
                laurent_base_change (rational_field,complex_ring) Cx
                  (xh_function_field N H)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[xh_function_field; xh_function_field_c;
                 LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[laurent_base_change; SUBFIELD_SUBFIELD_GENERATED]] THEN
  REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:complex` THEN
    ASM_SIMP_TAC[xh_function_field; xh_function_field_c;
                 LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[GSYM laurent_const] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MP_TAC(ISPEC `complex_ring` LRF_EMBED) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; laurent_const] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
      COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE; FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC
      `x:(((1->num)->complex)#((1->num)->complex))->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC QEXP_RATIO_IN_LAURENT_BASE_CHANGE_XH_FIELD THEN
  EXISTS_TAC `w:num` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(!n. qcoefficient (&1) g n = Cx(&0))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`&1:real`; `g:complex->complex`; `\z:complex. Cx(&0)`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID]);;

(* The degree of the Gamma_H(M) INTER Gamma0(Ml') field over the Gamma_H(M)   *)
(* field is at most the index.                                                *)

let QEXP_FUNCTION_FIELD_C_GAMMAH_DEGREE_LE_INDEX =
  let aat = `\G:mat2->bool. subfield_generated (laurent_field complex_ring)
     (IMAGE (\c. laurent_embed complex_ring (poly_const complex_ring c))
            (:complex) UNION
      {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                   ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                   x = ring_div (laurent_field complex_ring)
                    (laurent_embed complex_ring
                     (\m. qcoefficient (&1) f (m one)))
                    (laurent_embed complex_ring
                      (\m. qcoefficient (&1) g (m one)))})` in
  let aa g = rand(concl(BETA_CONV(mk_comb(aat,g)))) in
  let g1 = `gammaH M {n | &n IN (H:int->bool)}`
  and gb = `gammaH M {n | &n IN (H:int->bool)}
            INTER congruence_subgroup_0 (M * l')` in
  prove
 (`!M (H:int->bool) l'.
     ~(M = 0) /\ ~(l' = 0) /\ zmod_unit_subgroup M {n | &n IN H}
     ==> finite_extension(qexp_function_field_c complex_ring (gammaH M {n | &n
         IN H}),
           qexp_function_field_c complex_ring
             (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * l'))) I
                 /\
         extension_degree(qexp_function_field_c complex_ring (gammaH M {n | &n
             IN H}),
           qexp_function_field_c complex_ring
             (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * l'))) I
                 <=
         CARD (IMAGE (right_coset modular_group
                       (gammaH M {n | &n IN H} INTER
                        congruence_subgroup_0 (M * l'))) (gammaH
                           M {n | &n IN H}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)} /\ (&1:int) IN H`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[zmod_unit_subgroup]; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [g1; gb; mk_icomb(`ring_carrier:(A)ring->A->bool`, aa g1);
                 mk_icomb(`ring_carrier:(A)ring->A->bool`, aa gb)]
    RELRANK_ADJOIN_QEXPANSION_DIV_LE_REL_INDEX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 SUBGROUP_OF_INTER;
                 INTER_SUBSET; IN_INTER; MAT2_TPOW_IN_GAMMAH;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION]
    THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC (mk_comb(`group_cosets modular_group`, gb)) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `congruence_subgroup_1 (M * l')` THEN
      ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1; MULT_EQ_0;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   GAMMAH_SUBGROUP; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                   SUBGROUP_OF_INTER] THEN
      MATCH_MP_TAC(SET_RULE
       `!s t g a. (s:mat2->bool) SUBSET t /\ t SUBSET g /\ s SUBSET a
                  ==> s SUBSET g INTER a`) THEN
      EXISTS_TAC `congruence_subgroup_1 (M:num)` THEN
      ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMAH] THEN
      REWRITE_TAC[SUBSET; FORALL_MAT2; IN_GAMMA1;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  GSYM INT_OF_NUM_MUL] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
      REWRITE_TAC[group_cosets; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[GAMMAH_SUBSET_SL2Z; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(aa g1, `qexp_function_field_c complex_ring (gammaH M {n
      | &n IN (H:int->bool)})`))
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
      ASM_SIMP_TAC[FORM_RATIO_FIELD_GAMMAH_SUBSET_QEXP_FUNCTION_FIELD_C];
      REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C;
                  QEXP_FUNCTION_FIELD_C_SUBSET_FORM_RATIO_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_icomb(mk_icomb(`(SUBSET):(A->bool)->(A->bool)->bool`,
     mk_icomb(`ring_carrier:(A)ring->A->bool`, aa g1)),
     mk_icomb(`ring_carrier:(A)ring->A->bool`, aa gb)))
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_SUBSET; INTER_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SET_RULE `!s t:A->bool. s SUBSET t ==> s INTER t = s`;
               SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[QEXP_FUNCTION_FIELD_C; ETA_AX]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBRING_GENERATED_BY_SUBFIELD_GENERATED]) THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`;
    `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
     int_form_ratios_c complex_ring (gammaH M {n | &n IN (H:int->bool)})`;
    `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
     int_form_ratios_c complex_ring (gammaH M {n | &n IN (H:int->bool)} INTER
         congruence_subgroup_0 (M * l'))`;
    rand(aa gb)] EXTENSION_DEGREE_SUBFIELD_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ACCEPT_TAC(REWRITE_RULE[QEXP_FUNCTION_FIELD_C]
             (SPEC `gammaH M {n | &n IN (H:int->bool)} INTER
              congruence_subgroup_0 (M * l')`
               QEXP_FUNCTION_FIELD_C_SUBSET_FORM_RATIO_FIELD));
           MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
           MP_TAC(ISPECL [`complex_ring`; `gammaH M {n | &n IN (H:int->bool)}`;
             `gammaH M {n | &n IN (H:int->bool)} INTER
                 congruence_subgroup_0 (M * l')`]
                 INT_FORM_RATIOS_C_MONO) THEN
           REWRITE_TAC[INTER_SUBSET] THEN SET_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_TRANS]]);;

(* The expansion of j at m(Mm') lies in the field generated by the            *)
(* m-expansions of any G INTER Gamma0(Mm').                                   *)

let QEXPAND_MODULAR_JQ_IN_QEXPAND_ADJOIN_INTER = prove
 (`!(k:A ring) (G:mat2->bool) M m m'.
     field k /\ ~(M = 0) /\ ~(m = 0) /\ ~(m' = 0)
     ==> laurent_qexpand k (m * (M * m')) (modular_jq k) IN
         ring_carrier(subfield_generated (laurent_field k)
          (IMAGE (laurent_const k) (ring_carrier k) UNION
           IMAGE (laurent_qexpand k m)
            (ring_carrier(qexp_function_field_c k
              (G INTER congruence_subgroup_0 (M * m'))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k (M * m') (modular_jq k) IN
    ring_carrier(qexp_function_field_c (k:A ring)
     ((G:mat2->bool) INTER congruence_subgroup_0 (M * m')))`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT; IN_UNION] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST]; DISJ2_TAC] THEN
    MATCH_MP_TAC QEXPAND_MODULAR_JQ_IN_INT_FORM_RATIOS_C THEN
    ASM_REWRITE_TAC[MULT_EQ_0; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k (m * (M * m')) (modular_jq k) =
    laurent_qexpand (k:A ring) m (laurent_qexpand k (M * m') (modular_jq k))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_QEXPAND THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `group_carrier modular_group`]
           MODULAR_JQ_IN_INT_FORM_RATIOS_C) THEN
    MP_TAC(ISPECL [`k:A ring`; `group_carrier modular_group`]
           INT_FORM_RATIOS_C_SUBSET_LAURENT) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
  REWRITE_TAC[UNION_SUBSET; IN_UNION] THEN
  CONJ_TAC THENL [ALL_TAC; DISJ2_TAC THEN ASM SET_TAC[]] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST] THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET;
                QEXP_FUNCTION_FIELD_C]);;

(* The compositum degree of the two Hecke fields of X_H(M) over the complex   *)
(* numbers.                                                                   *)

let XH_HECKE_COMPOSITUM_DEGREE_MUL_C =
  (* local copy of RING_CHAR_LAURENT_FIELD, FLT/modcurve_tateorigin.ml *)
  let RING_CHAR_LAURENT_FIELD =
  prove
   (`!k:A ring. field k ==> ring_char(laurent_field k) = ring_char k`,
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `laurent_const (k:A ring)` THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN
    ASM_MESON_TAC[LAURENT_FIELD; field; TRIVIAL_RING_10]) in
  prove
 (`!M (H:int->bool) m m'.
     ~(M = 0) /\ ~(m = 0) /\ ~(m' = 0) /\ coprime(m,m') /\
     zmod_unit_subgroup M {n | &n IN H}
     ==> extension_degree
          (subfield_generated (laurent_field complex_ring)
            (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
             UNION IMAGE (laurent_qexpand complex_ring m)
              (ring_carrier(qexp_function_field_c complex_ring (gammaH M {n |
                  &n IN H})))),
           subfield_generated (laurent_field complex_ring)
            (ring_carrier(qexp_function_field_c complex_ring
                           (gammaH M {n | &n IN H} INTER
                            congruence_subgroup_0 (M * m))) UNION
             ring_carrier(subfield_generated (laurent_field complex_ring)
              (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
               UNION IMAGE (laurent_qexpand complex_ring m)
                (ring_carrier(qexp_function_field_c complex_ring
                               (gammaH M {n | &n IN H} INTER
                                congruence_subgroup_0 (M *
                                   m')))))))) I =
         extension_degree
          (qexp_function_field_c complex_ring (gammaH M {n | &n IN H}),
           qexp_function_field_c complex_ring
            (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m'))) I *
         extension_degree
          (subfield_generated (laurent_field complex_ring)
            (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
             UNION IMAGE (laurent_qexpand complex_ring m)
              (ring_carrier(qexp_function_field_c complex_ring (gammaH M {n |
                  &n IN H})))),
           qexp_function_field_c complex_ring
            (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m))) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)} /\ (&1:int) IN H`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[zmod_unit_subgroup]; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N j. (ring_mat2 (&1) j (&0) (&1):mat2) IN
      gammaH N {n | &n IN (H:int->bool)}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
        int_form_ratios_c complex_ring G SUBSET
        ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT;
             FIELD_COMPLEX_RING] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `M:num`; `m:num`; `m':num`]
    QEXPAND_MODULAR_JQ_IN_QEXPAND_ADJOIN_INTER) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  MP_TAC(ISPECL [`complex_ring`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * m)`;
                     `m:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; GAMMAH_SUBSET_SL2Z] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `gammaH M {n | &n IN
         (H:int->bool)}` THEN
      REWRITE_TAC[INTER_SUBSET; GAMMAH_SUBSET_SL2Z];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMAH_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `m':num`]
    QEXP_FUNCTION_FIELD_C_GAMMAH_DEGREE_LE_INDEX) THEN
  MP_TAC(SPECL [`M:num`; `{n | &n IN (H:int->bool)}`; `m:num`; `m':num`]
    GAMMAH_INTER_GAMMA0_INDEX_LE_COPRIME) THEN
  MP_TAC(ISPECL [`complex_ring`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * m)`]
    QEXP_FUNCTION_FIELD_C_MONO) THEN
  MP_TAC(ISPECL [`complex_ring`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * m')`]
    QEXP_FUNCTION_FIELD_C_MONO) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED_UNION] THEN
  MAP_EVERY ABBREV_TAC
   [`s1 = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          int_form_ratios_c complex_ring (gammaH M {n | &n IN (H:int->bool)})`;
    `sA = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          int_form_ratios_c complex_ring (gammaH M {n | &n IN (H:int->bool)}
              INTER congruence_subgroup_0 (M * m))`;
    `sB = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          int_form_ratios_c complex_ring (gammaH M {n | &n IN (H:int->bool)}
              INTER congruence_subgroup_0 (M * m'))`;
    `gq = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          IMAGE (laurent_qexpand complex_ring m)
           (ring_carrier(subfield_generated (laurent_field complex_ring) s1))`;
    `gb = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          IMAGE (laurent_qexpand complex_ring m)
           (ring_carrier(subfield_generated (laurent_field complex_ring) sB))`;
    `th = laurent_qexpand complex_ring (m * (M * m'))
           (modular_jq complex_ring)`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `s1 SUBSET ring_carrier(laurent_field complex_ring) /\
    sA SUBSET ring_carrier(laurent_field complex_ring) /\
    sB SUBSET ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "sA"; "sB"] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gq SUBSET ring_carrier(laurent_field complex_ring) /\
    gb SUBSET ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gq"; "gb"] THEN REWRITE_TAC[UNION_SUBSET] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_COMPLEX_RING] THEN
    MP_TAC(ISPECL [`complex_ring`; `m:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field complex_ring) gq) SUBSET
    ring_carrier(subfield_generated (laurent_field complex_ring) sA)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    EXPAND_TAC "gq" THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
        `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
    CONJ_TAC THENL [EXPAND_TAC "sA" THEN SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`;
        `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field complex_ring) gq) SUBSET
    ring_carrier(subfield_generated (laurent_field complex_ring) gb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MAP_EVERY EXPAND_TAC ["gq"; "gb"] THEN
    MATCH_MP_TAC(SET_RULE
     `(b:(((1->num)->complex)#((1->num)->complex)->bool)->bool) SUBSET c ==> a
         UNION b SUBSET a UNION c`) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `m:num`;
      `s1:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `sB:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
    QEXPAND_ADJOIN_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [EXPAND_TAC "s1" THEN SET_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated (laurent_field complex_ring) gq,
                     subfield_generated (laurent_field complex_ring) gb) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`;
      `subfield_generated (laurent_field complex_ring) gq`;
      `subfield_generated (laurent_field complex_ring) gb`]
      EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`;
      `subfield_generated (laurent_field complex_ring) s1`;
      `subfield_generated (laurent_field complex_ring) sB`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`;
      `gq:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
                 `gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
                     COMPOSITUM_EXTENSION_DEGREE_LE_CHAR0) THEN
  ASM_SIMP_TAC[RING_CHAR_LAURENT_FIELD; FIELD_COMPLEX_RING;
               RING_CHAR_COMPLEX_RING] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
         [`gammaH M {n | &n IN (H:int->bool)} INTER
          congruence_subgroup_0 (M * m)`;
      `(m:num) * (M * m')`;
    `sA UNION gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`
    ]
    REL_INDEX_GAMMA0_LE_EXTENSION_DEGREE_C) THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_SIMP_TAC[SUBGROUP_OF_INTER; GAMMAH_SUBGROUP;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
      NO_TAC;
      ASM_REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
      NO_TAC;
      ASM_REWRITE_TAC[MULT_EQ_0; UNION_SUBSET] THEN NO_TAC;
      MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
      MP_TAC(ISPECL [`laurent_field complex_ring`;
          `gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `sA UNION gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`
    ] SUBFIELD_GENERATED_MONO) THEN
      ASM SET_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`;
      `gq:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `sA UNION gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`
    ] EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `extension_degree(subfield_generated (laurent_field complex_ring) sA,
      subfield_generated (laurent_field complex_ring) (sA UNION gb)) I =
    extension_degree(subfield_generated (laurent_field complex_ring) s1,
      subfield_generated (laurent_field complex_ring) sB) I`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);;

(* The three extension degrees of the Hecke fields of X_H(M) are stable under *)
(* base change.                                                               *)

let LAURENT_BASE_CHANGE_XH_HECKE_DEGREES = prove
 (`!(l:B ring) (h:real->B) M (H:int->bool) m m'.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
     zmod_unit_subgroup M {n | &n IN H}
     ==> extension_degree(subfield_generated (laurent_field l) (IMAGE
         (laurent_const l) (ring_carrier l) UNION IMAGE (laurent_qexpand l m)
         (ring_carrier(laurent_base_change (rational_field,l) h
         (qexp_function_field_c rational_field (gammaH M {n | &n IN
             H}))))),subfield_generated (laurent_field l)
         (ring_carrier(laurent_base_change (rational_field,l) h
         (qexp_function_field_c rational_field (gammaH M {n | &n IN H} INTER
             congruence_subgroup_0 (M *
         m)))) UNION ring_carrier(subfield_generated (laurent_field l) (IMAGE
         (laurent_const l) (ring_carrier l) UNION IMAGE (laurent_qexpand l m)
         (ring_carrier(laurent_base_change (rational_field,l) h
         (qexp_function_field_c rational_field (gammaH M {n | &n IN H} INTER
             congruence_subgroup_0 (M *
         m'))))))))) I = extension_degree(subfield_generated (laurent_field
         rational_field) (IMAGE (laurent_const rational_field) (ring_carrier
         rational_field) UNION IMAGE (laurent_qexpand rational_field m)
         (ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n
             IN H})))),subfield_generated (laurent_field rational_field)
         (ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n
             IN H} INTER
         congruence_subgroup_0 (M * m))) UNION
             ring_carrier(subfield_generated (laurent_field
         rational_field) (IMAGE (laurent_const rational_field) (ring_carrier
         rational_field) UNION IMAGE (laurent_qexpand rational_field m)
         (ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n
             IN H} INTER
         congruence_subgroup_0 (M * m')))))))) I /\
         extension_degree(laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field (gammaH M {n | &n IN
                 H})),laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field (gammaH M {n | &n IN H}
                 INTER congruence_subgroup_0 (M *
             m')))) I = extension_degree(qexp_function_field_c rational_field
             (gammaH M {n | &n IN H}),qexp_function_field_c rational_field
                 (gammaH M {n | &n IN H} INTER
             congruence_subgroup_0 (M * m'))) I /\
         extension_degree(subfield_generated (laurent_field l) (IMAGE
             (laurent_const l) (ring_carrier l) UNION IMAGE (laurent_qexpand l
             m) (ring_carrier(laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field (gammaH M {n | &n IN
                 H}))))),laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field (gammaH M {n | &n IN H}
                 INTER congruence_subgroup_0 (M *
             m)))) I = extension_degree(subfield_generated (laurent_field
             rational_field) (IMAGE (laurent_const rational_field)
             (ring_carrier rational_field) UNION IMAGE (laurent_qexpand
             rational_field m) (ring_carrier(qexp_function_field_c
             rational_field (gammaH M {n | &n IN H})))),qexp_function_field_c
                 rational_field
             (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m))) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)} /\ (&1:int) IN H`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[zmod_unit_subgroup]; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N j. (ring_mat2 (&1) j (&0) (&1):mat2) IN
      gammaH N {n | &n IN (H:int->bool)}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. ring_carrier(qexp_function_field_c rational_field G) SUBSET
        ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. IMAGE (laurent_const rational_field) (ring_carrier rational_field)
       UNION int_form_ratios_c rational_field (G) SUBSET
       ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT;
             FIELD_RATIONAL_FIELD] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
       IMAGE (laurent_qexpand rational_field m)
       (ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
           (H:int->bool)}))) SUBSET
       ring_carrier(laurent_field rational_field) /\
    IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
        IMAGE (laurent_qexpand rational_field m)
        (ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n
            IN (H:int->bool)} INTER
        congruence_subgroup_0 (M * m')))) SUBSET
            ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_RATIONAL_FIELD] THEN
    MP_TAC(ISPECL [`rational_field`; `m:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `m:num`;
                 `qexp_function_field_c rational_field (gammaH M {n | &n IN
                     (H:int->bool)} INTER congruence_subgroup_0
                     (M * m'))`] LAURENT_BASE_CHANGE_QEXPAND_ADJOIN) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `m:num`;
                 `qexp_function_field_c rational_field (gammaH M {n | &n IN
                     (H:int->bool)})`]
                     LAURENT_BASE_CHANGE_QEXPAND_ADJOIN) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`;
                 `IMAGE (laurent_const rational_field) (ring_carrier
                     rational_field) UNION int_form_ratios_c rational_field
                     (gammaH M {n | &n IN (H:int->bool)} INTER
                      congruence_subgroup_0 (M *
                         m))`; `IMAGE (laurent_const
                     rational_field) (ring_carrier rational_field) UNION IMAGE
                     (laurent_qexpand rational_field m)
                     (ring_carrier(qexp_function_field_c rational_field
                     (gammaH M {n | &n IN (H:int->bool)} INTER
                      congruence_subgroup_0 (M *
                         m'))))`]
                     LAURENT_BASE_CHANGE_SUP) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * m)`;
                     `m:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_RATIONAL_FIELD; GAMMAH_SUBSET_SL2Z] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `gammaH M {n | &n IN
         (H:int->bool)}` THEN
      REWRITE_TAC[INTER_SUBSET; GAMMAH_SUBSET_SL2Z];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMAH_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (laurent_field rational_field)
      (IMAGE (laurent_const rational_field) (ring_carrier rational_field)
      UNION IMAGE (laurent_qexpand rational_field m)
      (ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
          (H:int->bool)}))))) SUBSET
      ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
          (H:int->bool)} INTER congruence_subgroup_0
      (M * m)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET] THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; IN_UNION] THEN
      DISJ1_TAC THEN ASM SET_TAC[];
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field (gammaH M {n
      | &n IN (H:int->bool)}
      INTER congruence_subgroup_0 (M * m))) SUBSET
          ring_carrier(subfield_generated
      (laurent_field rational_field) (ring_carrier(qexp_function_field_c
      rational_field
          (gammaH M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 (M *
          m))) UNION
      ring_carrier(subfield_generated (laurent_field rational_field) (IMAGE
      (laurent_const rational_field) (ring_carrier rational_field) UNION IMAGE
      (laurent_qexpand rational_field m) (ring_carrier(qexp_function_field_c
      rational_field
          (gammaH M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 (M *
          m'))))))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`;
      `ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
          (H:int->bool)} INTER
          congruence_subgroup_0 (M * m))) UNION ring_carrier(subfield_generated
          (laurent_field rational_field) (IMAGE (laurent_const rational_field)
          (ring_carrier rational_field) UNION IMAGE (laurent_qexpand
          rational_field m) (ring_carrier(qexp_function_field_c rational_field
          (gammaH M {n | &n IN (H:int->bool)} INTER
           congruence_subgroup_0 (M * m'))))))`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    MP_TAC(SPEC `gammaH M {n | &n IN (H:int->bool)} INTER
           congruence_subgroup_0 (M * m)`
        (ASSUME `!G.
        ring_carrier(qexp_function_field_c rational_field G) SUBSET
        ring_carrier(laurent_field rational_field)`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * m')`]
    QEXP_FUNCTION_FIELD_C_MONO) THEN
  REWRITE_TAC[INTER_SUBSET] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_EXTENSION_DEGREE THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  ASM_REWRITE_TAC[UNION_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  ASM_SMT_TAC[SUBSET_TRANS]);;

(* With extension_degree, A SUBSET B in all three uses, as for the X_1       *)
(* theorem in FLT/jonehecke_comm.ml.                                         *)

let RELFINRANK_XH_HECKE_COMPOSITUM_EQ_MUL =
  let CXHOM = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_IMAGE; IN_UNIV; CX_ADD;
                CX_MUL; CX_NEG] THEN
    REWRITE_TAC[]) in
  prove
 (`!(l:B ring) (h:real->B) M (H:int->bool) m m'.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ~(M = 0) /\ ~(m = 0) /\ ~(m' = 0) /\ coprime(m,m') /\
     zmod_unit_subgroup M {n | &n IN H}
     ==> extension_degree
          (subfield_generated (laurent_field l)
            (IMAGE (laurent_const l) (ring_carrier l) UNION
             IMAGE (laurent_qexpand l m)
              (ring_carrier(laurent_base_change (rational_field,l) h
                             (xh_function_field M H)))),
           subfield_generated (laurent_field l)
            (ring_carrier(laurent_base_change (rational_field,l) h
               (xh_top_function_field_c rational_field M H (M * m))) UNION
             ring_carrier(subfield_generated (laurent_field l)
              (IMAGE (laurent_const l) (ring_carrier l) UNION
               IMAGE (laurent_qexpand l m)
                (ring_carrier(laurent_base_change (rational_field,l) h
                  (xh_top_function_field_c rational_field M H (M * m'))))))))
                      I =
         extension_degree
          (laurent_base_change (rational_field,l) h (xh_function_field M H),
           laurent_base_change (rational_field,l) h
            (xh_top_function_field_c rational_field M H (M * m'))) I *
         extension_degree
          (subfield_generated (laurent_field l)
            (IMAGE (laurent_const l) (ring_carrier l) UNION
             IMAGE (laurent_qexpand l m)
              (ring_carrier(laurent_base_change (rational_field,l) h
                             (xh_function_field M H)))),
           laurent_base_change (rational_field,l) h
            (xh_top_function_field_c rational_field M H (M * m))) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c; xh_top_function_field_c]
      THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `m:num`;
                 `m':num`]
    LAURENT_BASE_CHANGE_XH_HECKE_DEGREES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `H:int->bool`; `m:num`;
                 `m':num`]
    LAURENT_BASE_CHANGE_XH_HECKE_DEGREES) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; CXHOM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
  SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C; FIELD_COMPLEX_RING;
           CXHOM] THEN
  MATCH_MP_TAC XH_HECKE_COMPOSITUM_DEGREE_MUL_C THEN ASM_REWRITE_TAC[]);;

(* The Hecke map on degree-zero divisor classes of X_H(M) is a homomorphism.  *)

let HECKE_PIC0_H_BAR_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     hecke_inputs_h_along k h M H l
     ==> group_homomorphism(curve_pic0 (k,laurent_base_change
         (rational_field,k) h (xh_function_field M H)) (laurent_const
         k),curve_pic0 (k,laurent_base_change (rational_field,k) h
         (xh_function_field M H)) (laurent_const k)) (hecke_pic0_h_bar k h M H
         l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_h_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[hecke_pic0_h_bar; hecke_div_h_bar] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`;
    `laurent_base_change (rational_field,k) (h:real->B) (xh_function_field M
        H)`;
    `laurent_base_change (rational_field,k) (h:real->B)
       (xh_top_function_field_c rational_field M H (M * l))`;
    `laurent_const (k:B ring)`; `hecke_beta_h_bar (k:B ring) M H l`;
    `hecke_alpha_h_bar (k:B ring) M H l`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar; hecke_beta_h_bar_of;
                hecke_beta_h_bar_ring_hom_of] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* Hecke operators on J_H(M) commute once the divisor-level maps commute.     *)

let HECKE_OPERATOR_H_ALONG_COMM_OF_DIV_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l l'.
     (l = l' \/ coprime(l,l')) /\
     (coprime(l,l') /\ hecke_inputs_h_along k h M H l /\
      hecke_inputs_h_along k h M H l'
      ==> !d. d IN group_carrier(free_abelian_group
                {v | curve_place (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
                                 (laurent_const k) v})
              ==> hecke_div_h_bar k h M H l (hecke_div_h_bar k h M H l' d) =
                  hecke_div_h_bar k h M H l' (hecke_div_h_bar k h M H l d))
     ==> !x. x IN group_carrier(curve_pic0 (k,laurent_base_change
         (rational_field,k) h (xh_function_field M H)) (laurent_const k))
             ==> hecke_operator_h_along k h M H l
                   (hecke_operator_h_along k h M H l' x) =
                 hecke_operator_h_along k h M H l'
                   (hecke_operator_h_along k h M H l x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[hecke_operator_h_along] THEN
  SUBGOAL_THEN
   `!n. hecke_inputs_h_along (k:B ring) h M H n
        ==> hecke_pic0_h_bar k h M H n (group_id(curve_pic0
            (k,laurent_base_change (rational_field,k) h (xh_function_field M
            H)) (laurent_const k))) =
            group_id(curve_pic0 (k,laurent_base_change (rational_field,k) h
                (xh_function_field M H)) (laurent_const k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HECKE_PIC0_H_BAR_HOMOMORPHISM) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  ASM_CASES_TAC `hecke_inputs_h_along (k:B ring) h M H l` THEN
  ASM_CASES_TAC `hecke_inputs_h_along (k:B ring) h M H l'` THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_H_ALONG_EQ; HECKE_OPERATOR_H_ALONG_OF_NOT] THEN
  MAP_EVERY (MP_TAC o REWRITE_RULE[hecke_inputs_h_along] o ASSUME)
   [`hecke_inputs_h_along (k:B ring) h M H l`;
    `hecke_inputs_h_along (k:B ring) h M H l'`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `x IN group_carrier(curve_pic0 ((k:B ring),laurent_base_change
      (rational_field,(k:B ring)) h (xh_function_field M H)) (laurent_const
      (k:B ring)))` THEN
  REWRITE_TAC[hecke_pic0_h_bar] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_div_h_bar]) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`;
    `laurent_base_change (rational_field,k) (h:real->B) (xh_function_field M
        H)`;
    `laurent_base_change (rational_field,k) (h:real->B)
       (xh_top_function_field_c rational_field M H (M * l))`;
    `laurent_base_change (rational_field,k) (h:real->B)
       (xh_top_function_field_c rational_field M H (M * l'))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_h_bar (k:B ring) M H l`; `hecke_alpha_h_bar (k:B ring) M H l`;
    `hecke_beta_h_bar (k:B ring) M H l'`; `hecke_alpha_h_bar (k:B ring) M H l'`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
    CURVE_PIC0_CORRESPONDENCE_COMM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar; hecke_beta_h_bar_of;
                hecke_beta_h_bar_ring_hom_of] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    REWRITE_TAC[hecke_div_h_bar]]);;

(* The divisor-level Hecke maps on X_H(M) along coprime l and l' commute.     *)

let HECKE_DIV_H_BAR_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l l'.
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ coprime(l,l') /\
     hecke_inputs_h_along k h M H l /\ hecke_inputs_h_along k h M H l'
     ==> !d. d IN group_carrier(free_abelian_group
                {v | curve_place (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
                                 (laurent_const k) v})
             ==> hecke_div_h_bar k h M H l (hecke_div_h_bar k h M H l' d) =
                 hecke_div_h_bar k h M H l' (hecke_div_h_bar k h M H l d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)} /\ (&1:int) IN H`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[zmod_unit_subgroup]; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N j. (ring_mat2 (&1) j (&0) (&1):mat2) IN
      gammaH N {n | &n IN (H:int->bool)}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH]; ALL_TAC] THEN
  SUBGOAL_THEN `gammaH M {n | &n IN (H:int->bool)} subgroup_of modular_group`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `principal_congruence_subgroup M SUBSET
      gammaH M {n | &n IN (H:int->bool)} /\
                !t. principal_congruence_subgroup (M * t) SUBSET
                    gammaH M {n | &n IN (H:int->bool)}
                    INTER congruence_subgroup_0 (M * t)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
      GAMMA1_SUBSET_GAMMAH) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `M:num` GAMMAN_SUBSET_GAMMA1) THEN
    MP_TAC(SPEC `M:num` GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_beta_h_defined M H l /\ hecke_beta_h_defined M H l' /\
    field_extension (k,laurent_base_change (rational_field,k) h
        (xh_function_field M H)) (laurent_const k) /\
    ring_homomorphism(rational_field,k) (h:real->B) /\ ~(l = 0) /\ ~(l' = 0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (MP_TAC o REWRITE_RULE[hecke_inputs_h_along] o ASSUME)
     [`hecke_inputs_h_along (k:B ring) h M H l`;
      `hecke_inputs_h_along (k:B ring) h M H l'`] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. laurent_base_change (rational_field,k) h
          (qexp_function_field_c rational_field G) =
        qexp_function_field_c (k:B ring) G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]; ALL_TAC] THEN
  REWRITE_TAC[hecke_div_h_bar] THEN
  SUBGOAL_THEN `!m. hecke_alpha_h_bar (k:B ring) M H m = I`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_h_bar; I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. hecke_beta_h_defined M H m
        ==> hecke_beta_h_bar (k:B ring) M H m = laurent_qexpand k m`
   (fun th -> ASM_SIMP_TAC[th]) THENL
   [SIMP_TAC[FUN_EQ_THM; hecke_beta_h_bar; hecke_beta_h_bar_of;
             hecke_beta_h_bar_ring_hom_of];
    ALL_TAC] THEN
  UNDISCH_TAC
   `field_extension (k,laurent_base_change (rational_field,k) h
       (xh_function_field M H)) (laurent_const (k:B ring))` THEN
  ASM_REWRITE_TAC[xh_function_field;
                  xh_function_field_c; xh_top_function_field_c] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:B ring`; `laurent_field (k:B ring)`; `laurent_const (k:B ring)`;
    `laurent_qexpand (k:B ring) l`; `laurent_qexpand (k:B ring) l'`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)})`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}
        INTER congruence_subgroup_0 (M * l))`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}
        INTER congruence_subgroup_0 (M * l'))`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}
        INTER congruence_subgroup_0 (M * l * l'))`;
    `subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
          (H:int->bool)} INTER congruence_subgroup_0 (M * l))) UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l)
          (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
              (H:int->bool)} INTER congruence_subgroup_0 (M * l')))))))`;
    `subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
          (H:int->bool)} INTER congruence_subgroup_0 (M * l'))) UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l')
          (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
              (H:int->bool)} INTER congruence_subgroup_0 (M * l)))))))`;
    `subfield_generated (laurent_field (k:B ring))
      (ring_carrier(subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
          (H:int->bool)} INTER congruence_subgroup_0 (M * l))) UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l)
          (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
              (H:int->bool)} INTER congruence_subgroup_0 (M * l')))))))) UNION
       ring_carrier(subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
          (H:int->bool)} INTER congruence_subgroup_0 (M * l'))) UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l')
          (ring_carrier(qexp_function_field_c k (gammaH M {n | &n IN
              (H:int->bool)} INTER congruence_subgroup_0 (M * l)))))))))`]
   CURVE_CORRESPONDENCE_COMM_OF_COMMUTING_ENDOMORPHISMS) THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
    REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    MATCH_MP_TAC(SET_RULE `(t:mat2->bool) SUBSET u ==> (s:mat2->bool) INTER t
        SUBSET s INTER u`) THEN
    MATCH_MP_TAC GAMMA0_MONO THEN
    SIMP_TAC[MULT_ASSOC; DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    MATCH_MP_TAC(SET_RULE `(t:mat2->bool) SUBSET u ==> (s:mat2->bool) INTER t
        SUBSET s INTER u`) THEN
    MATCH_MP_TAC GAMMA0_MONO THEN
    ONCE_REWRITE_TAC[ARITH_RULE `(M:num) * l * l' = (M * l') * l`] THEN
    SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `gammaH M {n | &n IN
        (H:int->bool)}` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMAH_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMAH_INTER_GAMMA0_STRETCH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `gammaH M {n | &n IN
        (H:int->bool)}` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMAH_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMAH_INTER_GAMMA0_STRETCH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `gammaH M {n | &n IN
        (H:int->bool)}` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMAH_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMAH_INTER_GAMMA0_STRETCH_INTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `gammaH M {n | &n IN
        (H:int->bool)}` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMAH_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMAH_INTER_GAMMA0_STRETCH_INTER THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(M:num) * (l':num) * (l:num) = M * l * l'` SUBST1_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`] THEN
    ASM_REWRITE_TAC[GSYM MAT2_TPOW_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `(M:num) * (l:num) * (l':num)`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 MULT_EQ_0; IN_INTER;
                 GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_0_TRANSLATION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                    `l:num`; `l':num`]
      RELFINRANK_XH_HECKE_COMPOSITUM_EQ_MUL) THEN
    ASM_REWRITE_TAC[xh_function_field; xh_function_field_c;
                    xh_top_function_field_c] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                 `l':num`; `l:num`]
    RELFINRANK_XH_HECKE_COMPOSITUM_EQ_MUL) THEN
  ASM_REWRITE_TAC[xh_function_field; xh_function_field_c;
                  xh_top_function_field_c] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; DISCH_THEN ACCEPT_TAC]);;

(* The Hecke operators of X_H(M) at two primes commute (over any field k     *)
(* with a map h from Q).                                                     *)

let HECKE_OPERATOR_H_ALONG_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l l'.
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime l /\ prime l'
     ==> !x. x IN group_carrier(curve_pic0 (k,laurent_base_change
         (rational_field,k) h (xh_function_field M H)) (laurent_const k))
             ==> hecke_operator_h_along k h M H l
                   (hecke_operator_h_along k h M H l' x) =
                 hecke_operator_h_along k h M H l'
                   (hecke_operator_h_along k h M H l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_OPERATOR_H_ALONG_COMM_OF_DIV_COMM THEN
  CONJ_TAC THENL [ASM_MESON_TAC[COPRIME_PRIME_PRIME]; ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC HECKE_DIV_H_BAR_COMM THEN
  ASM_REWRITE_TAC[]);;

the_interface := xhhecke_saved_interface;;
