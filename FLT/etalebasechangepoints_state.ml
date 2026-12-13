(* ========================================================================= *)
(* The load lines and the parser settings of                                 *)
(* FLT/etalebasechangepoints.ml (numeral priorities, the flag for            *)
(* invented type variables, interface lines) without its definitions and     *)
(* theorems. Files that were written to be read after                        *)
(* etalebasechangepoints.ml and use none of its theorems load this file in   *)
(* its place and are read in the same parser state.                          *)
(* ========================================================================= *)

let etalebasechangepoints_state_saved_interface = !the_interface;;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/integral.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/flatness.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ideal_euler.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/dvr.ml";;
needs "ANT/decomposition.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
prioritize_num();;
needs "FLT/tensorreduced.ml";;
needs "FLT/fibreproducts.ml";;
needs "Multivariate/metric_lemmas.ml";;
needs "Library/ringtheory_lemmas.ml";;
needs "FLT/curvefundid.ml";;
needs "FLT/localrings.ml";;
needs "FLT/dvrpoints.ml";;
needs "FLT/commringfacts.ml";;
needs "FLT/exterior.ml";;
needs "FLT/smoothcurves.ml";;
needs "FLT/localfield.ml";;
prioritize_real();;
needs "FLT/adicresidue.ml";;
prioritize_real();;
prioritize_real();;
the_interface := etalebasechangepoints_state_saved_interface;;
