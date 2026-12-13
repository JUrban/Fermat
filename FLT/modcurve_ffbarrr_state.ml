(* ========================================================================= *)
(* The load lines and the parser settings of FLT/modcurve_ffbarrr.ml         *)
(* (numeral priorities, the flag for invented type variables, interface      *)
(* lines) without its definitions and theorems. Files that were written to   *)
(* be read after modcurve_ffbarrr.ml and use none of its theorems load this  *)
(* file in its place and are read in the same parser state.                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
needs "100/perfect.ml";;
needs "FLT/curvepic0finite.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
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
needs "FLT/curvedivisor.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curvelspace.ml";;
needs "FLT/curvegenus.ml";;
needs "FLT/curvelinsys.ml";;
needs "FLT/curvekahler.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/curveweil.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/modcurve_jzerotate.ml";;
type_invention_error := true;;
