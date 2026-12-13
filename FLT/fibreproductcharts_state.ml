(* ========================================================================= *)
(* The load lines and the parser settings of FLT/fibreproductcharts.ml       *)
(* (numeral priorities, the flag for invented type variables, interface      *)
(* lines) without its definitions and theorems. Files that were written to   *)
(* be read after fibreproductcharts.ml and use none of its theorems load     *)
(* this file in its place and are read in the same parser state.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/products.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Library/binomial.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/algebras.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "FLT/fibreproducts.ml";;
needs "Multivariate/metric_lemmas.ml";;
needs "FLT/exterior.ml";;
needs "FLT/tensorreduced.ml";;
type_invention_error := true;;
