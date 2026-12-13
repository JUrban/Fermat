(* ========================================================================= *)
(* Averages over compact groups on complete inner-product spaces of          *)
(* complex-valued functions (spectral core), over FLT/cfunspectral.ml,       *)
(* FLT/cfunspecop.ml and the Haar measures of FLT/haarmeasure.ml:            *)
(* projections onto closed subspaces, the Riesz representation and adjoints  *)
(* of bounded operators; the weak average of a bounded family against a      *)
(* continuous weight with its clauses; fixed vectors of the plain average of *)
(* a representation.                                                         *)
(*                                                                           *)
(* One new definition (ips_complete); no overloads, no infix or priority     *)
(* changes.                                                                  *)
(*                                                                           *)
(* Theorems:                                                                 *)
(* EXISTS_FORALL_APPLY_EQ_INTEGRAL_SMUL_APPLY_OF_FORALL_NORM_LE_OF_CONTINUOUS *)
(* COMP_EQ_OF_FORALL_APPLY_EQ_INTEGRAL_SMUL_APPLY_OF_CONVOLUTION             *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 7 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/haarmeasure.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/cfunspectral.ml";;
needs "FLT/cfunspecop.ml";;

(* ------------------------------------------------------------------------- *)
(* Completeness.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Completeness of an inner-product space of functions: every Cauchy         *)
(* sequence of s for ips_norm converges in s.                                *)
(* ------------------------------------------------------------------------- *)

let ips_complete = new_definition
 `ips_complete (s:(A->complex)->bool)
    (ip:(A->complex)->(A->complex)->complex) <=>
   !x:num->A->complex.
     (!n. x n IN s) /\
     (!e. &0 < e
          ==> ?N. !m n. N <= m /\ N <= n
                        ==> ips_norm ip (\a. x m a - x n a) < e)
     ==> ?l. l IN s /\
             !e. &0 < e
                 ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e`;;
