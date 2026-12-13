(* ========================================================================= *)
(* Definitions of the files on Hilbert spaces: semi-definite inner product   *)
(* spaces of complex functions, orthonormal sets and bases, closures, and    *)
(* integral operators on L2 of a measure space. Five definitions, no         *)
(* theorems. The theorems are in five files:                                 *)
(*  FLT/cbd_hs_inner.ml    the lemma layer, Cauchy-Schwarz, Bessel,          *)
(*    Parseval, Riesz-Fischer, orthonormal bases, the definite model         *)
(*    (IPS_BESSEL_INEQUALITY, IPS_PARSEVAL, IPS_ORTHONORMAL_BASIS_EXISTS,    *)
(*    IPS_SEMI_SPACE_DEFINITE_MODEL);                                        *)
(*  FLT/cbd_hs_compact.ml  compact operators (IPS_COMPACT_OP_LIMIT,          *)
(*    IPS_COMPACT_OP_HILBERT_SCHMIDT, IPS_TRACE_PRODUCT_HILBERT_SCHMIDT,     *)
(*    IPS_COMPACT_OP_EIGENSPACE_FINITE_DIMENSIONAL);                         *)
(*  FLT/cbd_hs_findim.ml   finite dimensional spaces: eigenbases of          *)
(*    commuting normal families and the algebraic trace                      *)
(*    (IPS_COMMUTING_NORMAL_EIGENBASIS, IPS_MODULE_TRACE_ORTHONORMAL);       *)
(*  FLT/cbd_hs_kernel.ml   L2 of a measure space as such a space, and        *)
(*    integral operators with kernels in L2 of a product measure             *)
(*    (MEASURE_LP_2_IPS_SEMI_SPACE, INTEGRAL_OPERATOR_LP_2,                  *)
(*    INTEGRAL_OPERATOR_ADJOINT);                                            *)
(*  FLT/cbd_hs_trace.ml    finite rank kernels are dense, the                *)
(*    operators are compact, the trace of a product                          *)
(*    (MEASURE_LP_2_PROD_FINITE_RANK_DENSE, INTEGRAL_OPERATOR_COMPACT,       *)
(*    INTEGRAL_OPERATOR_TRACE_PRODUCT).                                      *)
(*                                                                           *)
(* The vocabulary is that of FLT/cfunspectral.ml: a space is a set s of      *)
(* functions A->complex with the pointwise operations and a form ip on s     *)
(* that is linear in its SECOND argument; ips_norm ip x = sqrt(Re(ip x x)).  *)
(* All operator notions of that file (ips_linear, ips_symmetric,             *)
(* ips_compact_op, ips_orthogonal, ips_eigenspace, ips_span,                 *)
(* ips_finite_dimensional) and ips_complete of FLT/cfunhaarint.ml do         *)
(* not mention definiteness and are used here unchanged. New here:           *)
(*                                                                           *)
(*   ips_semi_space s ip      ips_space s ip without its last clause         *)
(*                            ("ip x x = Cx(&0) ==> x = (\a. Cx(&0))"): the  *)
(*                            form is positive SEMI-definite. This is the    *)
(*                            notion that L2 of a measure satisfies as a set *)
(*                            of functions (measure_lp m (&2) with the       *)
(*                            pairing \u v. measure_integral m (\x. cnj(u x) *)
(*                            * v x)), where the vectors of norm 0 are the   *)
(*                            functions that vanish almost everywhere.       *)
(*   ips_orthonormal ip b     the members of the set b are pairwise          *)
(*                            orthogonal and of norm 1. Families are indexed *)
(*                            by themselves (sets of functions), their sums  *)
(*                            are unordered sums (Multivariate/family_sums   *)
(*                            .ml), so no countability is built in.          *)
(*   ips_closure s ip v       the members of s that are limits in norm of    *)
(*                            members of v.                                  *)
(*   ips_orthonormal_basis s ip b   an orthonormal subset b of s whose       *)
(*                            finite combinations (ips_span b) are dense in  *)
(*                            s: a complete orthonormal family, or Hilbert   *)
(*                            basis. In a complete space this holds iff no   *)
(*                            vector of positive norm is orthogonal to b; in *)
(*                            general it is stronger, and it is the notion   *)
(*                            for which Parseval's identity holds.           *)
(*   integral_operator m k u  the function \x. measure_integral m (\y. k     *)
(*                            (x,y) * u y): the integral operator with       *)
(*                            kernel k:A#B->complex (a function of the pair, *)
(*                            as in the Fubini theorems of                   *)
(*                            FLT/measureproduct.ml) applied to              *)
(*                            u:B->complex, for a measure m on B. By the     *)
(*                            convention of measure_integral its value is 0  *)
(*                            at the points x where y |-> k(x,y) * u y is    *)
(*                            not integrable.                                *)
(*                                                                           *)
(* Explicit constants only: no overloads, no infix or priority changes. The  *)
(* file pins the numeral priorities after its needs lines and restores the   *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let cbd_hs_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/measurespace.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := true;;

let cbd_hs_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Semi-definite inner product spaces of functions.                          *)
(* ------------------------------------------------------------------------- *)

let ips_semi_space = new_definition
 `ips_semi_space (s:(A->complex)->bool)
     (ip:(A->complex)->(A->complex)->complex) <=>
    (\a. Cx(&0)) IN s /\
    (!x y. x IN s /\ y IN s ==> (\a. x a + y a) IN s) /\
    (!c x. x IN s ==> (\a. c * x a) IN s) /\
    (!x y. x IN s /\ y IN s ==> ip y x = cnj(ip x y)) /\
    (!x y z. x IN s /\ y IN s /\ z IN s
             ==> ip x (\a. y a + z a) = ip x y + ip x z) /\
    (!c x y. x IN s /\ y IN s ==> ip x (\a. c * y a) = c * ip x y) /\
    (!x. x IN s ==> real(ip x x) /\ &0 <= Re(ip x x))`;;

(* ------------------------------------------------------------------------- *)
(* Orthonormal sets, closures, orthonormal bases.                            *)
(* ------------------------------------------------------------------------- *)

let ips_orthonormal = new_definition
 `ips_orthonormal (ip:(A->complex)->(A->complex)->complex)
     (b:(A->complex)->bool) <=>
    !e e'. e IN b /\ e' IN b
           ==> ip e e' = if e = e' then Cx(&1) else Cx(&0)`;;

let ips_closure = new_definition
 `ips_closure (s:(A->complex)->bool)
     (ip:(A->complex)->(A->complex)->complex) (v:(A->complex)->bool) =
    {x | x IN s /\
         !e. &0 < e
             ==> ?y. y IN v /\ ips_norm ip (\a. x a - y a) < e}`;;

let ips_orthonormal_basis = new_definition
 `ips_orthonormal_basis (s:(A->complex)->bool)
     (ip:(A->complex)->(A->complex)->complex) (b:(A->complex)->bool) <=>
    b SUBSET s /\ ips_orthonormal ip b /\
    ips_closure s ip (ips_span b) = s`;;

(* ------------------------------------------------------------------------- *)
(* Integral operators.                                                       *)
(* ------------------------------------------------------------------------- *)

let integral_operator = new_definition
 `integral_operator (m:B measure_space) (k:A#B->complex) (u:B->complex) =
    \x. measure_integral m (\y. k(x,y) * u y)`;;

the_interface := cbd_hs_defs_saved_interface;;
type_invention_error := cbd_hs_defs_saved_tie;;
