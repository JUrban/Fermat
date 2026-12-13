(* ========================================================================= *)
(* cbd_bad_defs.ml -- definitions for the matching functions at the          *)
(* non-split bad places of GL2 (Langlands-Tunnell). Definitions only;        *)
(* nothing is proved here. The theorems are in twelve files:                 *)
(*  cbd_bad_localpair.ml: the pair of local fields, its topology, the        *)
(*    instance at a prime of a number field with one prime above it;         *)
(*  cbd_bad_root.ml: the n-th power map near 1 on GL2, n = 2 or 3;           *)
(*  cbd_bad_normclass.ml, cbd_bad_quat.ml: twisted norms and                 *)
(*    sigma-conjugacy classes; the quaternion algebra of a non-norm;         *)
(*  cbd_bad_descent.ml, cbd_bad_orbcalc.ml: test functions, the              *)
(*    descent, the calculus of orbital integrals, matching on                *)
(*    representatives;                                                       *)
(*  cbd_bad_eulerpoincare.ml: the function 1_K - ((q+1)/2) 1_I and its       *)
(*    orbital integrals;                                                     *)
(*  cbd_bad_slice.ml: slices of the twisted conjugation;                     *)
(*  cbd_bad_matchreg.ml, cbd_bad_matchcentral.ml,                            *)
(*    cbd_bad_matchquat.ml: matching functions near a point with             *)
(*    regular norm, on the tube of a norm, on the tube of a non-norm         *)
(*    (degree 2);                                                            *)
(*  cbd_bad_matchnonsplit.ml: MATCH_LOCAL_CYCLIC_PAIR (every test            *)
(*    function has a matching test function) and its instance                *)
(*    ARE_MATCHING_LOCAL_EXISTS_NONSPLIT at a place of a number field.       *)
(*                                                                           *)
(* The setting is abstract: a cyclic extension of prime degree of local      *)
(* fields in the sense of the library (ANT/local_fields.ml), each with an    *)
(* absolute value that defines its topology.                                 *)
(*                                                                           *)
(*   local_field_absolute_value k f                                          *)
(*       k is a local field (a field with a valuation subring that is a      *)
(*       complete discrete valuation ring with finite residue field), f is   *)
(*       a nonarchimedean absolute value of k, and the unit ball of f is     *)
(*       local_integers k. Only the values of f on ring_carrier k matter.    *)
(*       Then 0 < f t < 1 for a uniformizer t, f x = f t zpow                *)
(*       (local_valuation k x) for x <> 0, and local_maximal_ideal k is the  *)
(*       open unit ball (LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER); the metric *)
(*       absolute_value_metric k f is complete with compact unit ball, and   *)
(*       its topology makes k a locally compact, second countable Hausdorff  *)
(*       topological ring (LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) and GL2(k) a *)
(*       topological group of the same kind in which GL2(local_integers k)   *)
(*       is compact and open (LOCAL_FIELD_GL2_TOPOLOGY). These theorems are  *)
(*       in FLT/cbd_bad_localpair.ml.                                        *)
(*   local_cyclic_pair (rk,fk) (rl,fl) j s n                                 *)
(*       rk and rl are local fields with absolute values fk and fl, rk has   *)
(*       characteristic 0, j : rk -> rl makes rl a finite Galois extension   *)
(*       of prime degree n of rk, and s is an element of its Galois group    *)
(*       other than the identity (so s generates it, and s is the identity   *)
(*       off ring_carrier rl, as every element of a Galois group is). The    *)
(*       names of the arguments are those of are_matching_on                 *)
(*       (FLT/archadelic.ml). Consequences: LOCAL_CYCLIC_PAIR_FIELDS,        *)
(*       LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES, LOCAL_CYCLIC_PAIR_GL2; the       *)
(*       instance at a prime of a number field with one prime above it,      *)
(*       ramified or not: LOCAL_CYCLIC_PAIR_COMPLETION_FIBRE (all in         *)
(*       FLT/cbd_bad_localpair.ml).                                          *)
(*   is_test_fn_on top f                                                     *)
(*       f : A -> complex is locally constant on the space of top and        *)
(*       vanishes off a compact set: the body of is_local_test_fn            *)
(*       (FLT/unitfactor.ml) and of is_semilocal_test_fn                     *)
(*       (FLT/semilocalcomp.ml) for a general topology.                      *)
(*   twisted_centralizer G s d                                               *)
(*       {t | t d s(t)^-1 = d} in a group G with a map s: the set that       *)
(*       are_matching_on calls tc d, in the same form.                       *)
(*   gl2_unipotent_tube (r,f) e                                              *)
(*       the g in GL2(r) with f(trace g - 2) <= e and f(1 - trace g + det    *)
(*       g) <= e^2, i.e. the characteristic polynomial of g - 1 is within e  *)
(*       of that of 0; invariant under conjugation and under ring            *)
(*       automorphisms that preserve f.                                      *)
(*   twisted_norm_tube (r,f) s n c e                                         *)
(*       the d in GL2(r) with c^-1 N(d) in gl2_unipotent_tube (r,f) e, N(d)  *)
(*       = d s(d) .. s^(n-1)(d) the twisted norm sigma_norm_pow of           *)
(*       FLT/lattice_twisted_count.ml.                                       *)
(*   gl2_iwahori_subgroup k, gl2_euler_poincare_fn k                         *)
(*       for a local field k: the elements of GL2(local_integers k) whose    *)
(*       lower left entry lies in the maximal ideal, and the function        *)
(*       1_K - ((q+1)/2) 1_I with K = GL2(local_integers k), I the Iwahori   *)
(*       subgroup and q the cardinality of the residue field.                *)
(* ========================================================================= *)

let cbd_bad_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/archadelic.ml";;
type_invention_error := false;;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "ANT/local_fields.ml";;
type_invention_error := cbd_bad_defs_saved_tie;;

let cbd_bad_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Local fields with an absolute value; cyclic pairs.                        *)
(* ------------------------------------------------------------------------- *)

let local_field_absolute_value = new_definition
 `local_field_absolute_value (k:A ring) (f:A->real) <=>
    local_field k /\ nonarchimedean_absolute_value k f /\
    ring_carrier(local_integers k) =
    {x | x IN ring_carrier k /\ f x <= &1}`;;

let local_cyclic_pair = new_definition
 `local_cyclic_pair (rk:A ring,fk:A->real) (rl:B ring,fl:B->real)
     (j:A->B) (s:B->B) (n:num) <=>
    local_field_absolute_value rk fk /\
    local_field_absolute_value rl fl /\
    ring_char rk = 0 /\
    finite_extension (rk,rl) j /\ galois_extension (rk,rl) j /\
    extension_degree (rk,rl) j = n /\ prime n /\
    s IN group_carrier(galois_group (rk,rl) j) /\
    ~(s = group_id(galois_group (rk,rl) j))`;;

(* ------------------------------------------------------------------------- *)
(* Test functions on a topological space.                                    *)
(* ------------------------------------------------------------------------- *)

let is_test_fn_on = new_definition
 `is_test_fn_on (top:A topology) (f:A->complex) <=>
    (!g. g IN topspace top
         ==> ?v. open_in top v /\ g IN v /\ !g'. g' IN v ==> f g' = f g) /\
    (?c. compact_in top c /\
         !g. g IN topspace top /\ ~(g IN c) ==> f g = Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* Twisted centralizers; the invariant neighbourhoods.                       *)
(* ------------------------------------------------------------------------- *)

let twisted_centralizer = new_definition
 `twisted_centralizer (G:A group) (s:A->A) (d:A) =
    {t | t IN group_carrier G /\
         group_mul G (group_mul G t d) (group_inv G (s t)) = d}`;;

let gl2_unipotent_tube = new_definition
 `gl2_unipotent_tube (r:A ring,f:A->real) (e:real) =
    {g:A^2^2 | g IN group_carrier(general_linear_group r) /\
               f(ring_sub r (ring_matrix_trace r g) (ring_of_num r 2)) <= e /\
               f(ring_add r (ring_sub r (ring_1 r) (ring_matrix_trace r g))
                            (ring_matrix_det r g)) <= e pow 2}`;;

let twisted_norm_tube = new_definition
 `twisted_norm_tube (r:A ring,f:A->real) (s:A->A) (n:num) (c:A) (e:real) =
    {d:A^2^2 | d IN group_carrier(general_linear_group r) /\
               ring_matrix_mul r (ring_matrix_scalar r (ring_inv r c))
                 (sigma_norm_pow (general_linear_group r)
                    (ring_matrix_map s) n d)
               IN gl2_unipotent_tube (r,f) e}`;;

(* ------------------------------------------------------------------------- *)
(* The Iwahori subgroup and the Euler-Poincare function of GL2 of a local    *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let gl2_iwahori_subgroup = new_definition
 `gl2_iwahori_subgroup (k:A ring) =
    {g:A^2^2 | g IN group_carrier(general_linear_group(local_integers k)) /\
               g$2$1 IN local_maximal_ideal k}`;;

let gl2_euler_poincare_fn = new_definition
 `gl2_euler_poincare_fn (k:A ring) =
    \g:A^2^2.
       if g IN group_carrier(general_linear_group(local_integers k))
       then if g IN gl2_iwahori_subgroup k
            then Cx(&1 - (&(CARD(ring_carrier(local_residue_field k))) + &1)
                         / &2)
            else Cx(&1)
       else Cx(&0)`;;

the_interface := cbd_bad_defs_saved_interface;;
