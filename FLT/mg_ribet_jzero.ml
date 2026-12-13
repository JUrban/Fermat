(* ========================================================================= *)
(* Level lowering: the vocabulary of the statements on the Jacobians J_0(n)  *)
(* that the proofs of Mazur's principle at a prime q other than p and of the *)
(* step at p take from geometry. Definitions only.                           *)
(*                                                                           *)
(* Setting: k an algebraically closed field of characteristic 0 that is      *)
(* Galois over its prime field (qbar_setting k), h a ring homomorphism of    *)
(* the rational field into k. J_0(n) is the group jzero k h n of             *)
(* FLT/jzerohecke.ml (the classes of degree 0 of the function field of       *)
(* X_0(n) over k) with the action hecke_module_bar k h n of the polynomial   *)
(* ring hecke_alg on the variables hecke_gen l, l prime, and the action      *)
(* mg_jzero_act k of the automorphisms of k (through the coefficients).      *)
(*                                                                           *)
(* In the order of the file:                                                 *)
(*   mg_jzero_act k             the action of the automorphisms of k on the  *)
(*                              classes of J_0(n);                           *)
(*   mg_core_data                                                            *)
(*                              THE NERON DATA AT p of J_0(N p): toric and   *)
(*                              finite parts of the torsion at a place over  *)
(*                              p (see the section). The data at the level   *)
(*                              2 p are a theorem (MG_IP_CORE2,              *)
(*                              FLT/mg_ip_core2.ml).                         *)
(*                                                                           *)
(* The other statements on J_0(n) of level lowering: the inputs of the Hecke *)
(* correspondences (MG_HECKE_INPUTS, FLT/mg_ip_inputs.ml), the               *)
(* commutation of the Hecke operators with each other and with the           *)
(* automorphisms of k (MG_HECKE_COMM, MG_TOR_HECKE_GALOIS,                   *)
(* FLT/mg_g8_close.ml), the realization of the p-torsion of a curve in       *)
(* J_0(M) (MG_RB_REAL, FLT/mg_rb_real.ml), the two ways back                 *)
(* (MG_RB_BACK, FLT/mg_rb_back.ml; MG_RB_BACK_GOOD,                          *)
(* FLT/mg_rb_backgood.ml) and the toric part of J_0(N q) at q                *)
(* (MG_TORIC, FLT/mg_g8_close.ml).                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end. The needs lines,    *)
(* with a name that needs each:                                              *)
(*   FLT/jzerohecke.ml      jzero, hecke_module_bar,                         *)
(*                               hecke_inputs_along,                         *)
(*                               hecke_operators_commute_bar                 *)
(*   FLT/toricdichotomy.ml  has_lower_level_torsion (read through this       *)
(*                               file by FLT/mg_rb_backgood.ml)              *)
(*   FLT/finflat.ml         flat_galois_module                               *)
(*   FLT/qbar.ml            rat_localized_at                                 *)
(*   FLT/qbarclosure.ml     qbar_setting (read through this file by          *)
(*                               FLT/mg_ip_inputs.ml and by                  *)
(*                               FLT/mg_ribet_lib.ml)                        *)
(* Before every needs line but the first the numeral priorities are set so   *)
(* that each file is read as in a fresh load of the cited line that brings   *)
(* it; six lines stand for the order only (curvepic0.ml, curvegluedpic0.ml,  *)
(* ribbon.ml, ecnotions.ml, mfnotions.ml, mg_ribet_defs.ml).                 *)
(* ========================================================================= *)

let mg_ribet_jzero_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
(* for the order: read under the priorities of a fresh load of the next *)
(* cited line                                                           *)
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepic0.ml";;
(* for the order: read under the priorities of a fresh load of the next *)
(* cited line                                                           *)
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvegluedpic0.ml";;
(* for the order: read under the priorities of a fresh load of the next *)
(* cited line                                                           *)
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/ribbon.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
(* for the order: read under the priorities of a fresh load of the next *)
(* cited line                                                           *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecnotions.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/finflat.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/qbar.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
type_invention_error := mg_ribet_jzero_saved_tie;;

let mg_ribet_jzero_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The action of an automorphism sg of k on the classes of J_0(n): the image *)
(* of a class of divisors under the map of the coefficients (the action of   *)
(* JZERO_GALOIS_ACTION, FLT/jzeromtorsionlevel.ml, and of                    *)
(* SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR,                     *)
(* FLT/jzerohecke.ml). mg_jzero_class abbreviates the type of the            *)
(* classes of J_0(n) over a field on the type A.                             *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("mg_jzero_class",
 `:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`);;

let mg_jzero_act = new_definition
 `mg_jzero_act (k:A ring) (sg:A->A) =
    IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`;;

(* ------------------------------------------------------------------------- *)
(* THE NERON DATA AT p of J_0(N p), p prime not dividing N, at a place       *)
(* (v,mm) of k over p:                                                       *)
(* families toric n, fin n, finpart n of subsets of J_0(N p), in words the   *)
(* points of the n-torsion that extend to the toric part and to the          *)
(* connected component of the special fibre of the Neron model, and the      *)
(* points that extend at all.                                                *)
(* mg_core_data holds what the step at p uses of them, as statements on      *)
(* these sets alone:                                                         *)
(*   - fin n is a subgroup, stable under the Hecke action; toric n is in     *)
(*     fin n and fin n in finpart n;                                         *)
(*   - an inertia element at (v,mm) that raises the n-th roots of unity to   *)
(*     the power c raises the elements of toric n to the power c;            *)
(*   - T_l - (l + 1) maps finpart n into fin n for the primes l outside      *)
(*     N p (the quotient is Eisenstein), under the hypotheses on the         *)
(*     Hecke operators;                                                      *)
(*   - for p odd, a subgroup W of the p-torsion that is a flat Galois        *)
(*     module over Z_(p) (flat_galois_module, FLT/finflat.ml) lies in        *)
(*     finpart p (raynaud).                                                  *)
(* ------------------------------------------------------------------------- *)

let mg_core_data = new_definition
 `mg_core_data (k:A ring) (h:real->A) (N:num) (p:num) (v,mm)
               (toric,fin,finpart) <=>
    (!n:num. fin n subgroup_of jzero k h (N * p)) /\
    (!n:num. toric n SUBSET fin n /\ fin n SUBSET finpart n) /\
    (!(n:num) t x.
        t IN ring_carrier hecke_alg /\ x IN fin n
        ==> hecke_module_bar k h (N * p) t x IN fin n) /\
    (!(n:num) sg (c:num) x.
        sg IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) mm) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> sg z = ring_pow k z c) /\
        x IN toric n
        ==> mg_jzero_act k sg x = group_pow (jzero k h (N * p)) x c) /\
    ((!l. prime l ==> hecke_inputs_along k h (N * p) l) /\
     hecke_operators_commute_bar k h (N * p)
     ==> !(n:num) l x.
            prime l /\ ~(l divides N * p) /\ x IN finpart n
            ==> hecke_module_bar k h (N * p)
                 (ring_sub hecke_alg (hecke_gen l)
                   (poly_const integer_ring (&l + &1:int))) x IN fin n) /\
    (~(p = 2)
     ==> !W. W subgroup_of jzero k h (N * p) /\
             (!x. x IN W
                  ==> group_pow (jzero k h (N * p)) x p =
                      group_id (jzero k h (N * p))) /\
             flat_galois_module
              (subring_generated k (rat_localized_at k p),k) (\x. x)
              (subgroup_generated (jzero k h (N * p)) W) (mg_jzero_act k)
             ==> W SUBSET finpart p)`;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ribet_jzero_saved_interface;;
type_invention_error := mg_ribet_jzero_saved_tie;;
