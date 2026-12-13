(* ========================================================================= *)
(* cbd_inert_defs.ml -- vocabulary of the proof of the fundamental lemma for *)
(* the spherical Hecke algebra of GL2 at an inert unramified place           *)
(* (Langlands-Tunnell). Three definitions, no theorems. The theorems are in  *)
(* six files:                                                                *)
(*  cbd_inert_place.ml: the place as an instance of the setting (IN);        *)
(*  cbd_inert_orbits.ml: GL2(K)/U and the tree, orbital integrals of         *)
(*    spherical functions as sums over orbits and over vertices;             *)
(*  cbd_inert_hecke.ml: constant terms, the fixed point formula, the         *)
(*    base change homomorphism of the spherical Hecke algebras;              *)
(*  cbd_inert_elliptic.ml: elliptic elements (fixed vertices or an           *)
(*    inverted edge, the twisted count of fixed vertices);                   *)
(*  cbd_inert_hyperbolic.ml: hyperbolic elements (orbital integrals          *)
(*    as constant terms);                                                    *)
(*  cbd_inert_matching.ml: INERT_HECKE_BASE_CHANGE_MATCHING (the map         *)
(*    b of the Hecke functions with f and b f matching for every f) and      *)
(*    INERT_UNIT_MATCHING.                                                   *)
(*                                                                           *)
(* The three settings:                                                       *)
(*  (PL) a plain datum (R,K,h,p): a discrete valuation ring R with field of  *)
(*       fractions K through h, an irreducible element p and a finite        *)
(*       residue field. It is written out in the statements, as in the tree: *)
(*         DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\    *)
(*         FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))     *)
(*  (TW) a twisted datum: (PL) and an integral automorphism that fixes p:    *)
(*         lattice_integral_aut ((R,K),h) (f,g) /\ g p = p                   *)
(*       The plain case is (f,g) = (I,I).                                    *)
(*  (IN) unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j')       *)
(*       (s,s') p n: two plain data (R,K,h,p) and (R',K',h',j' p) with an    *)
(*       integral homomorphism (j,j') between them, j' p still irreducible   *)
(*       (unramified), residue cardinalities q and q^n, both rings           *)
(*       adically complete, and an integral automorphism (s,s') of the       *)
(*       upper datum that fixes R, has n-th iterate the identity and fixed   *)
(*       ring R. These are the hypotheses of                                 *)
(*       TWISTED_UNIT_ORBITAL_COUNT_ANISOTROPIC (lattice_twisted_count.ml)   *)
(*       on the two rings, in its order, with the two completeness clauses   *)
(*       added (the lower one for the normal form of elliptic elements, the  *)
(*       upper one for the surjectivity of the norm on units).               *)
(*                                                                           *)
(* gl2_hecke_constant_term K U x r0 f (m,n): the constant term of a function *)
(*   f on GL2(K) along the upper triangular unipotent group: the sum of f    *)
(*   over the left cosets [[1,z],[0,1]] diag(x^m,x^n) U, z in K. For U the   *)
(*   image of GL2(R) and x = h p this is the map S of                        *)
(*   GL2_EXISTS_HECKE_SATAKE_ALGHOM (localgl2.ml), word for word.            *)
(* gl2_fixed_point_sum r0 k N P: for a finitely supported P on pairs of      *)
(*   integers, [k even] N P(k/2,k/2) + 2 (sum of P(a,b) over a < b with      *)
(*   a + b = k): the value of the sum over the vertices of the tree in the   *)
(*   fixed point formula (N the number of fixed vertices, k the valuation    *)
(*   of the determinant, P a constant term).                                 *)
(* ========================================================================= *)

let cbd_inert_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "FLT/lattice_orbital.ml";;
type_invention_error := true;;

let cbd_inert_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

(* The setting (IN): an unramified cyclic extension of complete discrete     *)
(* valuation rings with finite residue fields, with its automorphism.        *)
let unramified_cyclic_dvr_extension = new_definition
 `unramified_cyclic_dvr_extension
     ((R:B ring,K:A ring),(h:B->A)) ((R':D ring,K':C ring),(h':D->C))
     (j:A->C,j':B->D) (s:C->C,s':D->D) (p:B) (n:num) <=>
   DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
   FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
   adically_complete R (ideal_generated R {p}) /\
   DVR R' /\ field_of_fractions (R',K') h' /\
   lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
   ring_irreducible R' (j' p) /\
   FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) /\
   CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
   CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n /\
   adically_complete R' (ideal_generated R' {j' p}) /\
   lattice_integral_aut ((R',K'),h') (s,s') /\
   (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
   (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
   (!x. x IN ring_carrier R' /\ s' x = x ==> x IN IMAGE j' (ring_carrier R))`;;

(* The constant term of a function on GL2(K) along the unipotent radical of  *)
(* the upper triangular group.                                               *)
let gl2_hecke_constant_term = new_definition
 `gl2_hecke_constant_term (K:A ring) (U:A^2^2->bool) (x:A) (r0:X ring)
     (f:A^2^2->X) (mn:int#int) =
   ring_sum r0
    {left_coset (general_linear_group K)
       (group_mul (general_linear_group K)
         (ring_mat2 (ring_1 K) z (ring_0 K) (ring_1 K))
         (group_mul (general_linear_group K)
           (group_zpow (general_linear_group K)
             (ring_mat2 x (ring_0 K) (ring_0 K) (ring_1 K)) (FST mn))
           (group_zpow (general_linear_group K)
             (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) x) (SND mn))))
       U | z | z IN ring_carrier K}
    (\c. f(@y. y IN c))`;;

(* The right-hand side of the fixed point formula on the tree.               *)
let gl2_fixed_point_sum = new_definition
 `gl2_fixed_point_sum (r0:X ring) (k:int) (N:num) (P:int#int->X) =
   ring_add r0
    (if (&2:int) divides k
     then ring_mul r0 (ring_of_num r0 N) (P(k div &2,k div &2))
     else ring_0 r0)
    (ring_mul r0 (ring_of_num r0 2)
      (ring_sum r0 {ab | FST ab < SND ab /\ FST ab + SND ab = k} P))`;;

the_interface := cbd_inert_defs_saved_interface;;
type_invention_error := cbd_inert_defs_saved_tie;;
