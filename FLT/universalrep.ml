(* ========================================================================= *)
(* Towards the universal representation over the universal deformation ring. *)
(* The pro-couple gives deformations xi q over the Artinian rings R_q =      *)
(* l[[x]]/J q for a decreasing chain of ideals J q; the universal ring is    *)
(* their inverse limit. For a ring r and ideals J n with J(SUC n) SUBSET J   *)
(* n, filtered_completion_ring r J is the ring of compatible cosets (x n in  *)
(* r/J n, x(SUC n) SUBSET x n), as adic_completion_ring is for the powers of *)
(* one ideal (FILTERED_COMPLETION_RING); its projections to the r/J n are    *)
(* ring homomorphisms (RING_HOMOMORPHISM_FILTERED_COMPLETION_PROJECTION),    *)
(* compatible with the transition maps                                       *)
(* (FILTERED_COMPLETION_RING_TRANSITION), and an element is a unit iff all   *)
(* its components are (RING_UNIT_FILTERED_COMPLETION). So a matrix over it   *)
(* is invertible iff all its projections are                                 *)
(* (GENERAL_LINEAR_GROUP_FILTERED_COMPLETION), compatible matrices over the  *)
(* r/J n glue to one over the completion (FILTERED_COMPLETION_GLUE_MATRIX),  *)
(* and a compatible system of homomorphisms from a group to the GL_N(r/J n)  *)
(* glues to a homomorphism to GL_N of the completion with these projections  *)
(* (FILTERED_COMPLETION_COMPATIBLE_HOMOMORPHISMS). Finally a matrix          *)
(* congruent to 1 over r/j lifts to one congruent to 1 over r/j' for j'      *)
(* SUBSET j when r/j' has a residue map (GENERAL_LINEAR_LIFT_CONGRUENT_ONE); *)
(* with STRICTLY_EQUIVALENT_LIFTS_MATRIX_ACTION (matrixdeformations.ml) it   *)
(* lets compatible matrix representatives of the xi q be chosen: every class *)
(* in the deformations is the class of a matrix lift                         *)
(* (DEFORMATIONS_MATRIX_REPRESENTATIVE), and for a pro-couple of classes     *)
(* compatible under deformations_map there are homomorphisms rho q to the    *)
(* GL_N(R_q) with these classes, compatible under the transitions            *)
(* (PROCOUPLE_COMPATIBLE_MATRIX_REPRESENTATIVES). Glued, they give the       *)
(* universal representation rho^univ from G to GL_N of the completion of r   *)
(* for the J q, with the xi q as its reductions                              *)
(* (PROCOUPLE_UNIVERSAL_REPRESENTATION).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 28 theorems of this file is kept.    *)

needs "FLT/matrixdeformations.ml";;
needs "FLT/schlessinger.ml";;

(* ------------------------------------------------------------------------- *)
(* The completion for a decreasing chain of ideals. filtered_completion_ring *)
(* r J is the subring of product_ring (:num) (\n. quotient_ring r (J n)) of  *)
(* the sequences of cosets with x(SUC n) SUBSET x n, with the operations of  *)
(* the quotients (FILTERED_COMPLETION_RING, the argument of completion.ml's  *)
(* ADIC_COMPLETION_RING); the projections x |-> x n are ring homomorphisms   *)
(* (RING_HOMOMORPHISM_FILTERED_COMPLETION_PROJECTION). For j' SUBSET j the   *)
(* transition map ring_quotient_lift r j' (ring_coset r j) from r/j' to r/j  *)
(* sends cosets to cosets (RING_QUOTIENT_LIFT_RING_COSET_SUBSET), and it     *)
(* sends y to z iff y SUBSET z (RING_QUOTIENT_LIFT_RING_COSET_EQ_SUBSET), so *)
(* the components of an element of the completion are compatible under the   *)
(* transition maps (FILTERED_COMPLETION_RING_TRANSITION), and the level-0    *)
(* component is the transition of the level-m component                      *)
(* (FILTERED_COMPLETION_RING_TRANSITION_0). An element is a unit iff every   *)
(* component is: the componentwise inverses are compatible, transition maps  *)
(* being ring homomorphisms (RING_UNIT_FILTERED_COMPLETION). The canonical   *)
(* map filtered_completion_ring_map r J sends a to its cosets a + J n. It is *)
(* a ring homomorphism whose kernel is the intersection of the J n           *)
(* (RING_HOMOMORPHISM_FILTERED_COMPLETION_RING_MAP,                          *)
(* RING_KERNEL_FILTERED_COMPLETION_RING_MAP), composed with the n-th         *)
(* projection it is the quotient map                                         *)
(* (FILTERED_COMPLETION_RING_MAP_PROJECTION), and for the powers of one      *)
(* ideal the completion and the map are completion.ml's adic_completion_ring *)
(* and adic_completion_ring_map (ADIC_COMPLETION_RING_FILTERED,              *)
(* ADIC_COMPLETION_RING_MAP_FILTERED).                                       *)
(* ------------------------------------------------------------------------- *)

let filtered_completion_ring = new_definition
 `filtered_completion_ring r (J:num->A->bool) =
        subring_generated
         (product_ring (:num) (\n. quotient_ring r (J n)))
         {x | !n. x n IN ring_carrier(quotient_ring r (J n)) /\
                  x (SUC n) SUBSET x n}`;;

let filtered_completion_ring_map = new_definition
 `filtered_completion_ring_map r (J:num->A->bool) a =
        \n. ring_coset r (J n) a`;;

(* ------------------------------------------------------------------------- *)
(* Compatible representatives over a pro-couple. Group homomorphisms         *)
(* preserve conjugation (GROUP_HOMOMORPHISM_PRESERVES_CONJUGATION), the      *)
(* conjugate of x by c times c is c times x (GROUP_CONJUGATION_MUL_RIGHT),   *)
(* and c x = y c gives c x c^-1 = y (GROUP_CONJUGATION_INTERTWINE). For a    *)
(* residue map p of r (RESIDUE_MAP_IMP_RING_HOMOMORPHISM) and ideals j'      *)
(* SUBSET j in its kernel, the quotient residue maps are compatible with the *)
(* transition (RING_QUOTIENT_LIFT_RING_COSET_KERNEL). For two pro-couples    *)
(* over the same (l,pl), the existence for the other's level classes gives   *)
(* level maps, and uniqueness makes them compatible (PROCOUPLE_LEVEL_MAPS).  *)
(* Given a representative m over r/j of a class xi and a class xi' over r/j' *)
(* mapping to xi, a representative r' of xi' maps to a representative of xi, *)
(* conjugate to m by some c congruent to 1 (DEFORMATIONS_MAP_MATRIX_ACTION,  *)
(* DEFORMATION_CLASS_MATRIX_ACTION_EQ); lifting c to c' congruent to 1       *)
(* (GENERAL_LINEAR_LIFT_CONGRUENT_ONE) and conjugating r' by c' gives a      *)
(* representative of xi' reducing to m                                       *)
(* (PROCOUPLE_MATRIX_REPRESENTATIVE_STEP). By recursion on a Skolem function *)
(* of this step, a decreasing chain J q in the kernel of p and classes xi q  *)
(* compatible under deformations_map, as in deformation_procouple, have      *)
(* representatives rho q compatible under the transitions                    *)
(* (PROCOUPLE_COMPATIBLE_MATRIX_REPRESENTATIVES).                            *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_MAP_IMP_RING_HOMOMORPHISM = prove
 (`!r k (p:A->K). residue_map (r,k) p ==> ring_homomorphism (r,k) p`,
  SIMP_TAC[residue_map; ring_epimorphism]);;

(* ------------------------------------------------------------------------- *)
(* The universal representation. The compatible representatives glue         *)
(* (FILTERED_COMPLETION_COMPATIBLE_HOMOMORPHISMS) to a homomorphism rho^univ *)
(* from G to GL_N of filtered_completion_ring r J whose projection to each   *)
(* GL_N(r/J q) has class xi q and reduces to rbar                            *)
(* (PROCOUPLE_UNIVERSAL_REPRESENTATION). For the pro-couple r is powser_ring *)
(* l {i | i < d} and p is powser_residue pl.                                 *)
(* ------------------------------------------------------------------------- *)

needs "FLT/contmazur.ml";;
