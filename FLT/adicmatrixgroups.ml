(* ========================================================================= *)
(* The adic topology on the general linear group of a complete ring, for     *)
(* continuous representations into GL_n of complete local rings.             *)
(* For a ring a with an ideal j, general_linear_adic_topology a j is the     *)
(* topology on GL_N(a) = general_linear_group a whose basic open sets are    *)
(* the congruence classes {y | y = x mod j^n}                                *)
(* (OPEN_IN_GENERAL_LINEAR_ADIC_TOPOLOGY). Reduction mod j^n,                *)
(* ring_matrix_map (ring_coset a (ideal_pow a j n)), is a continuous         *)
(* homomorphism to the discrete GL_N(a/j^n), compatible with the transition  *)
(* maps (GENERAL_LINEAR_ADIC_REDUCTION,                                      *)
(* CONTINUOUS_MAP_GENERAL_LINEAR_ADIC_REDUCTION), and a map into GL_N(a) is  *)
(* continuous iff all its reductions are                                     *)
(* (CONTINUOUS_MAP_INTO_GENERAL_LINEAR_ADIC). If a is j-adically complete,   *)
(* the reductions make GL_N(a) isomorphic and homeomorphic to the inverse    *)
(* limit of the GL_N(a/j^n) with the subspace topology of their product      *)
(* (GENERAL_LINEAR_ADIC_INVERSE_LIMIT); if moreover a is Noetherian and a/j  *)
(* finite, the GL_N(a/j^n) are finite and GL_N(a) is profinite               *)
(* (PROFINITE_GROUP_GENERAL_LINEAR_ADIC), for example for a complete         *)
(* Noetherian local ring with finite residue field and j its maximal ideal.  *)
(* A compatible system of continuous homomorphisms rho_n from a topological  *)
(* group to the GL_N(a/j^n) comes from a unique continuous homomorphism to   *)
(* GL_N(a) (GENERAL_LINEAR_ADIC_COMPATIBLE_SYSTEM), so a Galois              *)
(* representation rho: G -> GL_n(A) as usually stated is such a system.      *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 14 theorems of this file are kept.   *)

needs "ANT/ideal_norm.ml";;
needs "Library/matrix_groups.ml";;
needs "Algebra/completion.ml";;
needs "FLT/profinite.ml";;

(* ------------------------------------------------------------------------- *)
(* Reduction mod j^n and the adic topology. Two matrices over a have the     *)
(* same reduction mod j iff their entries are congruent mod j                *)
(* (RING_MATRIX_MAP_RING_COSET_EQ), so congruence mod j implies congruence   *)
(* mod any larger ideal (RING_MATRIX_MAP_RING_COSET_MONO). The congruence    *)
(* classes mod the j^n form a base (ISTOPOLOGY_BASE_EQ), the meet of two     *)
(* classes being a union of classes for the larger exponent; this is         *)
(* general_linear_adic_topology a j, with topspace GL_N(a)                   *)
(* (OPEN_IN_GENERAL_LINEAR_ADIC_TOPOLOGY). The reduction maps are            *)
(* homomorphisms, as are the transition maps from GL_N(a/j^n) to GL_N(a/j^m) *)
(* for m <= n induced by ring_quotient_lift, and the reductions commute with *)
(* them (GENERAL_LINEAR_ADIC_REDUCTION). The preimage of a point under       *)
(* reduction mod j^n is a union of basic open sets, so the reductions are    *)
(* continuous into the discrete topologies                                   *)
(* (CONTINUOUS_MAP_GENERAL_LINEAR_ADIC_REDUCTION), and a map f into GL_N(a)  *)
(* is continuous iff each reduction of f is                                  *)
(* (CONTINUOUS_MAP_INTO_GENERAL_LINEAR_ADIC): a basic neighbourhood of f x   *)
(* pulls back to the preimage of a point.                                    *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_RING_COSET_EQ = prove
 (`!(a:A ring) j (x:A^N^M) y.
        ring_ideal a j /\ ring_matrix a x /\ ring_matrix a y
        ==> (ring_matrix_map (ring_coset a j) x =
             ring_matrix_map (ring_coset a j) y <=>
             !i k. 1 <= i /\ i <= dimindex(:M) /\ 1 <= k /\ k <= dimindex(:N)
                   ==> ring_sub a (x$i$k) (y$i$k) IN j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  ASM_SMT_TAC[RING_COSET_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The inverse limit. The transition maps are the ring homomorphisms a/j^n   *)
(* -> a/j^m sending cosets to cosets (RING_QUOTIENT_LIFT_IDEAL_POW), and the *)
(* reductions together give a homomorphism from GL_N(a) to                   *)
(* inverse_limit_group (:num) (<=) of the GL_N(a/j^n)                        *)
(* (GENERAL_LINEAR_ADIC_INVERSE_LIMIT_HOMOMORPHISM). It is injective when    *)
(* the j^n meet in 0 (GENERAL_LINEAR_ADIC_INVERSE_LIMIT_INJECTIVE). For a    *)
(* j-adically complete, a compatible system of matrices has compatible       *)
(* systems of entries, which have limits (ADICALLY_COMPLETE), and if units   *)
(* lift mod j the limit matrix is invertible, its determinant being a unit   *)
(* mod j (GENERAL_LINEAR_ADIC_INVERSE_LIMIT_SURJECTIVE). A bijective         *)
(* homomorphism of this kind is a homeomorphism onto the inverse limit with  *)
(* the subspace topology of the product of the discrete GL_N(a/j^n):         *)
(* continuous componentwise, and open since a basic open set maps onto the   *)
(* trace of a cylinder (GENERAL_LINEAR_ADIC_INVERSE_LIMIT_HOMEOMORPHIC).     *)
(* Completeness gives separation and puts j in the Jacobson radical          *)
(* (ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL), hence                        *)
(* GENERAL_LINEAR_ADIC_INVERSE_LIMIT.                                        *)
(* ------------------------------------------------------------------------- *)

let RING_QUOTIENT_LIFT_IDEAL_POW = prove
 (`!(a:A ring) j m n.
        ring_ideal a j /\ m <= n
        ==> ring_homomorphism
             (quotient_ring a (ideal_pow a j n),
              quotient_ring a (ideal_pow a j m))
             (ring_quotient_lift a (ideal_pow a j n)
               (ring_coset a (ideal_pow a j m))) /\
            !x. x IN ring_carrier a
                ==> ring_quotient_lift a (ideal_pow a j n)
                      (ring_coset a (ideal_pow a j m))
                      (ring_coset a (ideal_pow a j n) x) =
                    ring_coset a (ideal_pow a j m) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RING_QUOTIENT_LIFT THEN
  SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW;
           QUOTIENT_RING_0] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ideal_pow a j m /\ x IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ideal_pow a j n SUBSET ideal_pow a j m /\
      ideal_pow a j n SUBSET ring_carrier (a:A ring)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
        SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]];
      UNDISCH_TAC `(x:A) IN ideal_pow a j n` THEN SET_TAC[]];
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW]]);;
