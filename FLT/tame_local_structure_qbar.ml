(* ========================================================================= *)
(* The hypotheses of TAME_H1_BOUND for the decomposition groups of           *)
(* FLT/qbar.ml. In the setting (k of characteristic 0, Galois over its       *)
(* prime subfield k0, a valuation subring v with maximal ideal m over the    *)
(* prime p), D_V and I_V are the decomposition and inertia groups of Q_V = m *)
(* INTER O_k, and f in D_V is a Frobenius lift, f(x) == x^p (mod m) on O_k   *)
(* (QBAR_FROBENIUS_LIFT). Then D_V is profinite in the subspace topology of  *)
(* the Krull topology, and tame_local_structure of FLT/tamecohomology.ml     *)
(* holds for Gq = D_V with that topology, Iq = I_V, frob = f and q = p       *)
(* (QBAR_TAME_LOCAL_STRUCTURE). These are the hypotheses profinite_group Gq  *)
(* topq and tame_local_structure of TAME_H1_BOUND, whose local prime q is p  *)
(* here. The proofs are in FLT/localfield_tame.ml; this file only assembles  *)
(* them, so that localfield_tame.ml does not need the deformation chain of   *)
(* tamecohomology.ml.                                                        *)
(* ========================================================================= *)

needs "FLT/localfield_tame.ml";;
needs "FLT/tamecohomology.ml";;

let QBAR_TAME_LOCAL_STRUCTURE = prove
 (`!(k:A ring) p v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        f IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x p) IN m)
        ==> profinite_group
             (decomposition_group(subfield_generated k {},k) I
               (m INTER ring_carrier(ring_of_integers k)))
             (subtopology
               (krull_topology(subfield_generated k {},k) I)
               (group_carrier
                 (decomposition_group(subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k))))) /\
            tame_local_structure
             (decomposition_group(subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k)),
              subtopology
               (krull_topology(subfield_generated k {},k) I)
               (group_carrier
                 (decomposition_group(subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k)))))
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))))
             f p`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A->bool`]
      QBAR_DECOMPOSITION_GROUP_PROFINITE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tame_local_structure] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    MATCH_MP_TAC INERTIA_GROUP_SUBGROUP_OF_DECOMPOSITION_GROUP THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `U:(A->A)->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC QBAR_FROBENIUS_POW_INERTIA_LEVEL THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`] THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP];
    MATCH_MP_TAC QBAR_TAME_GENERATOR_LEVEL THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]]);;
