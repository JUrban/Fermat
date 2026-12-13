(* ========================================================================= *)
(* The tame local bounds at a place of Q-bar, without the hypothesis         *)
(* tame_local_structure (with tame_local_structure_qbar.ml). For w of        *)
(* characteristic 0, Galois over its prime subfield (Q-bar), a valuation     *)
(* subring v with maximal ideal m over the prime p, and a Frobenius lift f   *)
(* in the decomposition group D_V of Q_V = m INTER O_w                       *)
(* (QBAR_FROBENIUS_LIFT), QBAR_TAME_LOCAL_STRUCTURE proves the two           *)
(* hypotheses of tamecohomology.ml's tame bounds that concern the group:     *)
(* D_V is profinite in the subspace topology of the Krull topology, and      *)
(* tame_local_structure holds for D_V with Iq the inertia group I_V, frob =  *)
(* f and q = p. So TAME_H1_BOUND and TAME_H1_BOUND_TRACE_ZERO_2 hold for     *)
(* the actual D_V and I_V with no tame_local_structure hypothesis            *)
(* (TAME_H1_BOUND_QBAR, TAME_H1_BOUND_TRACE_ZERO_2_QBAR).                    *)
(*                                                                           *)
(* The local groups enter the Taylor-Wiles count through homomorphisms iv v  *)
(* into G_{Q,S} = Gal(K_S/Q), K_S the maximal extension unramified outside   *)
(* S. For D_V this is the restriction g |-> g on K_S, a continuous           *)
(* homomorphism from Gal(Q-bar/Q) (galrep.ml's                               *)
(* GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS), restricted to    *)
(* the subgroup D_V and its subspace topology                                *)
(* (QBAR_DECOMPOSITION_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE). With           *)
(* QBAR_TAME_LOCAL_STRUCTURE this gives all the local data at a Taylor-Wiles *)
(* prime that the count asks of (Gv q, topv q, iv q): D_V profinite, iv q a  *)
(* continuous homomorphism, and the tame structure                           *)
(* (QBAR_DECOMPOSITION_LOCAL_DATA).                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "FLT/tame_local_structure_qbar.ml";;
needs "FLT/galrep.ml";;

(* ------------------------------------------------------------------------- *)
(* The restriction from the decomposition group D_V to G_{Q,S}, and the      *)
(* local data at a Taylor-Wiles prime.                                       *)
(* ------------------------------------------------------------------------- *)

let QBAR_DECOMPOSITION_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE = prove
 (`!(w:A ring) S P.
        ring_char w = 0 /\
        galois_extension(subfield_generated w {},w) I
        ==> group_homomorphism
             (decomposition_group(subfield_generated w {},w) I P,
              galois_group(subfield_generated w {},
                           subfield_generated w
                            (maximal_unramified_outside
                              (subfield_generated w {},w) I S)) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated w {},w) I S
                    then f x else x) /\
            continuous_map
             (subtopology (krull_topology(subfield_generated w {},w) I)
                (group_carrier
                  (decomposition_group(subfield_generated w {},w) I P)),
              krull_topology(subfield_generated w {},
                             subfield_generated w
                              (maximal_unramified_outside
                                (subfield_generated w {},w) I S)) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated w {},w) I S
                    then f x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:A ring`; `{}:A->bool`; `S:(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET;
                  RING_0] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[]]);;

let QBAR_DECOMPOSITION_LOCAL_DATA = prove
 (`!(w:A ring) S p v m f.
        ring_char w = 0 /\
        galois_extension(subfield_generated w {},w) I /\
        prime p /\
        valuation_subring w v /\ maximal_ideal (subring_generated w v) m /\
        (!n. ring_of_int w n IN m <=> &p divides n) /\
        f IN group_carrier
              (decomposition_group(subfield_generated w {},w) I
                 (m INTER ring_carrier(ring_of_integers w))) /\
        (!x. x IN ring_carrier(ring_of_integers w)
             ==> ring_sub w (f x) (ring_pow w x p) IN m)
        ==> profinite_group
             (decomposition_group(subfield_generated w {},w) I
               (m INTER ring_carrier(ring_of_integers w)))
             (subtopology
               (krull_topology(subfield_generated w {},w) I)
               (group_carrier
                 (decomposition_group(subfield_generated w {},w) I
                   (m INTER ring_carrier(ring_of_integers w))))) /\
            group_homomorphism
             (decomposition_group(subfield_generated w {},w) I
                (m INTER ring_carrier(ring_of_integers w)),
              galois_group(subfield_generated w {},
                           subfield_generated w
                            (maximal_unramified_outside
                              (subfield_generated w {},w) I S)) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated w {},w) I S
                    then f x else x) /\
            continuous_map
             (subtopology
               (krull_topology(subfield_generated w {},w) I)
               (group_carrier
                 (decomposition_group(subfield_generated w {},w) I
                   (m INTER ring_carrier(ring_of_integers w)))),
              krull_topology(subfield_generated w {},
                             subfield_generated w
                              (maximal_unramified_outside
                                (subfield_generated w {},w) I S)) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated w {},w) I S
                    then f x else x) /\
            tame_local_structure
             (decomposition_group(subfield_generated w {},w) I
                (m INTER ring_carrier(ring_of_integers w)),
              subtopology
               (krull_topology(subfield_generated w {},w) I)
               (group_carrier
                 (decomposition_group(subfield_generated w {},w) I
                   (m INTER ring_carrier(ring_of_integers w)))))
             (group_carrier
               (inertia_group(subfield_generated w {},w) I
                 (ring_of_integers w)
                 (m INTER ring_carrier(ring_of_integers w))))
             f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_TAME_LOCAL_STRUCTURE) THEN
  MP_TAC(ISPECL [`w:A ring`; `S:(A->bool)->bool`;
                 `m INTER ring_carrier(ring_of_integers(w:A ring))`]
    QBAR_DECOMPOSITION_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[]);;
