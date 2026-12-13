(* ========================================================================= *)
(* The flat local deformation condition at p (with the flat Galois modules   *)
(* and the restriction maps). flatcond.ml defines flat_condition (r,w) u n:  *)
(* a lift rho over an Artinian local algebra (a,h,p) satisfies it when a^n,  *)
(* with the action rho of G = galois_group(r,w) u, is a flat Galois module   *)
(* over r (finflat.ml's flat_galois_module). For the condition at p, r is    *)
(* the DVR of a prime P of Q-bar in the decomposition field, w is Q-bar and  *)
(* G is the decomposition group D_P.                                         *)
(*                                                                           *)
(* As with ordinary.ml's strictly ordinary condition, the local condition    *)
(* that contlocal.ml and detlocal.ml consume is the conjunction with the     *)
(* open-kernel condition for the Krull topology, which makes the tangent     *)
(* cocycles continuous. FLAT_CONDITION_COCYCLES gives what                   *)
(* LOCAL_CONDITIONS_SELMER and LOCAL_CONDITIONS_SELMER_DET ask of a local    *)
(* condition: invariance under strict equivalence, and tangent cocycles      *)
(* forming a subgroup between the principal and the continuous crossed       *)
(* homomorphisms (contlocal.ml's CONDITION_COCYCLES_CONTINUOUS_SUBGROUP). It *)
(* uses FLAT_CONDITION_STRICT and FLAT_CONDITION_RESIDUE_FIELD, with rb      *)
(* flat. The joint and pushforward axioms are FLAT_CONDITION_JOINT and       *)
(* FLAT_CONDITION_PUSHFORWARD (from the closure of flat Galois modules under *)
(* finite products, Galois-stable subgroups and quotients), at the two       *)
(* coefficient types that the tangent space uses (k[eps] and the first-order *)
(* ring k[eps_i]). They need r a PID, w a field, u injective, k finite and   *)
(* Galois descent from w to the fraction field of r: every element of w      *)
(* fixed by galois_group(r,w) u is a fraction u p / u q. The descent clause  *)
(* is a hypothesis here, to be discharged at the actual places.              *)
(*                                                                           *)
(* FLAT_LOCAL_HYPOTHESES puts the condition in the global setting of         *)
(* galrep.ml. Let w have characteristic 0 and be Galois over its prime       *)
(* subfield (Q-bar), let u : r -> w be an injective ring homomorphism from a *)
(* PID with the descent clause, let k be finite, and let rb be a discrete    *)
(* module of G_{Q,S} = Gal(K_S/Q). Then the restriction iv p of              *)
(* galois_group(r,w) u to K_S is a continuous homomorphism of profinite      *)
(* groups (GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS with       *)
(* Library/galois.ml's GALOIS_GROUP_SUBFIELD_GENERATED_IMAGE and galrep.ml's *)
(* KRULL_TOPOLOGY_SUBFIELD_GENERATED_IMAGE), and the flat condition for rb o *)
(* iv p satisfies the local clause of LOCAL_CONDITIONS_SELMER_DET at p.      *)
(*                                                                           *)
(* FLAT_LOCAL_HYPOTHESES_QBAR is the instance at an actual place of Q-bar    *)
(* over p: r is the valuation ring v INTER Fix(D_V) of the decomposition     *)
(* field and u = I. QBAR_DECOMPOSITION_FIELD_DVR,                            *)
(* QBAR_DECOMPOSITION_FIELD_DESCENT and                                      *)
(* QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP (qbar.ml) discharge PID r, the      *)
(* monomorphism and the descent clause, and identify galois_group(r,w) I     *)
(* with the decomposition group D_V, so the clause holds with no hypothesis  *)
(* beyond the flatness of rb at the place.                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "FLT/flatcond.ml";;
needs "FLT/contlocal.ml";;
needs "FLT/galrep.ml";;

(* ------------------------------------------------------------------------- *)
(* The flat condition as a local condition. With the open-kernel condition   *)
(* of the Krull topology, the flat condition is invariant under strict       *)
(* equivalence (FLAT_CONDITION_STRICT with KERNEL_CONDITION_STRICT), and     *)
(* its tangent cocycles form a subgroup between the principal and the        *)
(* continuous crossed homomorphisms. This follows from                       *)
(* CONDITION_COCYCLES_CONTINUOUS_SUBGROUP, given the strict and              *)
(* residue-field axioms (with rb flat) and the joint and pushforward axioms  *)
(* (FLAT_CONDITION_JOINT and FLAT_CONDITION_PUSHFORWARD, over a PID with     *)
(* Galois descent).                                                          *)
(* ------------------------------------------------------------------------- *)

let FLAT_CONDITION_COCYCLES = prove
 (`!(r:R ring) (w:W ring) u n (k:K ring) rb (l:L ring) (pl:L->K).
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(ring_carrier k) /\
        discrete_group_module k (galois_group(r,w) u) (krull_topology(r,w) u)
          (free_module k {i:num | i < n}) rb /\
        residue_map (l,k) pl /\
        flat_galois_module (r,w) u (FST(free_module k {i | i < n})) rb
        ==> lift_condition_strict (galois_group(r,w) u) n k rb (l,pl)
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:(W->W)->(num->K#K)->num->K#K).
                  flat_condition (r,w) u n x rho /\
                  kernel_condition (galois_group(r,w) u) n
                    {h | h subgroup_of galois_group(r,w) u /\
                         open_in (krull_topology(r,w) u) h} x rho) /\
            condition_cocycles (galois_group(r,w) u) n k rb pl
              (\x rho. flat_condition (r,w) u n x rho /\
                       kernel_condition (galois_group(r,w) u) n
                         {h | h subgroup_of galois_group(r,w) u /\
                              open_in (krull_topology(r,w) u) h} x rho)
            subgroup_of
            FST(product_module (group_carrier(galois_group(r,w) u))
                  (\g. hom_module k (free_module k {i | i < n},
                                     free_module k {i | i < n}))) /\
            principal_crossed_homomorphisms (galois_group(r,w) u)
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (galois_group(r,w) u)
                 (free_module k {i | i < n}) rb rb)
            SUBSET
            condition_cocycles (galois_group(r,w) u) n k rb pl
              (\x rho. flat_condition (r,w) u n x rho /\
                       kernel_condition (galois_group(r,w) u) n
                         {h | h subgroup_of galois_group(r,w) u /\
                              open_in (krull_topology(r,w) u) h} x rho) /\
            condition_cocycles (galois_group(r,w) u) n k rb pl
              (\x rho. flat_condition (r,w) u n x rho /\
                       kernel_condition (galois_group(r,w) u) n
                         {h | h subgroup_of galois_group(r,w) u /\
                              open_in (krull_topology(r,w) u) h} x rho)
            SUBSET
            continuous_crossed_homomorphisms (galois_group(r,w) u)
              (krull_topology(r,w) u)
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (galois_group(r,w) u)
                 (free_module k {i | i < n}) rb rb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `w:W ring`; `u:R->W`; `n:num`; `k:K ring`;
    `rb:(W->W)->(num->K)->num->K`; `l:L ring`; `pl:L->K`]
   (INST_TYPE [`:K#(num->K)`,`:D`; `:K#K`,`:A`; `:K#K`,`:B`]
      FLAT_CONDITION_JOINT)) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `w:W ring`; `u:R->W`; `n:num`; `k:K ring`;
    `rb:(W->W)->(num->K)->num->K`; `l:L ring`; `pl:L->K`]
   (INST_TYPE [`:K#(num->K)`,`:A`; `:K#K`,`:B`]
      FLAT_CONDITION_PUSHFORWARD)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ THEN
    ASM_SIMP_TAC[ETA_AX; FLAT_CONDITION_STRICT; KERNEL_CONDITION_STRICT];
    MP_TAC(ISPECL
     [`galois_group(r:R ring,w:W ring) u`;
      `krull_topology(r:R ring,w:W ring) u`; `n:num`; `k:K ring`;
      `rb:(W->W)->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
      `flat_condition (r:R ring,w:W ring) u n:
         (K#K)ring#(L->K#K)#(K#K->K)->((W->W)->(num->K#K)->num->K#K)->bool`;
      `flat_condition (r:R ring,w:W ring) u n:
         (K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
         ((W->W)->(num->K#(num->K))->num->K#(num->K))->bool`]
      CONDITION_COCYCLES_CONTINUOUS_SUBGROUP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; FLAT_CONDITION_STRICT;
                 FLAT_CONDITION_RESIDUE_FIELD]]);;
