(* ========================================================================= *)
(* The inertia quotient at a place of Q-bar is procyclic. For an             *)
(* algebraically closed w of characteristic 0, Galois over its prime         *)
(* subfield, and a place (v,m) over a prime p, the inertia group I_V is a    *)
(* closed normal subgroup of the decomposition group D_V in the subspace     *)
(* Krull topology, and D_V/I_V with the quotient topology has a procyclic    *)
(* presentation (QBAR_DECOMPOSITION_INERTIA_PROCYCLIC). This is the          *)
(* hypothesis on Gv/Iv of unipotentbound.ml's UNIPOTENT_LOCAL_CONDITION at   *)
(* the actual places.                                                        *)
(*                                                                           *)
(* The route. QBAR_DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM maps D_V onto the *)
(* Galois group of the residue field k(V) over the image of Q INTER v, with  *)
(* kernel I_V (ALGEBRAIC_VALUATION_SUBRING_RESIDUE_HOMOMORPHISM).            *)
(* That image generates exactly the prime subfield of k(V), which is finite  *)
(* (QBAR_RESIDUE_PRIME_SUBFIELD): a rational n/d in v has p prime to d, and  *)
(* maps to ring_of_int (n e) for d e == 1 mod p. Since k(V) is algebraically *)
(* closed and algebraic over F_p, PROCYCLIC_PRESENTATION_GALOIS_FINITE_FIELD *)
(* presents Gal(k(V)/F_p). The residue map is continuous for the Krull       *)
(* topologies, by CONTINUOUS_MAP_POINTWISE_TOPOLOGY: at X = x + m with x in  *)
(* O_w it is f |-> f x + m. A continuous epimorphism from a profinite group  *)
(* onto a procyclically presented group presents the quotient by its kernel  *)
(* (PROCYCLIC_PRESENTATION_QUOTIENT_EPIMORPHISM): the kernel is closed as    *)
(* the preimage of a point of a Hausdorff space, the map is a quotient map   *)
(* by compactness (CONTINUOUS_IMP_QUOTIENT_MAP), so it sends saturated open  *)
(* sets to open sets, and the presentation transports through the induced    *)
(* isomorphism (QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM).                       *)
(* ========================================================================= *)

needs "FLT/galrep.ml";;
needs "FLT/localfield_tame.ml";;
needs "FLT/frobenius.ml";;

(* ------------------------------------------------------------------------- *)
(* Transport of a procyclic presentation to a quotient. For a profinite G, a *)
(* procyclic presentation (s0,p0) of H and a continuous epimorphism f from G *)
(* onto H, the kernel N of f is a closed normal subgroup, and G/N with the   *)
(* quotient topology has the presentation (N x0, p0 o g), where f x0 = s0    *)
(* and g is the induced isomorphism G/N -> H                                 *)
(* (PROCYCLIC_PRESENTATION_QUOTIENT_EPIMORPHISM). For the neighbourhood      *)
(* clause, an open w containing the identity of G/N pulls back to a          *)
(* saturated open set of G, whose image under the quotient map f is open in  *)
(* H.                                                                        *)
(* ------------------------------------------------------------------------- *)

let PROCYCLIC_PRESENTATION_QUOTIENT_EPIMORPHISM = prove
 (`!(G:K group) top (H:L group) topH f s0 p0.
        profinite_group G top /\
        procyclic_presentation H topH s0 p0 /\
        group_epimorphism (G,H) f /\
        continuous_map (top,topH) f
        ==> group_kernel (G,H) f normal_subgroup_of G /\
            closed_in top (group_kernel (G,H) f) /\
            ?s p. procyclic_presentation
                    (quotient_group G (group_kernel (G,H) f))
                    (quotient_topology
                      (top,right_coset G (group_kernel (G,H) f)))
                    s p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N = group_kernel (G,H) (f:K->L)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [procyclic_presentation]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_EPIMORPHISM]) THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:K group) /\
                topspace topH = group_carrier(H:L group) /\
                hausdorff_space (topH:L topology)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[profinite_group; topological_group]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:K->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `closed_in top (N:K->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `N = {x | x IN topspace top /\ (f:K->L) x IN {group_id H}}`
    SUBST1_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[group_kernel; IN_SING] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `topH:L topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (right_coset G N x = right_coset G N y <=>
               (f:K->L) x = f y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV
      (ASSUME `group_homomorphism (G,H) (f:K->L)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `H:L group`; `N:K->bool`; `f:K->L`]
    QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(K->bool)->L` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?x0:K. x0 IN group_carrier G /\ (f:K->L) x0 = s0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_image (G,H) (f:K->L) = group_carrier H` THEN
    REWRITE_TAC[group_image; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s0:L`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> can (find_term ((=) `g:(K->bool)->L`)) (concl th) &&
                     not (is_forall(concl th)))) THEN
  EXISTS_TAC `right_coset G N (x0:K)` THEN
  EXISTS_TAC `\n X. (p0:num->L->int) n ((g:(K->bool)->L) X)` THEN
  REWRITE_TAC[procyclic_presentation] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_QUOTIENT_GROUP THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[abelian_group] THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                 FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; GROUP_MUL] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL
      (ASSUME `group_homomorphism (G,H) (f:K->L)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    UNDISCH_TAC `abelian_group(H:L group)` THEN REWRITE_TAC[abelian_group] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; IN_ELIM_THM] THEN
    EXISTS_TAC `x0:K` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `s0:L`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\X. (p0:num->L->int) n ((g:(K->bool)->L) X)) = p0 n o g`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `H:L group` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`top:K topology`;
        `quotient_topology (top:K topology,right_coset G (N:K->bool))`]
        CONTINUOUS_COMPOSE_QUOTIENT_MAP) THEN
      EXISTS_TAC `right_coset G (N:K->bool)` THEN
      REWRITE_TAC[QUOTIENT_MAP_QUOTIENT_TOPOLOGY] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `(p0:num->L->int) n o (f:K->L)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[o_THM];
        MATCH_MP_TAC(ISPECL [`top:K topology`; `topH:L topology`]
          CONTINUOUS_MAP_COMPOSE) THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `rem`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_homomorphism (quotient_group G N,H) (g:(K->bool)->L)` THEN
    REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
    X_GEN_TAC `w:(K->bool)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `open_in top {x | x IN topspace top /\ right_coset G N (x:K) IN w}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC
       `quotient_topology (top:K topology,right_coset G (N:K->bool))` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC QUOTIENT_IMP_CONTINUOUS_MAP THEN
      REWRITE_TAC[QUOTIENT_MAP_QUOTIENT_TOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN `quotient_map (top,topH) (f:K->L)` MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_QUOTIENT_MAP THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[profinite_group]) THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `group_image (G,H) (f:K->L) = group_carrier H` THEN
        REWRITE_TAC[group_image]];
      ALL_TAC] THEN
    REWRITE_TAC[QUOTIENT_MAP_SATURATED_OPEN] THEN
    DISCH_THEN(MP_TAC o SPEC
      `{x | x IN topspace top /\ right_coset G N (x:K) IN w}` o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `x:K` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`x:K`; `y:K`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `right_coset:K group->(K->bool)->K->(K->bool)`))
            (concl th) &&
        can (find_term ((=) `f:K->L`)) (concl th) &&
        not (can (find_term ((=) `g:(K->bool)->L`)) (concl th)))) THEN
      ASM_SMT_TAC[];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `IMAGE (f:K->L) {x | x IN group_carrier G /\ right_coset G N x IN w}` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `open_in:L topology->(L->bool)->bool`))
            (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `group_id G:K` THEN
      ASM_SIMP_TAC[GROUP_ID; RIGHT_COSET_ID; SUBGROUP_OF_IMP_SUBSET] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[group_homomorphism];
        UNDISCH_TAC `group_id (quotient_group G (N:K->bool)) IN w` THEN
        ASM_SIMP_TAC[QUOTIENT_GROUP_ID]];
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; IMP_CONJ; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:K->L) x`) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ANTS_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,H) (f:K->L)` THEN
      REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:K`; `y:K`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `right_coset:K group->(K->bool)->K->(K->bool)`))
          (concl th) &&
      can (find_term ((=) `f:K->L`)) (concl th) &&
      not (can (find_term ((=) `g:(K->bool)->L`)) (concl th)))) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue field at a place of Q-bar over p. The subring of k(V)         *)
(* generated by the image of Q INTER v is the prime subfield of k(V), and    *)
(* that subfield is finite (QBAR_RESIDUE_PRIME_SUBFIELD). Then D_V/I_V =     *)
(* Gal(k(V)/F_p) is procyclic with the quotient topology                     *)
(* (QBAR_DECOMPOSITION_INERTIA_PROCYCLIC).                                   *)
(* ------------------------------------------------------------------------- *)

let QBAR_RESIDUE_PRIME_SUBFIELD = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\ prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> subring_generated (quotient_ring (subring_generated k v) m)
              (IMAGE (ring_coset (subring_generated k v) m)
                 {a | a IN ring_carrier(subfield_generated k {}) /\
                      a IN v}) =
            subfield_generated (quotient_ring (subring_generated k v) m) {} /\
            FINITE(ring_carrier
              (subfield_generated (quotient_ring (subring_generated k v) m)
                {}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_VALUATION_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  ABBREV_TAC `R = subring_generated k (v:A->bool)` THEN
  ABBREV_TAC `kv = quotient_ring R (m:A->bool)` THEN
  SUBGOAL_THEN `field(kv:(A->bool)ring)` ASSUME_TAC THENL
   [EXPAND_TAC "kv" THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated kv {}) =
    {ring_of_int (kv:(A->bool)ring) n | n IN (:int)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_SUBFIELD_EQ_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
  [GEN_REWRITE_TAC RAND_CONV [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRINGS_GENERATED_EQ THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN GEN_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [rand(rand w); `n:int`] RING_OF_INT)) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED]] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `{ring_of_int (kv:(A->bool)ring) n | n IN (:int)}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; RING_OF_INT]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A` o
    REWRITE_RULE[EXTENSION; IN_INTER; IN_ELIM_THM] o
    check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `ring_div:A ring->A->A->A`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` (X_CHOOSE_THEN `d:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`d:int`; `&1:int`; `&p:int`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    DISCH_THEN(X_CHOOSE_TAC `e:int`)] THEN
  EXISTS_TAC `n * e:int` THEN
  MP_TAC(ISPECL [`R:A ring`; `m:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_int (R:A ring) = ring_of_int k /\
                ring_mul (R:A ring) = ring_mul k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_int k d:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(&p divides (&0:int))` THEN REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k a (ring_of_int k d:A) = ring_of_int k n`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `a:A`)) THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:B`]
     (prove(`!k x y:B. field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
                ~(y = ring_0 k) ==> ring_mul k (ring_div k x y) y = x`,
            REPEAT STRIP_TAC THEN FIELD_TAC))) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `a:A`)) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    (ASSUME `ring_homomorphism (R,kv) (ring_coset R (m:A->bool))`)) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism (R,kv) (ring_coset R (m:A->bool))`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(ring_of_int k d:A) IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kv (ring_coset R m a) (ring_of_int kv d) =
    ring_of_int kv n:A->bool`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `ring_of_int k d:A`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_mul:A ring->A->A->A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kv (ring_of_int kv d) (ring_of_int kv e) = ring_1 kv:A->bool`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_1; RING_OF_INT_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_MUL] THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) o
    check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_of_int (kv:(A->bool)ring) n`)) THEN
  SUBGOAL_THEN `ring_coset R m (a:A) IN ring_carrier kv` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_INT; RING_MUL_RID] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN ASM_SMT_TAC[];
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (ring_of_int (kv:(A->bool)ring))
                    (ring_carrier(integer_mod_ring p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV; IN_IMAGE] THEN
    X_GEN_TAC `z:int` THEN EXISTS_TAC `z rem &p` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INT_REM];
      ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT;
                   LE_1]]]]);;

let QBAR_DECOMPOSITION_INERTIA_PROCYCLIC = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p
        ==> group_carrier(inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m)
            normal_subgroup_of
            decomposition_group(subfield_generated k {},k) I
              (m INTER ring_carrier(ring_of_integers k)) /\
            closed_in
             (subtopology (krull_topology(subfield_generated k {},k) I)
               (group_carrier
                 (decomposition_group(subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k)))))
             (group_carrier(inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)) /\
            ?s pr. procyclic_presentation
                    (quotient_group
                      (decomposition_group(subfield_generated k {},k) I
                        (m INTER ring_carrier(ring_of_integers k)))
                      (group_carrier
                        (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m)))
                    (quotient_topology
                      (subtopology
                        (krull_topology(subfield_generated k {},k) I)
                        (group_carrier
                          (decomposition_group
                            (subfield_generated k {},k) I
                            (m INTER ring_carrier(ring_of_integers k)))),
                       right_coset
                        (decomposition_group(subfield_generated k {},k)
                          I (m INTER ring_carrier(ring_of_integers k)))
                        (group_carrier
                          (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m))))
                    s pr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_RESIDUE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_RESIDUE_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM((fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "subring_generated"
     with Failure _ -> false))) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel"
     with Failure _ -> false))) THEN
  MATCH_MP_TAC PROCYCLIC_PRESENTATION_QUOTIENT_EPIMORPHISM THEN
  EXISTS_TAC
   `krull_topology(subfield_generated (quotient_ring (subring_generated k v) m)
                     {},
                   quotient_ring (subring_generated k v) (m:A->bool)) I` THEN
  MP_TAC(ISPECL [`I:(A->bool)->(A->bool)`;
    `subfield_generated (quotient_ring (subring_generated (k:A ring) v) m) {}`;
    `quotient_ring (subring_generated (k:A ring) v) m`]
    PROCYCLIC_PRESENTATION_GALOIS_FINITE_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_VALUATION_SUBRING_RESIDUE_ALGEBRAIC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> EXISTS_TAC(rand(rator(concl th))) THEN
                         EXISTS_TAC(rand(concl th)) THEN ASSUME_TAC th)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`]
    QBAR_DECOMPOSITION_GROUP_PROFINITE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
  REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
              TOPSPACE_SUBTOPOLOGY; TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_epimorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:A->bool`; `Y:A->bool`] THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(X:A->bool) IN ring_carrier(quotient_ring (subring_generated k v) m)`
  THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    ASM_CASES_TAC `X:A->bool = Y` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_IN_EMPTY] THEN
    MATCH_MP_TAC(MESON[OPEN_IN_TOPSPACE]
     `s = topspace top ==> open_in (top:B topology) s`) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_POINTWISE_TOPOLOGY] THEN
    SET_TAC[]] THEN
  UNDISCH_TAC
   `(X:A->bool) IN ring_carrier(quotient_ring (subring_generated k v) m)` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_RESIDUE_FIELD_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{z | z IN
         group_carrier(galois_group(subfield_generated k {},k) I)
         INTER
         group_carrier
          (decomposition_group (subfield_generated k {},k) I
             (m INTER ring_carrier (ring_of_integers k))) /\
         IMAGE z X = Y} =
    {z | z IN topspace
               (subtopology
                 (pointwise_topology
                   (group_carrier
                     (galois_group (subfield_generated k {},k) I)))
                 (group_carrier
                   (decomposition_group (subfield_generated k {},k) I
                      (m INTER ring_carrier (ring_of_integers k))))) /\
         (\f:A->A. f y0) z IN
         {t | ring_coset (subring_generated k v) m t = (Y:A->bool)}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_POINTWISE_TOPOLOGY] THEN
    X_GEN_TAC `z:A->A` THEN
    ASM_CASES_TAC
     `(z:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)
      INTER
      group_carrier
       (decomposition_group (subfield_generated k {},k) I
          (m INTER ring_carrier (ring_of_integers k)))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `subring_generated k (v:A->bool)`;
                   `m:A->bool`; `z:A->A`; `y0:A`]
      DECOMPOSITION_GROUP_IMAGE_RING_COSET) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `discrete_topology(:A)` THEN
    REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SUBSET_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_POINTWISE_EVALUATION]]);;
