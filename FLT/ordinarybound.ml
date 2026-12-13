(* ========================================================================= *)
(* The strictly ordinary local condition at p. For a profinite local group   *)
(* Gv and a discrete representation rb of Gv on k^2 (k finite of odd         *)
(* characteristic) that is strictly ordinary for an inertia subset N and a   *)
(* character psi (ordinary.ml), with some s in N such that pl(psi s) <> 1,   *)
(* the condition                                                             *)
(* "strictly ordinary", together with the open-kernel condition, satisfies   *)
(* the local clause of twtangent.ml's TAYLOR_WILES_TANGENT_SPACE_Q at p      *)
(* (STRICT_ORDINARY_LOCAL_CONDITION): invariance under strict equivalence,   *)
(* tangent cocycles forming a k-submodule between the principal and the      *)
(* continuous crossed homomorphisms, and a local bound Lt of dimension at    *)
(* most h^0(Gv, ad^0) + 1 containing the classes of the trace-zero tangent   *)
(* cocycles.                                                                 *)
(*                                                                           *)
(* Lt is the image of H^1(Gv, n_u) in H^1(Gv, ad^0), where u spans the       *)
(* stable line of rb and n_u, the endomorphisms that kill u and map into k   *)
(* u, is the span of N0 = (v |-> (u0 v1 - u1 v0) u). Gv acts on n_u by pl o  *)
(* psi (FREE_MODULE_2_LINE_NILPOTENT_CONJUGATE), so the Kummer bound for     *)
(* cyclotomic lines (kummerlocal.ml; here a hypothesis of the same shape)    *)
(* gives dim H^1(Gv, n_u) <= 2.                                              *)
(*                                                                           *)
(* - The classes: by STRICT_ORDINARY_CONDITION_TANGENT_LINE a tangent        *)
(* cocycle c is cohomologous to c + dX, whose values composed with rb(g) are *)
(* upper triangular with diagonal (pl(psi g) y, y); trace zero forces y = 0, *)
(* so c + dX has values in n_u (FREE_MODULE_2_TANGENT_SHAPE_NILPOTENT).      *)
(*                                                                           *)
(* - The bound: if h^0(Gv, ad^0) = 0, the class of dY, for the reflection Y  *)
(* = id - 2 psi_u(.) w with Y u = u (FREE_MODULE_2_LINE_REFLECTION), is a    *)
(* nonzero element of the kernel of H^1(n_u) -> H^1(ad^0): dY has values in  *)
(* n_u, and dY = dX with X in n_u would make Y - X invariant, hence 0, while *)
(* Y u = u. So the image has dimension at most 1 = h^0 + 1, and otherwise at *)
(* most 2 <= h^0 + 1.                                                        *)
(*                                                                           *)
(* STRICT_ORDINARY_LOCAL_HYPOTHESES_QBAR gives the remaining hypotheses of   *)
(* STRICT_ORDINARY_LOCAL_CONDITION at an actual place (v,m) of Q-bar over an *)
(* odd prime p, for Gv the decomposition group D_V with the subspace Krull   *)
(* topology and N the inertia group of (v,m): ~(char k | 2), D_V profinite   *)
(* (QBAR_DECOMPOSITION_GROUP_PROFINITE), N SUBSET D_V                        *)
(* (ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA), CP (an s in N with   *)
(* pl(psi s) <> 1, from QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT) and the      *)
(* Kummer bound (QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1 and its     *)
(* _CARD form). Its one hypothesis beyond the place data and k is the        *)
(* cyclotomic hypothesis on the strictly ordinary datum: pl(psi g) is the    *)
(* mod p cyclotomic character ring_of_int k (cyclotomic_character qb p g)    *)
(* for g in D_V, as it is when psi lifts the cyclotomic character.           *)
(*                                                                           *)
(* The last section proves three facts on the ordinary condition             *)
(* galois_rep_ordinary_at of galrepcond.ml for a representation r of the     *)
(* Galois group of qb on a^2, a local ring: (a)                              *)
(* GALOIS_REP_ORDINARY_LINE_FROBENIUS_SCALAR_UNIQUE_OF_INERTIA: if a is an   *)
(* integral domain and some inertia element acts nontrivially, the ordinary  *)
(* line is unique up to a unit and so is the scalar by which any s acts      *)
(* modulo it; (b) GALOIS_REP_ORDINARY_AT_OF_JOINTLY_INJECTIVE: r is ordinary *)
(* at p if its images under two jointly injective, unit-reflecting maps f1,  *)
(* f2 to local rings are, the f1 image having the cyclotomic determinant;    *)
(* (c) GALOIS_REP_ORDINARY_AT_OF_FORALL_QUOTIENT: over a noetherian local    *)
(* ring, r is ordinary at p if all its reductions modulo the powers of the   *)
(* maximal ideal are and have the cyclotomic determinant (Krull's            *)
(* intersection theorem and a family form of (b)).                           *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 29 theorems of this file are kept.   *)

needs "FLT/ordinary.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/kummerlocal.ml";;
needs "FLT/tameqbar.ml";;
needs "FLT/galrepcond.ml";;
needs "FLT/cycloinertia.ml";;
needs "FLT/strictpoints.ml";;

(* ------------------------------------------------------------------------- *)
(* Rank 2: the line module of a unimodular u in k^2. psi_u(v) = u0 v1 - u1   *)
(* v0 vanishes exactly on k u, and some w has psi_u(w) = 1                   *)
(* (FREE_MODULE_2_UNIMODULAR_COMPLEMENT). N0 = (v |-> psi_u(v) u) spans the  *)
(* endomorphisms that kill u and map into k u                                *)
(* (FREE_MODULE_2_LINE_NILPOTENT). For A B = 1 preserving k u with scalars   *)
(* (la,z) on the line and the quotient, la' and z' for B are inverse         *)
(* (FREE_MODULE_2_LINE_SCALARS_INVERSE) and A N0 B = (la z') N0              *)
(* (FREE_MODULE_2_LINE_NILPOTENT_CONJUGATE). The reflection Y = id - 2       *)
(* psi_u(.) w fixes u, is -1 on k^2/k u, and A Y B - Y kills u and maps into *)
(* k u (FREE_MODULE_2_LINE_REFLECTION). A trace-zero C with C o A upper      *)
(* triangular with diagonal (e y, y), for A with scalars (e z, z), kills u   *)
(* and maps into k u (FREE_MODULE_2_TANGENT_SHAPE_NILPOTENT).                *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_UNIMODULAR_COMPLEMENT = prove
 (`!(a:A ring) u.
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1))
        ==> ?w. w IN group_carrier(FST(free_module a {i:num | i < 2})) /\
                ring_sub a (ring_mul a (u 0) (w 1)) (ring_mul a (u 1) (w 0)) =
                ring_1 a /\
                !v. v IN group_carrier(FST(free_module a {i | i < 2}))
                    ==> ?t. t IN ring_carrier a /\
                            v = group_mul (FST(free_module a {i | i < 2}))
                                  (SND(free_module a {i | i < 2})
                                     (ring_sub a (ring_mul a (u 0) (v 1))
                                                 (ring_mul a (u 1) (v 0))) w)
                                  (SND(free_module a {i | i < 2}) t u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER) THEN
  SUBGOAL_THEN
   `?w. w IN group_carrier(FST(free_module (a:A ring) {i:num | i < 2})) /\
        ring_sub a (ring_mul a ((u:num->A) 0) (w 1)) (ring_mul a (u 1) (w 0)) =
        ring_1 a`
  MP_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [EXISTS_TAC `SND(free_module (a:A ring) {i:num | i < 2})
                     (ring_inv a ((u:num->A) 0))
                     (free_module_basis a {i | i < 2} 1)`;
      EXISTS_TAC `SND(free_module (a:A ring) {i:num | i < 2})
                     (ring_neg a (ring_inv a ((u:num->A) 1)))
                     (free_module_basis a {i | i < 2} 0)`] THEN
    (CONJ_TAC THENL
      [FREE_MODULE_2_CARRIER_TAC THEN ASM_SIMP_TAC[RING_INV; RING_NEG];
       REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
       FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
       RING_ATOMS_TAC THEN ASM_SIMP_TAC[RING_INV]]);
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
  MAP_EVERY (fun t ->
             MP_TAC(ISPECL [`a:A ring`; t] FREE_MODULE_2_IN_CARRIER) THEN
                      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC])
   [`v:num->A`; `w:num->A`] THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`;
    `group_div (FST(free_module (a:A ring) {i:num | i < 2})) v
       (SND(free_module a {i | i < 2})
        (ring_sub (a:A ring) (ring_mul a ((u:num->A) 0) ((v:num->A) 1))
         (ring_mul a (u 1) (v 0))) (w:num->A))`]
    FREE_MODULE_2_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    UNDISCH_TAC
     `ring_sub a (ring_mul a ((u:num->A) 0) ((w:num->A) 1))
                 (ring_mul a (u 1) (w 0)) = ring_1 a` THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                    SUBST1_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(AP_THM th `0`) THEN
                  MP_TAC(AP_THM th `1`)) THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]]);;

let FREE_MODULE_2_HOMOMORPHISM_SCALAR_RANK_ONE = prove
 (`!(a:A ring) s b0 b1 p.
        s IN ring_carrier a /\ b0 IN ring_carrier a /\ b1 IN ring_carrier a /\
        p IN group_carrier(FST(free_module a {i:num | i < 2}))
        ==> RESTRICTION (group_carrier(FST(free_module a {i:num | i < 2})))
              (\v. group_mul (FST(free_module a {i | i < 2}))
                     (SND(free_module a {i | i < 2}) s v)
                     (SND(free_module a {i | i < 2})
                        (ring_add a (ring_mul a b0 (v 0)) (ring_mul a b1 (v 1)))
                        p))
            IN group_carrier(FST(hom_module a (free_module a {i | i < 2},
                                               free_module a {i | i < 2})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < 2}`;
                 `free_module (a:A ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `x:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN FREE_MODULE_2_CARRIER_TAC;
    MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`a:A ring`; t] FREE_MODULE_2_IN_CARRIER) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC])
     [`x:num->A`; `y:num->A`] THEN
    ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_2_CLOSED];
    MAP_EVERY X_GEN_TAC [`c:A`; `x:num->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `x:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_2_CLOSED]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
    snd) THEN
  (ANTS_TAC THENL
    [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_LINE_NILPOTENT = prove
 (`!(k:K ring) u n.
        field k /\
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        n = RESTRICTION (group_carrier(FST(free_module k {i:num | i < 2})))
              (\v. SND(free_module k {i | i < 2})
                     (ring_sub k (ring_mul k (u 0) (v 1))
                                 (ring_mul k (u 1) (v 0))) u)
        ==> n IN group_carrier(FST(hom_module k (free_module k {i | i < 2},
                                                free_module k {i | i < 2}))) /\
            module_trace k (free_module k {i | i < 2}) n = ring_0 k /\
            ~(n = group_id(FST(hom_module k (free_module k {i | i < 2},
                                             free_module k {i | i < 2})))) /\
            n u = group_id(FST(free_module k {i | i < 2})) /\
            (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
                 ==> ?c. c IN ring_carrier k /\
                         n v = SND(free_module k {i | i < 2}) c u) /\
            !X. X IN group_carrier(FST(hom_module k
                       (free_module k {i | i < 2},free_module k
                        {i | i < 2}))) /\
                X u = group_id(FST(free_module k {i | i < 2})) /\
                (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
                     ==> ?c. c IN ring_carrier k /\
                             X v = SND(free_module k {i | i < 2}) c u)
                ==> ?c. c IN ring_carrier k /\
                        X = SND(hom_module k (free_module k {i | i < 2},
                                              free_module k {i | i < 2})) c n`,
  REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER o
      check (fun th -> aconv (concl th)
        `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                                         {i:num | i < 2}))`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`]
           FREE_MODULE_2_UNIMODULAR_COMPLEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->K` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:K ring`; `w:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
          ==> (n:(num->K)->num->K) v =
              SND(free_module k {i | i < 2})
                (ring_sub k (ring_mul k ((u:num->K) 0) (v 1))
                            (ring_mul k (u 1) (v 0))) u`
    ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `n:(num->K)->num->K`)) THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `(n:(num->K)->num->K) IN group_carrier(FST(hom_module k
         (free_module (k:K ring) {i:num | i < 2},free_module k {i | i < 2})))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(n:(num->K)->num->K) =
        RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
          (\v. group_mul (FST(free_module k {i | i < 2}))
                 (SND(free_module k {i | i < 2}) (ring_0 k) v)
                 (SND(free_module k {i | i < 2})
                    (ring_add k (ring_mul k (ring_neg k ((u:num->K) 1)) (v 0))
                                (ring_mul k (u 0) (v 1))) u))`
      SUBST1_TAC THENL
       [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `n:(num->K)->num->K`)) THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        W(MP_TAC o PART_MATCH (lhand o rand)
          (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
          snd) THEN
        (ANTS_TAC THENL
          [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC]) THEN
        REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
        CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FREE_MODULE_2_HOMOMORPHISM_SCALAR_RANK_ONE THEN
        ASM_SIMP_TAC[RING_0; RING_NEG]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `module_homomorphism k (free_module (k:K ring) {i:num | i < 2},
                             free_module k {i | i < 2}) (n:(num->K)->num->K)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(n:(num->K)->num->K) IN group_carrier(FST(hom_module k
         (free_module (k:K ring) {i:num | i < 2},free_module k
          {i | i < 2})))` THEN
      MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                     `free_module (k:K ring) {i:num | i < 2}`]
                       HOM_MODULE_GEN) THEN
      REWRITE_TAC[MODULE_FREE_MODULE] THEN
      DISCH_THEN(fun th ->
                 REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o lhand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN BETA_TAC THEN MATCH_MP_TAC
        FREE_MODULE_2_ENDOMORPHISM_ENTRIES THEN
        ASM_REWRITE_TAC[ARITH];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; ARITH] THEN
      REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  CONJ_TAC THENL
     [REWRITE_TAC[HOM_MODULE_ID] THEN
      DISCH_THEN(MP_TAC o C AP_THM `w:num->K`) THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 FREE_MODULE_OPERATIONS)] THEN
      DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN
                 MP_TAC(AP_THM th `1`)) THEN
      REWRITE_TAC[FREE_MODULE_2_OPERATIONS; RESTRICTION;
                  IN_ELIM_THM; ARITH] THEN
      ASM_SIMP_TAC[RING_MUL_LID] THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `(u:num->K) 0 = ring_0 k`;
                                  ASSUME `(u:num->K) 1 = ring_0 k`]) THEN
      ASM_SMT_TAC[RING_UNIT_0; TRIVIAL_RING_10];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
        snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FREE_MODULE_2_CARRIER_TAC; REWRITE_TAC[GROUP_ID]];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FREE_MODULE_2_OPERATIONS;
                  CONJUNCT1(CONJUNCT2 FREE_MODULE_OPERATIONS);
                  RESTRICTION; IN_ELIM_THM; ARITH] THEN
      CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      EXISTS_TAC `ring_sub k (ring_mul k ((u:num->K) 0) ((v:num->K) 1))
                             (ring_mul k (u 1) (v 0))` THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL];
      ALL_TAC] THEN
  X_GEN_TAC `X:(num->K)->num->K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num->K` o check (fun th ->
       is_forall(concl th) &&
       can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  UNDISCH_TAC `(X:(num->K)->num->K) IN group_carrier(FST(hom_module k
         (free_module (k:K ring) {i:num | i < 2},free_module k
          {i | i < 2})))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
        check (fun th -> rand(concl th) = `X:(num->K)->num->K`)) THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:num->K` o check (fun th ->
       is_forall(concl th) &&
       can (find_term ((=) `w:num->K`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:K` (CONJUNCTS_THEN2 ASSUME_TAC
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]))) THEN
  SUBGOAL_THEN
     `SND(free_module (k:K ring) {i:num | i < 2})
        (ring_sub k (ring_mul k ((u:num->K) 0) ((v:num->K) 1))
                    (ring_mul k (u 1) (v 0))) (w:num->K) IN
      group_carrier(FST(free_module k {i | i < 2})) /\
      SND(free_module k {i | i < 2}) (t:K) u IN
      group_carrier(FST(free_module k {i | i < 2})) /\
      ring_sub k (ring_mul k ((u:num->K) 0) ((v:num->K) 1))
                 (ring_mul k (u 1) (v 0)) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC THEN REWRITE_TAC[GROUP_ID];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS;
                CONJUNCT1(CONJUNCT2 FREE_MODULE_OPERATIONS);
                RESTRICTION; IN_ELIM_THM; ARITH] THEN
    CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_LINE_SCALARS_INVERSE = prove
 (`!(k:K ring) u A B la la' z z'.
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        module_homomorphism k
          (free_module k {i | i < 2},free_module k {i | i < 2}) A /\
        module_homomorphism k
          (free_module k {i | i < 2},free_module k {i | i < 2}) B /\
        la IN ring_carrier k /\ la' IN ring_carrier k /\
        z IN ring_carrier k /\ z' IN ring_carrier k /\
        (!x. x IN group_carrier(FST(free_module k {i | i < 2}))
             ==> A(B x) = x) /\
        A u = SND(free_module k {i | i < 2}) la u /\
        B u = SND(free_module k {i | i < 2}) la' u /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     A v = group_mul (FST(free_module k {i | i < 2}))
                             (SND(free_module k {i | i < 2}) z v)
                             (SND(free_module k {i | i < 2}) c u)) /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     B v = group_mul (FST(free_module k {i | i < 2}))
                             (SND(free_module k {i | i < 2}) z' v)
                             (SND(free_module k {i | i < 2}) c u))
        ==> ring_mul k la la' = ring_1 k /\ ring_mul k z z' = ring_1 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER o
      check (fun th -> aconv (concl th)
        `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                                         {i:num | i < 2}))`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`]
           FREE_MODULE_2_UNIMODULAR_COMPLEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->K` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:K ring`; `w:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
        check (fun th -> rand(concl th) = t)))
     [`A:(num->K)->num->K`; `B:(num->K)->num->K`] THEN
  SUBGOAL_THEN
     `SND(free_module (k:K ring) {i:num | i < 2}) la'
        (SND(free_module k {i | i < 2}) (la:K) u) = u`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(A:(num->K)->num->K)(SND(free_module (k:K ring)
                                 {i:num | i < 2}) la' u) =
        SND(free_module k {i | i < 2}) la'
          (SND(free_module k {i | i < 2}) la u)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(A:(num->K)->num->K)(B(u:num->K)) = u` MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
  CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `ring_mul k (la':K) la`;
                     `ring_1 k:K`] FREE_MODULE_2_SMUL_UNIMODULAR_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_1]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
         `SND(free_module (k:K ring) {i:num | i < 2}) la'
            (SND(free_module k {i | i < 2}) (la:K) u) = u`)) THEN
        DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN
                   MP_TAC(AP_THM th `1`)) THEN
        W(MP_TAC o PART_MATCH (lhand o rand)
          (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
          rand o rand o snd) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC THEN
          ASM_SIMP_TAC[RING_MUL; RING_1];
          DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
        REPEAT DISCH_TAC THEN CONJ_TAC THEN RING_ASM_ATOMS_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN ASM_SMT_TAC[RING_MUL_SYM]];
      ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c1:K` STRIP_ASSUME_TAC o C MP
              (ASSUME `(w:num->K) IN
                       group_carrier(FST(free_module (k:K ring)
                                         {i:num | i < 2}))`) o
      SPEC `w:num->K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `z':K`)) (concl th) &&
      can (find_term ((=) `B:(num->K)->num->K`)) (concl th))) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c2:K` STRIP_ASSUME_TAC o C MP
                (ASSUME `(w:num->K) IN
                         group_carrier(FST(free_module (k:K ring)
                                           {i:num | i < 2}))`) o
      SPEC `w:num->K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `z:K`)) (concl th) &&
      can (find_term ((=) `A:(num->K)->num->K`)) (concl th) &&
      not(can (find_term ((=) `B:(num->K)->num->K`)) (concl th)))) THEN
    SUBGOAL_THEN `(A:(num->K)->num->K)(B(w:num->K)) = w` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC
                 (LAND_CONV o LAND_CONV o RAND_CONV) [th]) o
      check (fun th -> is_eq(concl th) &&
                       lhs(concl th) = `(B:(num->K)->num->K) w`)) THEN
    SUBGOAL_THEN
     `SND(free_module (k:K ring) {i:num | i < 2}) z' (w:num->K) IN
      group_carrier(FST(free_module k {i | i < 2})) /\
      SND(free_module k {i | i < 2}) (c1:K) u IN
      group_carrier(FST(free_module k {i | i < 2}))`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)) THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    UNDISCH_TAC `ring_sub k (ring_mul k ((u:num->K) 0) ((w:num->K) 1))
                            (ring_mul k (u 1) (w 0)) = ring_1 k` THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_LINE_NILPOTENT_CONJUGATE = prove
 (`!(k:K ring) u n A B la z'.
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        n = RESTRICTION (group_carrier(FST(free_module k {i:num | i < 2})))
              (\v. SND(free_module k {i | i < 2})
                     (ring_sub k (ring_mul k (u 0) (v 1))
                                 (ring_mul k (u 1) (v 0))) u) /\
        module_homomorphism k
          (free_module k {i | i < 2},free_module k {i | i < 2}) A /\
        module_homomorphism k
          (free_module k {i | i < 2},free_module k {i | i < 2}) B /\
        la IN ring_carrier k /\ z' IN ring_carrier k /\
        A u = SND(free_module k {i | i < 2}) la u /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     B v = group_mul (FST(free_module k {i | i < 2}))
                             (SND(free_module k {i | i < 2}) z' v)
                             (SND(free_module k {i | i < 2}) c u))
        ==> RESTRICTION (group_carrier(FST(free_module k {i | i < 2})))
              (\x. A(n(B x))) =
            SND(hom_module k (free_module k {i | i < 2},
                              free_module k {i | i < 2}))
              (ring_mul k la z') n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER o
      check (fun th -> aconv (concl th)
             `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                                              {i:num | i < 2}))`)) THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
        check (fun th -> rand(concl th) = t)))
     [`A:(num->K)->num->K`; `B:(num->K)->num->K`] THEN
    SUBGOAL_THEN
     `!v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
          ==> (n:(num->K)->num->K) v =
              SND(free_module k {i | i < 2})
                (ring_sub k (ring_mul k ((u:num->K) 0) (v 1))
                            (ring_mul k (u 1) (v 0))) u`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `n:(num->K)->num->K`)) THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `x:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC o C MP (ASSUME
      `(x:num->K) IN group_carrier(FST(free_module (k:K ring)
                                       {i:num | i < 2}))`) o
      SPEC `x:num->K` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `z':K`)) (concl th))) THEN
    SUBGOAL_THEN
     `(B:(num->K)->num->K) x IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `(B:(num->K)->num->K) x`]
      FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ALL_TAC THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `(B:(num->K)->num->K) x` th)
        (ASSUME `(B:(num->K)->num->K) x IN
                 group_carrier(FST(free_module (k:K ring)
                                   {i:num | i < 2}))`)]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `n:(num->K)->num->K`)) (concl th))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `x:num->K` th)
        (ASSUME `(x:num->K) IN
                 group_carrier(FST(free_module (k:K ring)
                                   {i:num | i < 2}))`)]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `n:(num->K)->num->K`)) (concl th))) THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k ((u:num->K) 0) ((B:(num->K)->num->K) x 1))
                 (ring_mul k (u 1) (B x 0)) IN ring_carrier (k:K ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_LINE_REFLECTION = prove
 (`!(k:K ring) u w Y.
        field k /\
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        w IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        ring_sub k (ring_mul k (u 0) (w 1)) (ring_mul k (u 1) (w 0)) =
        ring_1 k /\
        Y = RESTRICTION (group_carrier(FST(free_module k {i:num | i < 2})))
              (\v. group_mul (FST(free_module k {i | i < 2}))
                     (SND(free_module k {i | i < 2}) (ring_1 k) v)
                     (SND(free_module k {i | i < 2})
                        (ring_add k
                          (ring_mul k (ring_mul k (ring_of_num k 2) (u 1))
                                      (v 0))
                          (ring_mul k
                             (ring_neg k (ring_mul k (ring_of_num k 2) (u 0)))
                             (v 1)))
                        w))
        ==> Y IN group_carrier(FST(hom_module k (free_module k {i | i < 2},
                                                free_module k {i | i < 2}))) /\
            module_trace k (free_module k {i | i < 2}) Y = ring_0 k /\
            Y u = u /\
            (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
                 ==> ?c. c IN ring_carrier k /\
                         Y v = group_mul (FST(free_module k {i | i < 2}))
                                 (SND(free_module k {i | i < 2})
                                    (ring_neg k (ring_1 k)) v)
                                 (SND(free_module k {i | i < 2}) c u)) /\
            !A B la la' z z'.
               module_homomorphism k
                 (free_module k {i | i < 2},free_module k {i | i < 2}) A /\
               module_homomorphism k
                 (free_module k {i | i < 2},free_module k {i | i < 2}) B /\
               la IN ring_carrier k /\ la' IN ring_carrier k /\
               z IN ring_carrier k /\ z' IN ring_carrier k /\
               A u = SND(free_module k {i | i < 2}) la u /\
               B u = SND(free_module k {i | i < 2}) la' u /\
               (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
                    ==> ?c. c IN ring_carrier k /\
                            A v = group_mul (FST(free_module k {i | i < 2}))
                                    (SND(free_module k {i | i < 2}) z v)
                                    (SND(free_module k {i | i < 2}) c u)) /\
               (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
                    ==> ?c. c IN ring_carrier k /\
                            B v = group_mul (FST(free_module k {i | i < 2}))
                                    (SND(free_module k {i | i < 2}) z' v)
                                    (SND(free_module k {i | i < 2}) c u)) /\
               ring_mul k la la' = ring_1 k /\ ring_mul k z z' = ring_1 k
               ==> group_div (FST(free_module k {i | i < 2}))
                 (A(Y(B u))) (Y u) =
                   group_id(FST(free_module k {i | i < 2})) /\
                   !v. v IN group_carrier(FST(free_module k {i | i < 2}))
                       ==> ?c. c IN ring_carrier k /\
                               group_div (FST(free_module k {i | i < 2}))
                                 (A(Y(B v))) (Y v) =
                               SND(free_module k {i | i < 2}) c u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Y:(num->K)->num->K`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER o
    check (fun th -> aconv (concl th)
      `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                                       {i:num | i < 2}))`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER o
    check (fun th -> aconv (concl th)
      `(w:num->K) IN group_carrier(FST(free_module (k:K ring)
                                       {i:num | i < 2}))`)) THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> (Y:(num->K)->num->K) v =
            group_mul (FST(free_module k {i | i < 2}))
              (SND(free_module k {i | i < 2}) (ring_1 k) v)
              (SND(free_module k {i | i < 2})
                 (ring_add k
                   (ring_mul k (ring_mul k (ring_of_num k 2) ((u:num->K) 1))
                               (v 0))
                   (ring_mul k
                      (ring_neg k (ring_mul k (ring_of_num k 2) (u 0)))
                      (v 1)))
                 (w:num->K))`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Y:(num->K)->num->K`)) THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Y:(num->K)->num->K) IN group_carrier(FST(hom_module k
       (free_module (k:K ring) {i:num | i < 2},free_module k {i | i < 2})))`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Y:(num->K)->num->K`)) THEN
    MATCH_MP_TAC FREE_MODULE_2_HOMOMORPHISM_SCALAR_RANK_ONE THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_NEG; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k (free_module (k:K ring) {i:num | i < 2},
                           free_module k {i | i < 2}) (Y:(num->K)->num->K)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(Y:(num->K)->num->K) IN group_carrier(FST(hom_module k
       (free_module (k:K ring) {i:num | i < 2},free_module k
        {i | i < 2})))` THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `Y:(num->K)->num->K`)) THEN
  SUBGOAL_THEN `ring_of_num (k:K ring) 2 IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `module_trace k (free_module (k:K ring) {i:num | i < 2})
                  (Y:(num->K)->num->K) = ring_0 k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC FREE_MODULE_2_ENDOMORPHISM_ENTRIES THEN
      ASM_REWRITE_TAC[ARITH];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; ARITH] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    UNDISCH_TAC `ring_sub k (ring_mul k ((u:num->K) 0) ((w:num->K) 1))
                            (ring_mul k (u 1) (w 0)) = ring_1 k` THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Y:(num->K)->num->K) u = u` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> ?c. c IN ring_carrier k /\
                (Y:(num->K)->num->K) v =
                group_mul (FST(free_module k {i | i < 2}))
                  (SND(free_module k {i | i < 2}) (ring_neg k (ring_1 k)) v)
                  (SND(free_module k {i | i < 2}) c (u:num->K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `Y:(num->K)->num->K`; `u:num->K`;
                   `ring_neg k (ring_1 k):K`] FREE_MODULE_2_LINE_CONDITION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; ARITH] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    UNDISCH_TAC `ring_sub k (ring_mul k ((u:num->K) 0) ((w:num->K) 1))
                            (ring_mul k (u 1) (w 0)) = ring_1 k` THEN
    DISCH_TAC THEN CONJ_TAC THEN RING_ASM_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`A:(num->K)->num->K`; `B:(num->K)->num->K`; `la:K`;
                       `la':K`; `z:K`; `z':K`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = t)))
   [`A:(num->K)->num->K`; `B:(num->K)->num->K`] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(Y:(num->K)->num->K) (SND(free_module (k:K ring) {i:num | i < 2}) la' u) =
      SND(free_module k {i | i < 2}) la' u /\
      (A:(num->K)->num->K) (SND(free_module (k:K ring) {i:num | i < 2}) la' u) =
      SND(free_module k {i | i < 2}) la' (SND(free_module k {i | i < 2}) la u)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `SND(free_module (k:K ring) {i:num | i < 2}) la'
            ((Y:(num->K)->num->K) u)` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
        TRANS_TAC EQ_TRANS
         `SND(free_module (k:K ring) {i:num | i < 2}) la'
            ((A:(num->K)->num->K) u)` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC THEN REWRITE_TAC[GROUP_ID];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS;
                CONJUNCT1(CONJUNCT2 FREE_MODULE_OPERATIONS);
                RESTRICTION; IN_ELIM_THM; ARITH] THEN
    CONJ_TAC THEN RING_ASM_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c1:K` STRIP_ASSUME_TAC o C MP (ASSUME
      `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                                       {i:num | i < 2}))`) o
      SPEC `v:num->K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `z':K`)) (concl th) &&
      can (find_term ((=) `B:(num->K)->num->K`)) (concl th))) THEN
    SUBGOAL_THEN `(B:(num->K)->num->K) (v:num->K) IN
                  group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
    ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c2:K` STRIP_ASSUME_TAC o C MP (ASSUME
      `(B:(num->K)->num->K) (v:num->K) IN
       group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`) o
      SPEC `(B:(num->K)->num->K) (v:num->K)` o check
        (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_neg (k:K ring) (ring_1 k)`)) (concl th) &&
      can (find_term ((=) `Y:(num->K)->num->K`)) (concl th))) THEN
    SUBGOAL_THEN `(Y:(num->K)->num->K) ((B:(num->K)->num->K) (v:num->K)) IN
                  group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
    ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c3:K` STRIP_ASSUME_TAC o C MP (ASSUME
      `(Y:(num->K)->num->K) ((B:(num->K)->num->K) (v:num->K)) IN
       group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`) o
      SPEC `(Y:(num->K)->num->K) ((B:(num->K)->num->K) (v:num->K))` o check
        (fun th -> is_forall(concl th) &&
      can (find_term ((=) `z:K`)) (concl th) &&
      can (find_term ((=) `A:(num->K)->num->K`)) (concl th) &&
      not(can (find_term ((=) `B:(num->K)->num->K`)) (concl th)))) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c4:K` STRIP_ASSUME_TAC o C MP (ASSUME
      `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                                       {i:num | i < 2}))`) o
      SPEC `v:num->K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_neg (k:K ring) (ring_1 k)`)) (concl th) &&
      can (find_term ((=) `Y:(num->K)->num->K`)) (concl th))) THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`;
      `group_div (FST(free_module (k:K ring) {i:num | i < 2}))
         ((A:(num->K)->num->K)
          ((Y:(num->K)->num->K) ((B:(num->K)->num->K) (v:num->K)))) (Y v)`]
           FREE_MODULE_2_LINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
      SUBST1_TAC] THEN
    ASM_REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    RING_ASM_ATOMS_TAC THEN ASM_REWRITE_TAC[]]);;

let FREE_MODULE_2_TANGENT_SHAPE_NILPOTENT = prove
 (`!(k:K ring) u A B C e z la' z' y.
        field k /\ ~(ring_char k divides 2) /\
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        module_homomorphism k
          (free_module k {i | i < 2},free_module k {i | i < 2}) A /\
        module_homomorphism k
          (free_module k {i | i < 2},free_module k {i | i < 2}) B /\
        module_homomorphism k
          (free_module k {i | i < 2},free_module k {i | i < 2}) C /\
        e IN ring_carrier k /\ z IN ring_carrier k /\ la' IN ring_carrier k /\
        z' IN ring_carrier k /\ y IN ring_carrier k /\
        (!x. x IN group_carrier(FST(free_module k {i | i < 2}))
             ==> A(B x) = x) /\
        A u = SND(free_module k {i | i < 2}) (ring_mul k e z) u /\
        B u = SND(free_module k {i | i < 2}) la' u /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     B v = group_mul (FST(free_module k {i | i < 2}))
                             (SND(free_module k {i | i < 2}) z' v)
                             (SND(free_module k {i | i < 2}) c u)) /\
        ring_mul k (ring_mul k e z) la' = ring_1 k /\
        ring_mul k z z' = ring_1 k /\
        C(A u) = SND(free_module k {i | i < 2}) (ring_mul k e y) u /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?a. a IN ring_carrier k /\
                     C(A v) = group_mul (FST(free_module k {i | i < 2}))
                                (SND(free_module k {i | i < 2}) y v)
                                (SND(free_module k {i | i < 2}) a u)) /\
        module_trace k (free_module k {i | i < 2}) C = ring_0 k
        ==> C u = group_id(FST(free_module k {i | i < 2})) /\
            !v. v IN group_carrier(FST(free_module k {i | i < 2}))
                ==> ?c. c IN ring_carrier k /\
                        C v = SND(free_module k {i | i < 2}) c u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER o
    check (fun th -> aconv (concl th)
           `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                                            {i:num | i < 2}))`)) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = t)))
   [`A:(num->K)->num->K`; `B:(num->K)->num->K`; `C:(num->K)->num->K`] THEN
  ABBREV_TAC `q = ring_mul k (z':K) y` THEN
  SUBGOAL_THEN `(q:K) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(C:(num->K)->num->K) u IN
                group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `C:(num->K)->num->K`)) (concl th) &&
      not(can (find_term ((=) `y:K`)) (concl th)) &&
      not(is_conj(lhand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(C:(num->K)->num->K) u`]
         FREE_MODULE_2_IN_CARRIER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `SND(free_module (k:K ring) {i:num | i < 2}) (ring_mul k e z)
      ((C:(num->K)->num->K) u) =
    SND(free_module k {i | i < 2}) (ring_mul k e y) (u:num->K)`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(C:(num->K)->num->K)
        (SND(free_module (k:K ring) {i:num | i < 2}) (ring_mul k e z) u)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(A:(num->K)->num->K) u`)) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(C:(num->K)->num->K) u =
                SND(free_module (k:K ring) {i:num | i < 2}) q u`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN EXPAND_TAC "q" THEN
    CONJ_TAC THEN RING_ASM_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> ?c. c IN ring_carrier k /\
                (C:(num->K)->num->K) v =
                group_mul (FST(free_module k {i | i < 2}))
                  (SND(free_module k {i | i < 2}) q v)
                  (SND(free_module k {i | i < 2}) c (u:num->K))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      FIRST_ASSUM(X_CHOOSE_THEN `c1:K` STRIP_ASSUME_TAC o C MP (ASSUME
        `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                                         {i:num | i < 2}))`) o
        SPEC `v:num->K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `z':K`)) (concl th) &&
        can (find_term ((=) `B:(num->K)->num->K`)) (concl th))) THEN
      SUBGOAL_THEN `(B:(num->K)->num->K) (v:num->K) IN
                    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
      ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
      FIRST_ASSUM(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC o C MP (ASSUME
        `(B:(num->K)->num->K) (v:num->K) IN
         group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`) o
        SPEC `(B:(num->K)->num->K) (v:num->K)` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `C:(num->K)->num->K`)) (concl th) &&
        can (find_term ((=) `y:K`)) (concl th))) THEN
    SUBGOAL_THEN `(A:(num->K)->num->K) (B (v:num->K)) = v` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(C:(num->K)->num->K) ((A:(num->K)->num->K)
                           ((B:(num->K)->num->K) (v:num->K)))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `ring_add k (ring_mul k y c1) (a:K)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN EXPAND_TAC "q" THEN
    CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k q q = ring_0 (k:K ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `C:(num->K)->num->K`; `u:num->K`; `q:K`; `q:K`]
      FREE_MODULE_2_LINE_TRACE_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];
                    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    UNDISCH_TAC `module_trace k (free_module (k:K ring) {i:num | i < 2})
                   (C:(num->K)->num->K) = ring_0 k` THEN
    ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o lhand o
      lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC FREE_MODULE_2_ENDOMORPHISM_ENTRIES THEN
      ASM_REWRITE_TAC[ARITH];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `q = ring_0 (k:K ring)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul k (ring_of_num k 2) q = ring_0 (k:K ring)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_add k q q = ring_0 (k:K ring)` THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC THEN REWRITE_TAC[GROUP_ID];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS;
                CONJUNCT1(CONJUNCT2 FREE_MODULE_OPERATIONS);
                RESTRICTION; IN_ELIM_THM; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC o C MP (ASSUME
      `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                                       {i:num | i < 2}))`) o
      SPEC `v:num->K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `q:K`)) (concl th) &&
      can (find_term ((=) `C:(num->K)->num->K`)) (concl th))) THEN
    EXISTS_TAC `c:K` THEN ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The strictly ordinary local condition at p, in the clause form of         *)
(* TAYLOR_WILES_TANGENT_SPACE_Q, with the bound h^0 + 1. The Kummer bound    *)
(* for cyclotomic lines is a hypothesis here, for modules of the type of the *)
(* line module.                                                              *)
(* ------------------------------------------------------------------------- *)

let STRICT_ORDINARY_LOCAL_CONDITION = prove
 (`!(k:K ring) (Gv:E group) topv rb (l:L ring) (pl:L->K) N (psi:E->L) s.
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
        profinite_group Gv topv /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        N SUBSET group_carrier Gv /\
        (!g. g IN group_carrier Gv ==> psi g IN ring_carrier l) /\
        s IN N /\ ~(pl(psi s) = ring_1 k) /\
        strict_ordinary_condition (group_carrier Gv) N psi (k,pl,(I:K->K)) rb /\
        (!(M:((num->K)->num->K) group#(K->((num->K)->num->K)->(num->K)->num->K))
          act.
            discrete_group_module k Gv topv M act /\
            FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
            (!g x. g IN group_carrier Gv /\ x IN group_carrier(FST M)
                   ==> act g x = SND M (pl(psi g)) x)
            ==> FINITE(group_carrier(FST(group_continuous_cohomology Gv topv
                         M act 1))) /\
                module_dimension k (group_continuous_cohomology Gv topv M act 1)
                <= 2)
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:(K#K)ring#(L->K#K)#(K#K->K)) (rho:E->(num->K#K)->num->K#K).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            submodule k
              (product_module (group_carrier Gv)
                 (\g. hom_module k (free_module k {i | i < 2},
                                    free_module k {i | i < 2})))
              (condition_cocycles Gv 2 k rb pl
                 (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                   (rho:E->(num->K#K)->num->K#K).
                    strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                    kernel_condition Gv 2
                      {h | h subgroup_of Gv /\ open_in topv h} x rho)) /\
            principal_crossed_homomorphisms Gv
              (hom_module k (free_module k {i | i < 2},
                             free_module k {i | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2}) rb rb)
            SUBSET
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:E->(num->K#K)->num->K#K).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2
                   {h | h subgroup_of Gv /\ open_in topv h} x rho) /\
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:E->(num->K#K)->num->K#K).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2
                   {h | h subgroup_of Gv /\ open_in topv h} x rho)
            SUBSET
            continuous_crossed_homomorphisms Gv topv
              (hom_module k (free_module k {i | i < 2},
                             free_module k {i | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2}) rb rb) /\
            ?Lt. submodule k (group_continuous_cohomology Gv topv
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1)
                   Lt /\
                 module_dimension k
                   (subgroup_generated
                      (FST(group_continuous_cohomology Gv topv
                        (trace_zero_module k (free_module k {i | i < 2}))
                        (hom_module_action Gv (free_module k {i | i < 2})
                           rb rb) 1)) Lt,
                    SND(group_continuous_cohomology Gv topv
                        (trace_zero_module k (free_module k {i | i < 2}))
                        (hom_module_action Gv (free_module k {i | i < 2})
                           rb rb) 1)) <=
                 module_dimension k
                   (group_continuous_cohomology Gv topv
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action Gv (free_module k {i | i < 2}) rb rb)
                     0) + 1 /\
                 {right_coset
                   (subgroup_generated
                    (FST(group_cochains Gv
                         (trace_zero_module k (free_module k {i | i < 2})) 1))
                      (group_continuous_cocycles Gv topv
                       (trace_zero_module k (free_module k {i | i < 2}))
                         (hom_module_action Gv (free_module k {i | i < 2})
                            rb rb) 1))
                   (group_continuous_coboundaries Gv topv
                    (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action Gv (free_module k {i | i < 2})
                         rb rb) 1)
                   (RESTRICTION (group_tuples Gv 1) (\t. c(t 0))) |c|
                  c IN {d | d IN condition_cocycles Gv 2 k rb pl
                              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                                (rho:E->(num->K#K)->num->K#K).
                                 strict_ordinary_condition (group_carrier Gv)
                                   N psi x rho /\
                                 kernel_condition Gv 2
                                   {h | h subgroup_of Gv /\ open_in topv h}
                                   x rho) /\
                            !g. g IN group_carrier Gv
                                ==> module_trace k
                                      (free_module k {i | i < 2}) (d g) =
                                    ring_0 k}}
                 SUBSET Lt`,
  let th_sp = REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`;
      `FST(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
      `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`]
     MODULE_SPAN_SING) in
  let sKK = `strict_ordinary_condition (group_carrier (Gv:E group)) (N:E->bool)
               (psi:E->L):
             (K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool`
  and sKN = `strict_ordinary_condition (group_carrier (Gv:E group)) (N:E->bool)
               (psi:E->L):
             (K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
             (E->(num->K#(num->K))->num->K#(num->K))->bool`
  and kKK = `kernel_condition (Gv:E group) 2
               {h | h subgroup_of Gv /\ open_in (topv:E topology) h}:
             (K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool`
  and kKN = `kernel_condition (Gv:E group) 2
               {h | h subgroup_of Gv /\ open_in (topv:E topology) h}:
             (K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
             (E->(num->K#(num->K))->num->K#(num->K))->bool` in
    let rq2_conjc q1 q2 =
    let x,rho = match dest_type(type_of q1) with
        "fun",[a;b] -> mk_var("x",a), mk_var("rho",fst(dest_fun_ty b))
      | _ -> failwith "conjc" in
    list_mk_abs([x;rho], mk_conj(list_mk_comb(q1,[x;rho]),
                                 list_mk_comb(q2,[x;rho]))) in
    let RQ2_SO_AXIOM_TAC : tactic =
    FIRST [MATCH_MP_TAC STRICT_ORDINARY_CONDITION_STRICT;
           MATCH_MP_TAC STRICT_ORDINARY_CONDITION_RESIDUE_FIELD;
           MATCH_MP_TAC STRICT_ORDINARY_CONDITION_JOINT THEN EXISTS_TAC `s:E`;
           MATCH_MP_TAC STRICT_ORDINARY_CONDITION_PUSHFORWARD] THEN
    ASM_REWRITE_TAC[SUBSET_REFL]
  and RQ2_KERNEL_AXIOM_TAC : tactic =
    FIRST [MATCH_ACCEPT_TAC KERNEL_CONDITION_STRICT;
           MATCH_MP_TAC KERNEL_CONDITION_JOINT;
           MATCH_MP_TAC KERNEL_CONDITION_RESIDUE_FIELD;
           MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD] THEN
    ASM_REWRITE_TAC[] in
  let SND_TZ_RQ2 = prove
     (`SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) =
       SND(hom_module k (free_module k {i | i < 2},free_module k {i | i < 2}))`,
      REWRITE_TAC[trace_zero_module]) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                [profinite_group]) THEN
    SUBGOAL_THEN `(s:E) IN group_carrier Gv` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `kernel_filter (Gv:E group) {h | h subgroup_of Gv /\ open_in topv h} /\
      lift_kernel Gv 2 (k:K ring) (rb:E->(num->K)->num->K) IN
      {h | h subgroup_of Gv /\ open_in topv h}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[KERNEL_FILTER_OPEN_SUBGROUPS] THEN
      MP_TAC(ISPECL [`Gv:E group`; `topv:E topology`; `2`; `k:K ring`;
                     `rb:E->(num->K)->num->K`; `{}:num->bool`;
                     `(\v g. ARB):num->E->(num->K)->num->K`]
        CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Gv:E group`; `topv:E topology`; `k:K ring`;
                   `rb:E->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                   `group_carrier(Gv:E group)`; `N:E->bool`; `psi:E->L`; `s:E`]
      STRICT_ORDINARY_CONDITION_COCYCLES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`Gv:E group`; `2`; `k:K ring`;
                   `rb:E->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                   rq2_conjc sKK kKK; rq2_conjc sKN kKN]
      DEFORMATION_CONDITION_TANGENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      (FIRST [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ;
              MATCH_MP_TAC LIFT_CONDITION_JOINT_CONJ;
              MATCH_MP_TAC LIFT_CONDITION_RESIDUE_FIELD_CONJ;
              MATCH_MP_TAC LIFT_CONDITION_PUSHFORWARD_CONJ] THEN
       REWRITE_TAC[ETA_AX] THEN
       CONJ_TAC THENL [RQ2_SO_AXIOM_TAC; RQ2_KERNEL_AXIOM_TAC]);
      STRIP_TAC] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `u:num->K` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o
      GEN_REWRITE_RULE I [strict_ordinary_condition] o
      check (fun th -> can (find_term ((=) `I:K->K`)) (concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
             "strict_ordinary_condition" with Failure _ -> false))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREE_MODULE_2_IN_CARRIER o
      check (fun th -> aconv (concl th)
        `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                                         {i:num | i < 2}))`)) THEN
    MP_TAC(ISPECL [`Gv:E group`; `topv:E topology`; `2`; `k:K ring`;
                   `rb:E->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_carrier(FST(trace_zero_module (k:K ring)
                          (free_module k {i:num | i < 2}))) =
      {f | f IN group_carrier(FST(hom_module k (free_module k {i | i < 2},
                                               free_module k {i | i < 2}))) /\
           module_trace k (free_module k {i | i < 2}) f = ring_0 k}`
    ASSUME_TAC THENL
     [REWRITE_TAC[trace_zero_module] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      UNDISCH_TAC
       `group_submodule (k:K ring) (Gv:E group)
          (hom_module k (free_module k {i:num | i < 2},
                         free_module k {i | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb)
          {f | f IN group_carrier(FST(hom_module k
                      (free_module k {i | i < 2},free_module k {i | i < 2}))) /\
               module_trace k (free_module k {i | i < 2}) f = ring_0 k}` THEN
      REWRITE_TAC[group_submodule] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`;
        `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`;
        `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`]
       SUBMODULE_IMP_SUBGROUP))) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(FST(trace_zero_module (k:K ring)
                                  (free_module k {i:num | i < 2}))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(hom_module (k:K ring)
                    (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_HOM_MODULE THEN
        ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE; FINITE_NUMSEG_LT];
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
  ABBREV_TAC
     `n0 = RESTRICTION
      (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
             (\v. SND(free_module k {i | i < 2})
                    (ring_sub k (ring_mul k ((u:num->K) 0) (v 1))
                                (ring_mul k (u 1) (v 0))) u)` THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `n0:(num->K)->num->K`]
      FREE_MODULE_2_LINE_NILPOTENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(n0:(num->K)->num->K) IN
      group_carrier(FST(trace_zero_module (k:K ring)
                          (free_module k {i:num | i < 2})))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier Gv
          ==> hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
                (rb:E->(num->K)->num->K) rb g n0 =
              SND(hom_module k (free_module k {i | i < 2},
                                free_module k {i | i < 2}))
                ((pl:L->K)((psi:E->L) g)) n0`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `group_inv Gv (g:E) IN group_carrier Gv` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `(pl:L->K)((psi:E->L) g)`)) (concl th) &&
        (try is_exists(rand(snd(dest_forall(concl th)))) with Failure _ ->
         false))) THEN
      DISCH_THEN(fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(g:E) IN group_carrier Gv`)) THEN
        MP_TAC(MATCH_MP th
               (ASSUME `group_inv Gv (g:E) IN group_carrier Gv`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `z':K` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I
                  [group_module] o
          check (fun th -> aconv (concl th)
            `group_module (k:K ring) (Gv:E group)
             (free_module k {i:num | i < 2})
               (rb:E->(num->K)->num->K)`)) THEN
        DISCH_THEN(fun th ->
          ASSUME_TAC(MATCH_MP th (ASSUME `(g:E) IN group_carrier Gv`)) THEN
          ASSUME_TAC(MATCH_MP th
                     (ASSUME `group_inv Gv (g:E) IN group_carrier Gv`))) THEN
        SUBGOAL_THEN
         `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
              ==> (rb:E->(num->K)->num->K) g (rb (group_inv Gv g) x) = x`
        ASSUME_TAC THENL
         [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`k:K ring`; `Gv:E group`;
                         `free_module (k:K ring) {i:num | i < 2}`;
                         `rb:E->(num->K)->num->K`] GROUP_MODULE_ACTION) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th ->
            MP_TAC(SPECL [`g:E`; `group_inv Gv (g:E)`; `x:num->K`]
                     (el 3 (CONJUNCTS th))) THEN
            MP_TAC(SPEC `x:num->K` (el 2 (CONJUNCTS th)))) THEN
          ASM_SIMP_TAC[GROUP_MUL_RINV] THEN MESON_TAC[];
          ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier l ==> (pl:L->K) x IN ring_carrier k`
        ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map] o
            check (fun th -> aconv (concl th)
                   `residue_map (l:L ring,k:K ring) pl`)) THEN
          SIMP_TAC[ring_epimorphism; ring_homomorphism; SUBSET;
                   FORALL_IN_IMAGE];
          ALL_TAC] THEN
        SUBGOAL_THEN `(pl:L->K)((psi:E->L) g) IN ring_carrier k /\
                      pl(psi(group_inv Gv g)) IN ring_carrier k`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
                                FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                                ALL_TAC] THEN
        MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `(rb:E->(num->K)->num->K) g`;
                       `(rb:E->(num->K)->num->K) (group_inv Gv g)`;
                       `ring_mul k ((pl:L->K)((psi:E->L) g)) z`;
                       `ring_mul k ((pl:L->K)((psi:E->L) (group_inv Gv g))) z'`;
                       `z:K`; `z':K`] FREE_MODULE_2_LINE_SCALARS_INVERSE) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; STRIP_TAC] THEN
        MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `n0:(num->K)->num->K`;
                       `(rb:E->(num->K)->num->K) g`;
                       `(rb:E->(num->K)->num->K) (group_inv Gv g)`;
                       `ring_mul k ((pl:L->K)((psi:E->L) g)) z`; `z':K`]
          FREE_MODULE_2_LINE_NILPOTENT_CONJUGATE) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
        REWRITE_TAC[hom_module_action] THEN DISCH_THEN SUBST1_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `ring_mul k (z:K) z' = ring_1 k` THEN
        RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `group_module (k:K ring) (Gv:E group)
        (trace_zero_module k (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2})
           (rb:E->(num->K)->num->K) rb)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [discrete_group_module] o check (fun th ->
          can (find_term (fun t -> try fst(dest_const t) = "trace_zero_module"
                                   with Failure _ -> false)) (concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) =
               "discrete_group_module" with Failure _ -> false)));
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> aconv (concl th)
        `group_module (k:K ring) (Gv:E group)
           (trace_zero_module k (free_module k {i:num | i < 2}))
           (hom_module_action Gv (free_module k {i | i < 2})
              (rb:E->(num->K)->num->K) rb)`)) THEN
    SUBGOAL_THEN
     `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) =
      SND(hom_module k (free_module k {i | i < 2},free_module k {i | i < 2}))`
    ASSUME_TAC THENL [REWRITE_TAC[trace_zero_module]; ALL_TAC] THEN
  ABBREV_TAC
     `sp = module_span (k:K ring)
             (trace_zero_module k (free_module k {i:num | i < 2}))
             {n0:(num->K)->num->K}` THEN
  SUBGOAL_THEN
     `sp = {SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              a (n0:(num->K)->num->K) | a | a IN ring_carrier k}`
    ASSUME_TAC THENL
     [EXPAND_TAC "sp" THEN
      MP_TAC(SPEC `n0:(num->K)->num->K` th_sp) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_MODULE_ACTION];
                      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule (k:K ring) (trace_zero_module k (free_module k {i:num | i < 2}))
        sp`
    ASSUME_TAC THENL
     [EXPAND_TAC "sp" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      ASM_SMT_TAC[GROUP_MODULE_ACTION];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!g x. g IN group_carrier Gv /\ x IN sp
            ==> hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
                  (rb:E->(num->K)->num->K) rb g x =
                SND(trace_zero_module k (free_module k {i | i < 2}))
                  ((pl:L->K)((psi:E->L) g)) x`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:E`; `x:(num->K)->num->K`] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `sp:((num->K)->num->K)->bool`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:K`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "trace_zero_module"
                                 with Failure _ -> false)) (lhs(concl th)) &&
        can (find_term (fun t -> try fst(dest_const t) = "hom_module"
                                 with Failure _ -> false))
                                   (rhs(concl th)))) THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`;
        `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`;
        `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`]
       MODULE_MUL_SMUL)) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC MODULE_HOM_MODULE THEN REWRITE_TAC[MODULE_FREE_MODULE];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[RING_MUL_SYM] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier l ==> (pl:L->K) x IN ring_carrier k`
        ASSUME_TAC THENL
         [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [residue_map]
            (ASSUME `residue_map (l:L ring,k:K ring) pl`))) THEN
          SIMP_TAC[ring_epimorphism; ring_homomorphism; SUBSET;
                   FORALL_IN_IMAGE];
          ALL_TAC] THEN
        SUBGOAL_THEN `(pl:L->K)((psi:E->L) g) IN ring_carrier k`
          ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
           [`k:K ring`;
            `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                        free_module k {i | i < 2}))`;
            `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                        free_module k {i | i < 2}))`]
           MODULE_MUL_SMUL)) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC MODULE_HOM_MODULE THEN REWRITE_TAC[MODULE_FREE_MODULE];
          ALL_TAC] THEN
        DISCH_THEN(fun th ->
          MP_TAC(SPECL [`a:K`; `(pl:L->K)((psi:E->L) g)`;
                        `n0:(num->K)->num->K`] th) THEN
          MP_TAC(SPECL [`(pl:L->K)((psi:E->L) g)`; `a:K`;
                        `n0:(num->K)->num->K`] th)) THEN
        ASM_SIMP_TAC[] THEN
        REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `sp:((num->K)->num->K)->bool`)) THEN
  SUBGOAL_THEN `!g. g IN group_carrier Gv
                      ==> (pl:L->K)((psi:E->L) g) IN ring_carrier k`
    ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [residue_map]
        (ASSUME `residue_map (l:L ring,k:K ring) pl`))) THEN
      REWRITE_TAC[ring_epimorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN X_GEN_TAC `g:E` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sp subgroup_of FST(trace_zero_module (k:K ring)
                           (free_module k {i:num | i < 2})) /\
      !a x. a IN ring_carrier k /\ x IN sp
            ==> SND(trace_zero_module k (free_module k {i | i < 2})) a x IN sp`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`FST(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
        `k:K ring`;
        `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
        `sp:((num->K)->num->K)->bool`] submodule)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_submodule (k:K ring) (Gv:E group)
        (trace_zero_module k (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2})
           (rb:E->(num->K)->num->K) rb) sp`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[group_submodule] THEN
      MAP_EVERY X_GEN_TAC [`g:E`; `x:(num->K)->num->K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
                    [`(pl:L->K)((psi:E->L) g)`; `x:(num->K)->num->K`] o
          check (fun th -> is_forall(concl th) &&
            (let vs,b = strip_forall(concl th) in length vs = 2 && is_imp b &&
             can (find_term ((=) `sp:((num->K)->num->K)->bool`)) b &&
             not(can (find_term
                      (fun t -> try fst(dest_const t) = "hom_module_action"
                                          with Failure _ -> false)) b)))) THEN
        ASM_SIMP_TAC[];
      ALL_TAC] THEN
  ABBREV_TAC
     `Mn = (subgroup_generated
              (FST(trace_zero_module (k:K ring)
                   (free_module k {i:num | i < 2})))
              sp,
            SND(trace_zero_module k (free_module k {i | i < 2})))` THEN
    SUBGOAL_THEN
     `discrete_group_module (k:K ring) (Gv:E group) topv Mn
        (hom_module_action Gv (free_module k {i:num | i < 2})
           (rb:E->(num->K)->num->K) rb)`
    ASSUME_TAC THENL
     [EXPAND_TAC "Mn" THEN MATCH_MP_TAC
      DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier(FST(Mn:((num->K)->num->K) group#
                    (K->((num->K)->num->K)->(num->K)->num->K))) = sp`
    ASSUME_TAC THENL
     [EXPAND_TAC "Mn" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(sp:((num->K)->num->K)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(trace_zero_module (k:K ring)
                                      (free_module k {i:num | i < 2})))` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `module_dimension (k:K ring)
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K)) = 1`
    ASSUME_TAC THENL
     [EXPAND_TAC "Mn" THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `sp:((num->K)->num->K)->bool` &&
        can (find_term (fun t -> try fst(dest_const t) = "module_span"
                                 with Failure _ -> false))
                                   (lhs(concl th)))) THEN
      MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`;
        `FST(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
        `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`]
       MODULE_DIMENSION_SPAN_SING)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [REWRITE_TAC[trace_zero_module; SUBGROUP_GENERATED] THEN
             FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
               check (fun th -> aconv (concl th)
                 `group_module (k:K ring) (Gv:E group)
                    (trace_zero_module k (free_module k {i:num | i < 2}))
                    (hom_module_action Gv (free_module k {i | i < 2})
                       (rb:E->(num->K)->num->K) rb)`))];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `SND(Mn:((num->K)->num->K) group#
         (K->((num->K)->num->K)->(num->K)->num->K)) =
      SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) /\
      FST Mn = subgroup_generated
                 (FST(trace_zero_module k (free_module k {i | i < 2}))) sp`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "Mn" THEN REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`Mn:((num->K)->num->K) group#(K->((num->K)->num->K)->(num->K)->num->K)`;
      `hom_module_action (Gv:E group) (free_module (k:K ring) {i:num | i < 2})
         (rb:E->(num->K)->num->K) rb`] o
      check (fun th -> is_forall(concl th) &&
        (let vs,_ = strip_forall(concl th) in length vs = 2 &&
           fst(dest_var(hd vs)) = "M"))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
     [`k:K ring`; `Gv:E group`; `topv:E topology`;
      `Mn:((num->K)->num->K) group#(K->((num->K)->num->K)->(num->K)->num->K)`;
      `hom_module_action (Gv:E group) (free_module (k:K ring) {i:num | i < 2})
         (rb:E->(num->K)->num->K) rb`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action (Gv:E group) (free_module (k:K ring) {i:num | i < 2})
         (rb:E->(num->K)->num->K) rb`;
      `\x:(num->K)->num->K. x`; `1`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN] THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
      STRIP_TAC] THEN
    EXISTS_TAC
     `group_image
       (FST(group_continuous_cohomology (Gv:E group) topv
              (Mn:((num->K)->num->K) group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb) 1),
        FST(group_continuous_cohomology Gv topv
              (trace_zero_module k (free_module k {i | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1))
       (group_continuous_cohomology_map Gv topv
          (trace_zero_module k (free_module k {i | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1
          (\x:(num->K)->num->K. x))` THEN
  SUBGOAL_THEN
     `module (k:K ring) (group_continuous_cohomology (Gv:E group) topv
        (Mn:((num->K)->num->K) group#(K->((num->K)->num->K)->(num->K)->num->K))
        (hom_module_action Gv (free_module k {i:num | i < 2})
           (rb:E->(num->K)->num->K) rb) 1) /\
      module k (group_continuous_cohomology Gv topv
        (trace_zero_module k (free_module k {i | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`;
        `FST(group_continuous_cohomology (Gv:E group) topv
          (Mn:((num->K)->num->K) group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`;
        `SND(group_continuous_cohomology (Gv:E group) topv
          (Mn:((num->K)->num->K) group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`;
        `FST(group_continuous_cohomology (Gv:E group) topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`;
        `SND(group_continuous_cohomology (Gv:E group) topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`]
       SUBMODULE_GROUP_IMAGE)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`;
        `FST(group_continuous_cohomology (Gv:E group) topv
          (Mn:((num->K)->num->K) group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`;
        `SND(group_continuous_cohomology (Gv:E group) topv
          (Mn:((num->K)->num->K) group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`;
        `FST(group_continuous_cohomology (Gv:E group) topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`;
        `SND(group_continuous_cohomology (Gv:E group) topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb) 1)`;
        `group_continuous_cohomology_map (Gv:E group) topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb) 1 (\x:(num->K)->num->K. x)`]
       MODULE_DIMENSION_KERNEL_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
      FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC
       `module_dimension (k:K ring)
          (group_continuous_cohomology (Gv:E group) topv
            (trace_zero_module k (free_module k {i:num | i < 2}))
            (hom_module_action Gv (free_module k {i | i < 2})
               (rb:E->(num->K)->num->K) rb) 0) = 0` THENL
       [SUBGOAL_THEN
           `!Z. Z IN group_invariants (Gv:E group)
                       (trace_zero_module (k:K ring)
                        (free_module k {i:num | i < 2}))
                       (hom_module_action Gv (free_module k {i | i < 2})
                          (rb:E->(num->K)->num->K) rb)
                ==> Z = group_id(FST(trace_zero_module k
                                     (free_module k {i | i < 2})))`
          ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`;
                             `trace_zero_module (k:K ring)
                              (free_module k {i:num | i < 2})`;
                             `hom_module_action (Gv:E group)
                              (free_module (k:K ring)
                                {i:num | i < 2}) (rb:E->(num->K)->num->K) rb`]
                GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[];
                              DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
          MP_TAC(ISPECL [`k:K ring`; `Gv:E group`;
                             `trace_zero_module (k:K ring)
                              (free_module k {i:num | i < 2})`;
                             `hom_module_action (Gv:E group)
                              (free_module (k:K ring)
                                {i:num | i < 2}) (rb:E->(num->K)->num->K) rb`]
                SUBMODULE_GROUP_INVARIANTS) THEN
              ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          ABBREV_TAC
               `iv = group_invariants (Gv:E group)
                       (trace_zero_module (k:K ring)
                        (free_module k {i:num | i < 2}))
                       (hom_module_action Gv (free_module k {i | i < 2})
                          (rb:E->(num->K)->num->K) rb)` THEN
          SUBGOAL_THEN
               `iv subgroup_of FST(trace_zero_module (k:K ring)
                                     (free_module k {i:num | i < 2})) /\
                module k (subgroup_generated
                            (FST(trace_zero_module k
                                 (free_module k {i | i < 2}))) iv,
                          SND(trace_zero_module k (free_module k {i | i < 2})))`
              STRIP_ASSUME_TAC THENL
           [CONJ_TAC THENL
             [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
                      [`k:K ring`;
                       `FST(trace_zero_module (k:K ring)
                            (free_module k {i:num | i < 2}))`;
                       `SND(trace_zero_module (k:K ring)
                            (free_module k {i:num | i < 2}))`]
                      SUBMODULE_IMP_SUBGROUP)) THEN ASM_REWRITE_TAC[];
              MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
                       [`k:K ring`;
                        `FST(trace_zero_module (k:K ring)
                             (free_module k {i:num | i < 2}))`;
                        `SND(trace_zero_module (k:K ring)
                             (free_module k {i:num | i < 2}))`]
                       MODULE_SUBMODULE)) THEN ASM_REWRITE_TAC[]];
            ALL_TAC] THEN
          SUBGOAL_THEN `FINITE(iv:((num->K)->num->K)->bool)` ASSUME_TAC THENL
               [MATCH_MP_TAC FINITE_SUBSET THEN
                EXISTS_TAC `group_carrier(FST(trace_zero_module (k:K ring)
                                                (free_module k {i:num | i
                                                                < 2})))` THEN
                ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
                ALL_TAC] THEN
              SUBGOAL_THEN
               `module (k:K ring) (group_continuous_cohomology (Gv:E group) topv
                  (trace_zero_module k (free_module k {i:num | i < 2}))
                  (hom_module_action Gv (free_module k {i | i < 2})
                     (rb:E->(num->K)->num->K) rb) 0)`
              ASSUME_TAC THENL
               [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
                ASM_REWRITE_TAC[];
                ALL_TAC] THEN
              SUBGOAL_THEN
               `group_carrier(subgroup_generated
                  (FST(trace_zero_module (k:K ring)
                       (free_module k {i:num | i < 2}))) iv) =
                iv`
              ASSUME_TAC THENL
               [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
                ASM_REWRITE_TAC[];
                ALL_TAC] THEN
          MP_TAC(ISPECL
               [`k:K ring`;
                `(subgroup_generated
                   (FST(trace_zero_module (k:K ring)
                        (free_module k {i:num | i < 2}))) iv,
                  SND(trace_zero_module (k:K ring)
                      (free_module k {i:num | i < 2})))`;
                `group_continuous_cohomology (Gv:E group) topv
                  (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
                  (hom_module_action Gv (free_module k {i | i < 2})
                     (rb:E->(num->K)->num->K) rb) 0`]
                       MODULE_DIMENSION_ISOMORPHIC) THEN
              ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM((fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) o
                check (fun th -> is_eq(concl th) &&
                  aconv (lhs(concl th))
                    `SND(trace_zero_module (k:K ring)
                         (free_module k {i:num | i < 2}))`)) THEN
              CONJ_TAC THENL
               [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN ASM_REWRITE_TAC[];
                MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
                ASM_REWRITE_TAC[FST]];
            ALL_TAC] THEN
          FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
              aconv (lhs(concl th))
                `SND(trace_zero_module (k:K ring)
                     (free_module k {i:num | i < 2}))`)) THEN
          STRIP_TAC THEN
            MP_TAC(ISPECL
               [`k:K ring`;
                `(subgroup_generated
                   (FST(trace_zero_module (k:K ring)
                        (free_module k {i:num | i < 2}))) iv,
                  SND(trace_zero_module (k:K ring)
                      (free_module k {i:num | i < 2})))`]
                CARD_MODULE_DIMENSION) THEN
            ANTS_TAC THENL
             [ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
              ASM_REWRITE_TAC[FST];
              ALL_TAC] THEN
            FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
              (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
               "module_dimension"
               with Failure _ -> false) &&
              (try fst(dest_const(fst(strip_comb(rhs(concl th))))) =
               "module_dimension"
               with Failure _ -> false))) THEN
            ASM_REWRITE_TAC[FST; EXP] THEN STRIP_TAC THEN
            MP_TAC(ISPEC `iv:((num->K)->num->K)->bool` CARD_LE_1) THEN
            ASM_REWRITE_TAC[LE_REFL] THEN
            DISCH_THEN(X_CHOOSE_TAC `a0:(num->K)->num->K`) THEN
            SUBGOAL_THEN
             `group_id(FST(trace_zero_module (k:K ring)
                           (free_module k {i:num | i < 2})))
              IN iv`
            MP_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
            UNDISCH_TAC `iv SUBSET {a0:(num->K)->num->K}` THEN SET_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:K ring`; `u:num->K`]
               FREE_MODULE_2_UNIMODULAR_COMPLEMENT) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `w:num->K` STRIP_ASSUME_TAC) THEN
          ABBREV_TAC
           `Y = RESTRICTION
            (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
                  (\v. group_mul (FST(free_module k {i | i < 2}))
                         (SND(free_module k {i | i < 2}) (ring_1 k) v)
                         (SND(free_module k {i | i < 2})
                            (ring_add k
                              (ring_mul k (ring_mul k (ring_of_num k 2)
                                           ((u:num->K) 1))
                                          (v 0))
                              (ring_mul k
                                 (ring_neg k (ring_mul k
                                              (ring_of_num k 2) (u 0)))
                                 (v 1)))
                            (w:num->K)))` THEN
          MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `w:num->K`;
                         `Y:(num->K)->num->K`]
            FREE_MODULE_2_LINE_REFLECTION) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          SUBGOAL_THEN
           `(Y:(num->K)->num->K) IN
            group_carrier(FST(trace_zero_module (k:K ring)
                                (free_module k {i:num | i < 2})))`
          ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
        SUBGOAL_THEN
           `!g. g IN group_carrier Gv
                ==> group_mul (FST(trace_zero_module (k:K ring)
                                     (free_module k {i:num | i < 2})))
                      (hom_module_action Gv (free_module k {i | i < 2})
                         (rb:E->(num->K)->num->K) rb g Y)
                      (group_inv (FST(trace_zero_module k
                                      (free_module k {i | i < 2})))
                         (Y:(num->K)->num->K)) IN sp`
          ASSUME_TAC THENL
           [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
            SUBGOAL_THEN `group_inv Gv (g:E) IN group_carrier Gv`
              ASSUME_TAC THENL
             [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
            FIRST_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
              can (find_term ((=) `(pl:L->K)((psi:E->L) g)`)) (concl th) &&
              (try is_exists(rand(snd(dest_forall(concl th)))) with Failure _ ->
               false))) THEN
            DISCH_THEN(fun th ->
              MP_TAC(MATCH_MP th (ASSUME `(g:E) IN group_carrier Gv`)) THEN
              MP_TAC(MATCH_MP th
                     (ASSUME `group_inv Gv (g:E) IN group_carrier Gv`))) THEN
            DISCH_THEN(X_CHOOSE_THEN `z':K` STRIP_ASSUME_TAC) THEN
            DISCH_THEN(X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC) THEN
            FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I
                        [group_module] o
              check (fun th -> aconv (concl th)
                `group_module (k:K ring) (Gv:E group)
                 (free_module k {i:num | i < 2})
                   (rb:E->(num->K)->num->K)`)) THEN
            DISCH_THEN(fun th ->
              ASSUME_TAC(MATCH_MP th (ASSUME `(g:E) IN group_carrier Gv`)) THEN
              ASSUME_TAC(MATCH_MP th
                         (ASSUME `group_inv Gv (g:E) IN
                                  group_carrier Gv`))) THEN
            SUBGOAL_THEN
             `!x. x IN group_carrier(FST(free_module (k:K ring)
                                         {i:num | i < 2}))
                  ==> (rb:E->(num->K)->num->K) g (rb (group_inv Gv g) x) = x`
            ASSUME_TAC THENL
             [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
              MP_TAC(ISPECL [`k:K ring`; `Gv:E group`;
                             `free_module (k:K ring) {i:num | i < 2}`;
                             `rb:E->(num->K)->num->K`] GROUP_MODULE_ACTION) THEN
              ASM_REWRITE_TAC[] THEN
              DISCH_THEN(fun th ->
                MP_TAC(SPECL [`g:E`; `group_inv Gv (g:E)`; `x:num->K`]
                         (el 3 (CONJUNCTS th))) THEN
                MP_TAC(SPEC `x:num->K` (el 2 (CONJUNCTS th)))) THEN
              ASM_SIMP_TAC[GROUP_MUL_RINV] THEN MESON_TAC[];
              ALL_TAC] THEN
            SUBGOAL_THEN `(pl:L->K)((psi:E->L) g) IN ring_carrier k /\
                          pl(psi(group_inv Gv g)) IN ring_carrier k`
            STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
            MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `(rb:E->(num->K)->num->K) g`;
                           `(rb:E->(num->K)->num->K) (group_inv Gv g)`;
                           `ring_mul k ((pl:L->K)((psi:E->L) g)) z`;
                           `ring_mul k ((pl:L->K)((psi:E->L)
                                                  (group_inv Gv g))) z'`;
                           `z:K`; `z':K`]
                             FREE_MODULE_2_LINE_SCALARS_INVERSE) THEN
            ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; STRIP_TAC] THEN
            FIRST_X_ASSUM(MP_TAC o SPECL
             [`(rb:E->(num->K)->num->K) g`;
              `(rb:E->(num->K)->num->K) (group_inv Gv g)`;
              `ring_mul k ((pl:L->K)((psi:E->L) g)) z`;
              `ring_mul k ((pl:L->K)((psi:E->L) (group_inv Gv g))) z'`;
              `z:K`; `z':K`] o check (fun th -> is_forall(concl th) &&
                (let vs,_ = strip_forall(concl th) in length vs = 6))) THEN
            ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; STRIP_TAC] THEN
            ABBREV_TAC
               `D = group_mul (FST(trace_zero_module (k:K ring)
                                     (free_module k {i:num | i < 2})))
                      (hom_module_action Gv (free_module k {i | i < 2})
                         (rb:E->(num->K)->num->K) rb g Y)
                      (group_inv (FST(trace_zero_module k
                                      (free_module k {i | i < 2})))
                         (Y:(num->K)->num->K))` THEN
              SUBGOAL_THEN
               `!x. x IN group_carrier(FST(free_module (k:K ring)
                                           {i:num | i < 2}))
                    ==> (D:(num->K)->num->K) x =
                        group_div (FST(free_module k {i | i < 2}))
                          ((rb:E->(num->K)->num->K) g
                           (Y (rb (group_inv Gv g) x))) (Y x)`
              ASSUME_TAC THENL
               [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
                REWRITE_TAC[trace_zero_module; SUBGROUP_GENERATED;
                            HOM_MODULE_INV] THEN
                MP_TAC(ISPECL [`k:K ring`;
                               `free_module (k:K ring) {i:num | i < 2}`;
                               `free_module (k:K ring) {i:num | i < 2}`]
                                 HOM_MODULE_GEN) THEN
                REWRITE_TAC[MODULE_FREE_MODULE] THEN
                DISCH_THEN(fun th ->
                           REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
                ASM_REWRITE_TAC[RESTRICTION; hom_module_action; group_div];
                ALL_TAC] THEN
              SUBGOAL_THEN
               `(D:(num->K)->num->K) IN
                group_carrier(FST(trace_zero_module (k:K ring)
                                            (free_module k {i:num | i < 2})))`
              ASSUME_TAC THENL
               [EXPAND_TAC "D" THEN MATCH_MP_TAC GROUP_MUL THEN
                ASM_SIMP_TAC[GROUP_INV];
                ALL_TAC] THEN
            SUBGOAL_THEN
               `(D:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K ring)
                   (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
              ASSUME_TAC THENL
               [UNDISCH_TAC `(D:(num->K)->num->K) IN
                             group_carrier(FST(trace_zero_module
                               (k:K ring) (free_module k
                                           {i:num | i < 2})))` THEN
                ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
                ALL_TAC] THEN
              FIRST_ASSUM(MP_TAC o SPEC `D:(num->K)->num->K` o check (fun th ->
                is_forall(concl th) &&
                (let v,b = dest_forall(concl th) in
                 fst(dest_var v) = "X" && is_imp b &&
                 can (find_term ((=) `n0:(num->K)->num->K`)) b))) THEN
              ANTS_TAC THENL
               [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
                 [ASM_SIMP_TAC[];
                  X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
                ALL_TAC] THEN
              DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
              FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
                is_eq(concl th) && rhs(concl th) =
                  `sp:((num->K)->num->K)->bool` &&
                (try fst(dest_const(rator(lhs(concl th)))) = "GSPEC"
                 with Failure _ -> false))) THEN
              REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c:K` THEN
              ASM_REWRITE_TAC[SND_TZ_RQ2];
            ALL_TAC] THEN
        ABBREV_TAC
           `dY = RESTRICTION (group_carrier (Gv:E group))
                   (\g. group_mul (FST(trace_zero_module (k:K ring)
                                         (free_module k {i:num | i < 2})))
                          (hom_module_action Gv (free_module k {i | i < 2})
                             (rb:E->(num->K)->num->K) rb g Y)
                          (group_inv (FST(trace_zero_module k
                                            (free_module k {i | i < 2})))
                             (Y:(num->K)->num->K)))` THEN
          SUBGOAL_THEN
           `dY IN principal_crossed_homomorphisms (Gv:E group)
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2})
                 (rb:E->(num->K)->num->K) rb)`
          ASSUME_TAC THENL
           [REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
            EXISTS_TAC `Y:(num->K)->num->K` THEN EXPAND_TAC "dY" THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `dY IN continuous_crossed_homomorphisms (Gv:E group) topv
              (Mn:((num->K)->num->K) group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb)`
          ASSUME_TAC THENL
           [EXPAND_TAC "Mn" THEN
            MP_TAC(ISPECL
             [`Gv:E group`; `topv:E topology`;
              `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
              `hom_module_action (Gv:E group)
               (free_module (k:K ring) {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb`;
              `sp:((num->K)->num->K)->bool`;
              `dY:E->(num->K)->num->K`]
                CONTINUOUS_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
             [MP_TAC(ISPECL
               [`k:K ring`; `Gv:E group`; `topv:E topology`;
                `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
                `hom_module_action (Gv:E group)
                 (free_module (k:K ring) {i:num | i < 2})
                   (rb:E->(num->K)->num->K) rb`]
                     PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
              ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
              UNDISCH_TAC `dY IN principal_crossed_homomorphisms (Gv:E group)
                (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
                (hom_module_action Gv (free_module k {i | i < 2})
                   (rb:E->(num->K)->num->K) rb)` THEN ASM_REWRITE_TAC[];
              X_GEN_TAC `g:E` THEN DISCH_TAC THEN EXPAND_TAC "dY" THEN
              ASM_SIMP_TAC[RESTRICTION]];
            ALL_TAC] THEN
        SUBGOAL_THEN
           `group_module (k:K ring) (Gv:E group)
              (Mn:((num->K)->num->K) group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (hom_module_action Gv (free_module k {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb)`
          ASSUME_TAC THENL
           [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [discrete_group_module] o check (fun th ->
                can (find_term ((=) `Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K)`))
                          (concl th) &&
                (try fst(dest_const(fst(strip_comb(concl th)))) =
                     "discrete_group_module" with Failure _ -> false)));
            ALL_TAC] THEN
          MP_TAC(ISPECL
           [`k:K ring`; `Gv:E group`; `topv:E topology`;
            `Mn:((num->K)->num->K) group#
                (K->((num->K)->num->K)->(num->K)->num->K)`;
            `hom_module_action (Gv:E group)
             (free_module (k:K ring) {i:num | i < 2})
               (rb:E->(num->K)->num->K) rb`;
            `dY:E->(num->K)->num->K`]
              CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          SUBGOAL_THEN
           `dY IN continuous_crossed_homomorphisms (Gv:E group) topv
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2})
                 (rb:E->(num->K)->num->K) rb)`
          ASSUME_TAC THENL
           [MP_TAC(ISPECL
             [`k:K ring`; `Gv:E group`; `topv:E topology`;
              `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
              `hom_module_action (Gv:E group)
               (free_module (k:K ring) {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb`]
                   PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET]] THEN
            DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
        MP_TAC(ISPECL
           [`k:K ring`; `Gv:E group`; `topv:E topology`;
            `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
            `hom_module_action (Gv:E group)
             (free_module (k:K ring) {i:num | i < 2})
               (rb:E->(num->K)->num->K) rb`;
            `dY:E->(num->K)->num->K`]
              CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          MP_TAC(ISPECL
           [`k:K ring`; `Gv:E group`; `topv:E topology`;
            `Mn:((num->K)->num->K) group#
                (K->((num->K)->num->K)->(num->K)->num->K)`;
            `hom_module_action (Gv:E group)
             (free_module (k:K ring) {i:num | i < 2})
               (rb:E->(num->K)->num->K) rb`; `1`]
                 GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          MP_TAC(ISPECL
           [`k:K ring`; `Gv:E group`; `topv:E topology`;
            `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
            `hom_module_action (Gv:E group)
             (free_module (k:K ring) {i:num | i < 2})
               (rb:E->(num->K)->num->K) rb`; `1`]
                 GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        SUBGOAL_THEN
           `RESTRICTION (group_tuples (Gv:E group) 1)
            (\t. (dY:E->(num->K)->num->K) (t 0))
            IN group_continuous_coboundaries Gv topv
                 (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
                 (hom_module_action Gv (free_module k {i | i < 2})
                    (rb:E->(num->K)->num->K) rb) 1`
          ASSUME_TAC THENL
           [MP_TAC(ISPECL
             [`k:K ring`; `Gv:E group`; `topv:E topology`;
              `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
              `hom_module_action (Gv:E group)
               (free_module (k:K ring) {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb`]
                   GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
            ANTS_TAC THENL
             [ASM_SMT_TAC[GROUP_MODULE_ACTION]; DISCH_THEN SUBST1_TAC] THEN
            MP_TAC(ISPECL
             [`k:K ring`; `Gv:E group`;
              `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
              `hom_module_action (Gv:E group)
               (free_module (k:K ring) {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb`;
              `RESTRICTION (group_tuples (Gv:E group) 1)
                 (\t. (dY:E->(num->K)->num->K) (t 0))`]
                   GROUP_COBOUNDARIES_1) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            MP_TAC(ISPECL
             [`k:K ring`; `Gv:E group`; `topv:E topology`;
              `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
              `hom_module_action (Gv:E group)
               (free_module (k:K ring) {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb`;
              `RESTRICTION (group_tuples (Gv:E group) 1)
                 (\t. (dY:E->(num->K)->num->K) (t 0))`]
                   GROUP_CONTINUOUS_COCYCLES_1) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ASM_SIMP_TAC[] THEN
            DISCH_THEN(K ALL_TAC) THEN
              UNDISCH_TAC `dY IN principal_crossed_homomorphisms (Gv:E group)
                  (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
                  (hom_module_action Gv (free_module k {i | i < 2})
                     (rb:E->(num->K)->num->K) rb)` THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
        ABBREV_TAC
           `kc = right_coset
                  (subgroup_generated
                    (FST(group_cochains (Gv:E group)
                          (Mn:((num->K)->num->K) group#
                              (K->((num->K)->num->K)->(num->K)->num->K)) 1))
                    (group_continuous_cocycles Gv topv Mn
                      (hom_module_action Gv
                       (free_module (k:K ring) {i:num | i < 2})
                         (rb:E->(num->K)->num->K) rb) 1))
                  (group_continuous_coboundaries Gv topv Mn
                     (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1)
                  (RESTRICTION (group_tuples Gv 1)
                   (\t. (dY:E->(num->K)->num->K) (t 0)))` THEN
          SUBGOAL_THEN
           `kc IN group_kernel
             (FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1),
              FST(group_continuous_cohomology Gv topv
                    (trace_zero_module k (free_module k {i | i < 2}))
                    (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1))
             (group_continuous_cohomology_map Gv topv
                (trace_zero_module k (free_module k {i | i < 2}))
                (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1
                (\x:(num->K)->num->K. x))`
          ASSUME_TAC THENL
           [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
             [MP_TAC(ISPECL
               [`k:K ring`; `Gv:E group`; `topv:E topology`;
                `Mn:((num->K)->num->K) group#
                    (K->((num->K)->num->K)->(num->K)->num->K)`;
                `hom_module_action (Gv:E group)
                 (free_module (k:K ring) {i:num | i < 2})
                   (rb:E->(num->K)->num->K) rb`; `1`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
              REWRITE_TAC[IN_ELIM_THM] THEN
              EXISTS_TAC `RESTRICTION (group_tuples (Gv:E group) 1)
                            (\t. (dY:E->(num->K)->num->K) (t 0))` THEN
              EXPAND_TAC "kc" THEN ASM_REWRITE_TAC[];
              EXPAND_TAC "kc" THEN
              FIRST_ASSUM(fun th -> W(fun (asl,w) ->
                let th' = try MATCH_MP th (ASSUME
                  `RESTRICTION (group_tuples (Gv:E group) 1)
                     (\t. (dY:E->(num->K)->num->K) (t 0)) IN
                   group_continuous_cocycles Gv topv
                     (Mn:((num->K)->num->K) group#
                         (K->((num->K)->num->K)->(num->K)->num->K))
                     (hom_module_action Gv
                      (free_module (k:K ring) {i:num | i < 2})
                        (rb:E->(num->K)->num->K) rb) 1`) with Failure _ ->
                          failwith "no" in
                if is_eq(concl th') && can
                  (find_term (fun t -> try fst(dest_const t) =
                      "group_continuous_cohomology_map" with Failure _ ->
                        false)) (concl th')
                then REWRITE_TAC[th'] else failwith "no")) THEN
              REWRITE_TAC[group_cochain_map] THEN
              SUBGOAL_THEN
               `RESTRICTION (group_tuples (Gv:E group) 1)
                  (\t. RESTRICTION (group_tuples Gv 1)
                         (\t. (dY:E->(num->K)->num->K) (t 0)) t) =
                RESTRICTION (group_tuples Gv 1) (\t. dY (t 0))`
              SUBST1_TAC THENL
               [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
                ALL_TAC] THEN
              ASM_SIMP_TAC[]];
            ALL_TAC] THEN
        SUBGOAL_THEN
           `~(kc = group_id(FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)))`
          ASSUME_TAC THENL
           [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
              (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_id"
               with Failure _ -> false) &&
              can (find_term ((=) `Mn:((num->K)->num->K) group#
                     (K->((num->K)->num->K)->(num->K)->num->K)`))
                       (concl th))) THEN
            FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
              rhs(concl th) = `kc:(((num->E)->(num->K)->num->K)->bool)`)) THEN
            FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC
               `RESTRICTION (group_tuples (Gv:E group) 1)
                  (\t. (dY:E->(num->K)->num->K) (t 0))` th) (ASSUME
               `RESTRICTION (group_tuples (Gv:E group) 1)
                  (\t. (dY:E->(num->K)->num->K) (t 0)) IN
                group_continuous_cocycles Gv topv
                  (Mn:((num->K)->num->K) group#
                      (K->((num->K)->num->K)->(num->K)->num->K))
                  (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
                     (rb:E->(num->K)->num->K) rb) 1`)]) o
              check (fun th -> is_forall(concl th) &&
                (let vs,b = strip_forall(concl th) in length vs = 1
                 && is_imp b &&
                 is_iff(rand b) &&
                 can (find_term ((=) `Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K)`)) b))) THEN
            MP_TAC(ISPECL
               [`k:K ring`; `Gv:E group`; `topv:E topology`;
                `Mn:((num->K)->num->K) group#
                    (K->((num->K)->num->K)->(num->K)->num->K)`;
                `hom_module_action (Gv:E group)
                 (free_module (k:K ring) {i:num | i < 2})
                   (rb:E->(num->K)->num->K) rb`]
                     GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
              ANTS_TAC THENL
               [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
                            MATCH_MP GROUP_MODULE_ACTION o
                  check (fun th -> can
                         (find_term ((=) `Mn:((num->K)->num->K) group#
                            (K->((num->K)->num->K)->(num->K)->num->K)`))
                              (concl th) &&
                    (try fst(dest_const(fst(strip_comb(concl th)))) =
                     "group_module"
                     with Failure _ -> false)));
                DISCH_THEN SUBST1_TAC] THEN
              MP_TAC(ISPECL
               [`k:K ring`; `Gv:E group`;
                `Mn:((num->K)->num->K) group#
                    (K->((num->K)->num->K)->(num->K)->num->K)`;
                `hom_module_action (Gv:E group)
                 (free_module (k:K ring) {i:num | i < 2})
                   (rb:E->(num->K)->num->K) rb`;
                `RESTRICTION (group_tuples (Gv:E group) 1)
                   (\t. (dY:E->(num->K)->num->K) (t 0))`]
                     GROUP_COBOUNDARIES_1) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
              FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check
                          (fun th -> is_eq(concl th) &&
                rhs(concl th) = `dY:E->(num->K)->num->K` &&
                can (find_term (fun t -> try fst(dest_const t) = "group_tuples"
                                         with Failure _ -> false))
                                           (lhs(concl th)))) THEN
              DISCH_THEN(MP_TAC o CONJUNCT2) THEN EXPAND_TAC "Mn" THEN
              MP_TAC(ISPECL
               [`Gv:E group`;
                `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
                `hom_module_action (Gv:E group)
                 (free_module (k:K ring) {i:num | i < 2})
                   (rb:E->(num->K)->num->K) rb`;
                `sp:((num->K)->num->K)->bool`]
                PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
              REWRITE_TAC[IN_IMAGE] THEN
              DISCH_THEN(X_CHOOSE_THEN `X0:(num->K)->num->K`
                         STRIP_ASSUME_TAC) THEN
            SUBGOAL_THEN
               `(X0:(num->K)->num->K) IN
                group_carrier(FST(trace_zero_module (k:K ring)
                                           (free_module k {i:num | i < 2})))`
              ASSUME_TAC THENL
              [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
              SUBGOAL_THEN
               `abelian_group(FST(trace_zero_module (k:K ring)
                                    (free_module k {i:num | i < 2})))`
              ASSUME_TAC THENL
               [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
                 [`k:K ring`;
                  `FST(trace_zero_module (k:K ring)
                       (free_module k {i:num | i < 2}))`;
                  `SND(trace_zero_module (k:K ring)
                       (free_module k {i:num | i < 2}))`]
                 MODULE_IMP_ABELIAN_GROUP)) THEN
                ASM_SMT_TAC[GROUP_MODULE_ACTION];
                ALL_TAC] THEN
              SUBGOAL_THEN
               `!g. g IN group_carrier (Gv:E group)
                    ==> group_div (FST(trace_zero_module (k:K ring)
                                         (free_module k {i:num | i < 2})))
                          (hom_module_action Gv (free_module k {i | i < 2})
                             (rb:E->(num->K)->num->K) rb g Y) Y =
                        group_div (FST(trace_zero_module k
                                       (free_module k {i | i < 2})))
                          (hom_module_action Gv (free_module k {i | i < 2}) rb
                           rb g X0) X0`
              ASSUME_TAC THENL
               [X_GEN_TAC `g:E` THEN DISCH_TAC THEN REWRITE_TAC[group_div] THEN
                FIRST_X_ASSUM(MP_TAC o C AP_THM `g:E` o check
                              (fun th -> is_eq(concl th) &&
                  lhs(concl th) = `dY:E->(num->K)->num->K`)) THEN
                FIRST_ASSUM(SUBST1_TAC o SYM o check
                            (fun th -> is_eq(concl th) &&
                  rhs(concl th) = `dY:E->(num->K)->num->K` &&
                  not(can (find_term
                           (fun t -> try fst(dest_const t) = "group_tuples"
                                               with Failure _ -> false))
                                                 (lhs(concl th))))) THEN
                ASM_REWRITE_TAC[RESTRICTION];
                ALL_TAC] THEN
            SUBGOAL_THEN
               `group_div (FST(trace_zero_module (k:K ring)
                               (free_module k {i:num | i < 2})))
                  (Y:(num->K)->num->K) X0 IN
                group_invariants (Gv:E group)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action Gv (free_module k {i | i < 2})
                     (rb:E->(num->K)->num->K) rb)`
              MP_TAC THENL
               [REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN
                   CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
                   X_GEN_TAC `g:E` THEN DISCH_TAC THEN
                SUBGOAL_THEN
                     `hom_module_action Gv
                      (free_module (k:K ring) {i:num | i < 2})
                        (rb:E->(num->K)->num->K) rb g (group_div
                          (FST(trace_zero_module k
                               (free_module k {i | i < 2}))) Y X0) =
                      group_div (FST(trace_zero_module k
                                     (free_module k {i | i < 2})))
                        (hom_module_action Gv
                         (free_module k {i | i < 2}) rb rb g Y)
                        (hom_module_action Gv (free_module k {i | i < 2})
                         rb rb g X0)`
                    SUBST1_TAC THENL
                     [REWRITE_TAC[group_div] THEN ASM_SIMP_TAC[GROUP_INV];
                      ALL_TAC] THEN
                SUBGOAL_THEN
                     `hom_module_action Gv
                      (free_module (k:K ring) {i:num | i < 2})
                        (rb:E->(num->K)->num->K) rb g (Y:(num->K)->num->K) IN
                      group_carrier(FST(trace_zero_module k
                                        (free_module k {i | i < 2}))) /\
                      hom_module_action Gv (free_module k {i | i < 2})
                        rb rb g X0 IN
                      group_carrier(FST(trace_zero_module k
                                        (free_module k {i | i < 2})))`
                    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                  MP_TAC(ISPECL
                     [`FST(trace_zero_module (k:K ring)
                           (free_module k {i:num | i < 2}))`;
                      `hom_module_action Gv
                       (free_module (k:K ring) {i:num | i < 2})
                         (rb:E->(num->K)->num->K) rb g (Y:(num->K)->num->K)`;
                      `hom_module_action Gv
                       (free_module (k:K ring) {i:num | i < 2})
                         (rb:E->(num->K)->num->K) rb g (X0:(num->K)->num->K)`;
                      `Y:(num->K)->num->K`; `X0:(num->K)->num->K`]
                        ABELIAN_GROUP_DIV_EQ_DIV) THEN
                  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
                  FIRST_X_ASSUM(MP_TAC o C MP
                                (ASSUME `(g:E) IN group_carrier Gv`) o
                    SPEC `g:E` o check (fun th -> is_forall(concl th) &&
                      can (find_term ((=) `X0:(num->K)->num->K`)) (concl th) &&
                      can (find_term (fun t -> try
                                      fst(dest_const t) = "group_div"
                                               with Failure _ -> false))
                                                 (concl th))) THEN
                  MP_TAC(ISPECL
                     [`FST(trace_zero_module (k:K ring)
                           (free_module k {i:num | i < 2}))`;
                      `hom_module_action Gv
                       (free_module (k:K ring) {i:num | i < 2})
                         (rb:E->(num->K)->num->K) rb g (Y:(num->K)->num->K)`;
                      `Y:(num->K)->num->K`;
                      `hom_module_action Gv
                       (free_module (k:K ring) {i:num | i < 2})
                         (rb:E->(num->K)->num->K) rb g (X0:(num->K)->num->K)`;
                      `X0:(num->K)->num->K`] ABELIAN_GROUP_DIV_EQ_DIV) THEN
                  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
                  DISCH_THEN SUBST1_TAC THEN
                  ASM_SMT_TAC[abelian_group];
                ALL_TAC] THEN
              FIRST_X_ASSUM((fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) o
                            check (fun th ->
                  is_forall(concl th) &&
                  (let v,b = dest_forall(concl th) in
                   fst(dest_var v) = "Z"))) THEN
                ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN DISCH_THEN SUBST_ALL_TAC THEN
                UNDISCH_TAC `(X0:(num->K)->num->K) IN sp` THEN
                FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
                  is_eq(concl th) && rhs(concl th) =
                    `sp:((num->K)->num->K)->bool` &&
                  (try fst(dest_const(rator(lhs(concl th)))) = "GSPEC"
                   with Failure _ -> false))) THEN
                REWRITE_TAC[IN_ELIM_THM; SND_TZ_RQ2] THEN
                DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
                UNDISCH_TAC `(X0:(num->K)->num->K) u = u` THEN
                ASM_REWRITE_TAC[] THEN
                MP_TAC(ISPECL [`k:K ring`;
                               `free_module (k:K ring) {i:num | i < 2}`;
                               `free_module (k:K ring) {i:num | i < 2}`]
                                 HOM_MODULE_GEN) THEN
                REWRITE_TAC[MODULE_FREE_MODULE] THEN
                DISCH_THEN(fun th ->
                           REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
                ASM_REWRITE_TAC[RESTRICTION] THEN
                REWRITE_TAC[CONJUNCT1(CONJUNCT2 FREE_MODULE_OPERATIONS)] THEN
                DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN
                           MP_TAC(AP_THM th `1`)) THEN
                REWRITE_TAC[FREE_MODULE_2_OPERATIONS; RESTRICTION;
                            IN_ELIM_THM; ARITH] THEN
                ASM_SIMP_TAC[RING_MUL_RZERO] THEN REPEAT DISCH_TAC THEN
                FIRST_X_ASSUM(DISJ_CASES_TAC o check
                              (fun th -> is_disj(concl th) &&
                  can (find_term ((=) `ring_unit:K ring->K->bool`))
                    (concl th))) THEN
                ASM_SMT_TAC[RING_UNIT_0; TRIVIAL_RING_10];
            ALL_TAC] THEN
        ABBREV_TAC
           `ker = group_kernel
             (FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1),
              FST(group_continuous_cohomology Gv topv
                    (trace_zero_module k (free_module k {i | i < 2}))
                    (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1))
             (group_continuous_cohomology_map Gv topv
                (trace_zero_module k (free_module k {i | i < 2}))
                (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1
                (\x:(num->K)->num->K. x))` THEN
          SUBGOAL_THEN
           `ker subgroup_of FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)`
          ASSUME_TAC THENL
           [EXPAND_TAC "ker" THEN MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
            FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [MODULE_HOMOMORPHISM_GEN] o check (fun th ->
                (try fst(dest_const(fst(strip_comb(concl th)))) =
                 "module_homomorphism"
                 with Failure _ -> false) &&
                can (find_term (fun t -> try fst(dest_const t) =
                      "group_continuous_cohomology_map" with Failure
                        _ -> false))
                  (concl th)));
            ALL_TAC] THEN
          SUBGOAL_THEN
           `~(module_dimension (k:K ring)
               (subgroup_generated
                 (FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv (free_module k {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)) ker,
                SND(group_continuous_cohomology Gv topv Mn
                    (hom_module_action Gv (free_module k {i | i < 2}) rb
                     rb) 1)) = 0)`
          ASSUME_TAC THENL
           [DISCH_TAC THEN
            MP_TAC(ISPECL
             [`k:K ring`;
              `(subgroup_generated
                 (FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)) ker,
                SND(group_continuous_cohomology Gv topv Mn
                    (hom_module_action Gv (free_module k {i | i < 2})
                     rb rb) 1))`]
              CARD_MODULE_DIMENSION) THEN
            ANTS_TAC THENL
             [ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
               [`k:K ring`;
                `FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)`;
                `SND(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)`] MODULE_SUBMODULE)) THEN
              ASM_REWRITE_TAC[] THEN EXPAND_TAC "ker" THEN
              MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
               [`k:K ring`;
                `FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)`;
                `SND(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)`;
                `FST(group_continuous_cohomology (Gv:E group) topv
                    (trace_zero_module (k:K ring)
                     (free_module k {i:num | i < 2}))
                    (hom_module_action Gv (free_module k {i | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)`;
                `SND(group_continuous_cohomology (Gv:E group) topv
                    (trace_zero_module (k:K ring)
                     (free_module k {i:num | i < 2}))
                    (hom_module_action Gv (free_module k {i | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)`;
                `group_continuous_cohomology_map (Gv:E group) topv
                    (trace_zero_module (k:K ring)
                     (free_module k {i:num | i < 2}))
                    (hom_module_action Gv (free_module k {i | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1 (\x:(num->K)->num->K. x)`]
                SUBMODULE_GROUP_KERNEL)) THEN
              ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FST; EXP] THEN
            STRIP_TAC THEN
            MP_TAC(ISPEC `ker:(((num->E)->(num->K)->num->K)->bool)->bool`
                   CARD_LE_1) THEN
            ASM_REWRITE_TAC[LE_REFL] THEN
            DISCH_THEN(X_CHOOSE_TAC
                       `a1:((num->E)->(num->K)->num->K)->bool`) THEN
            SUBGOAL_THEN
             `group_id(FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)) IN ker`
            MP_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
            UNDISCH_TAC `(kc:((num->E)->(num->K)->num->K)->bool) IN ker` THEN
            UNDISCH_TAC `ker SUBSET
                         {a1:((num->E)->(num->K)->num->K)->bool}` THEN
            UNDISCH_TAC
             `~((kc:((num->E)->(num->K)->num->K)->bool) =
                group_id(FST(group_continuous_cohomology (Gv:E group) topv
                    (Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (hom_module_action Gv
                     (free_module (k:K ring) {i:num | i < 2})
                       (rb:E->(num->K)->num->K) rb) 1)))` THEN
            SET_TAC[];
            ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
            is_comb(lhs(concl th)) && is_comb(rator(lhs(concl th))) &&
            (try fst(dest_const(rator(rator(lhs(concl th))))) = "+"
             with Failure _ -> false))) THEN
          UNDISCH_TAC
           `module_dimension (k:K ring)
              (group_continuous_cohomology (Gv:E group) topv
                (Mn:((num->K)->num->K) group#
                    (K->((num->K)->num->K)->(num->K)->num->K))
                (hom_module_action Gv (free_module k {i:num | i < 2})
                   (rb:E->(num->K)->num->K) rb) 1) <= 2` THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
            can (find_term ((=)
                            `ker:(((num->E)->(num->K)->num->K)->bool)->bool`))
              (concl th))) THEN
          EXPAND_TAC "ker" THEN ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SYM o check (fun th -> is_eq(concl th) &&
          (try fst(dest_const(fst(strip_comb(rhs(concl th))))) =
           "module_dimension"
           with Failure _ -> false) &&
          is_comb(lhs(concl th)) && is_comb(rator(lhs(concl th))) &&
          (try fst(dest_const(rator(rator(lhs(concl th))))) = "+"
           with Failure _ -> false))) THEN
        UNDISCH_TAC
         `module_dimension (k:K ring)
            (group_continuous_cohomology (Gv:E group) topv
              (Mn:((num->K)->num->K) group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (hom_module_action Gv (free_module k {i:num | i < 2})
                 (rb:E->(num->K)->num->K) rb) 1) <= 2` THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
          (try fst(dest_const(fst(strip_comb(lhs(rand(concl th)))))) =
               "module_dimension" with Failure _ -> false))) THEN
        ARITH_TAC];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `c:E->(num->K)->num->K` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(c:E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
          (hom_module k (free_module (k:K ring) {i:num | i < 2},
                         free_module k {i | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb)`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          let c = concl th in
          is_comb c && is_comb(rator c) &&
          (try fst(dest_const(rator(rator c))) = "SUBSET" with Failure
           _ -> false) &&
          can (find_term (fun t -> try fst(dest_const t) =
                "continuous_crossed_homomorphisms" with Failure _ ->
                  false)) (rand c) &&
          can (find_term (fun t -> try fst(dest_const t) = "kernel_condition"
                with Failure _ -> false)) (lhand c))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(c:E->(num->K)->num->K) IN condition_cocycles Gv 2 (k:K ring)
          (rb:E->(num->K)->num->K) (pl:L->K)
          (strict_ordinary_condition (group_carrier Gv) N (psi:E->L))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(c:E->(num->K)->num->K) IN condition_cocycles Gv 2 (k:K ring)
            (rb:E->(num->K)->num->K) (pl:L->K)
            (\(x:(K#K)ring#(L->K#K)#(K#K->K)) (rho:E->(num->K#K)->num->K#K).
               strict_ordinary_condition (group_carrier Gv) N
                 (psi:E->L) x rho /\
               kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                 x rho)` THEN
        REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN SIMP_TAC[ETA_AX];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`Gv:E group`; `k:K ring`;
                   `rb:E->(num->K)->num->K`; `l:L ring`;
                     `pl:L->K`; `group_carrier(Gv:E group)`; `N:E->bool`;
                     `psi:E->L`; `u:num->K`; `s:E`; `c:E->(num->K)->num->K`]
        STRICT_ORDINARY_CONDITION_TANGENT_LINE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o EQ_MP th o check (fun t ->
        aconv (concl t) (lhand(concl th))))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `X:(num->K)->num->K` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
       `RESTRICTION (group_carrier (Gv:E group))
          (\g. group_mul (FST(hom_module (k:K ring)
                              (free_module k {i:num | i < 2},
                                                   free_module k {i | i < 2})))
                 (hom_module_action Gv (free_module k {i | i < 2})
                    (rb:E->(num->K)->num->K) rb g X)
                 (group_inv (FST(hom_module k (free_module k {i | i < 2},
                                              free_module k {i | i < 2})))
                    (X:(num->K)->num->K))) IN
        principal_crossed_homomorphisms Gv
          (trace_zero_module k (free_module k {i | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2}) rb rb)`
      MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
        EXISTS_TAC `X:(num->K)->num->K` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `X0:(num->K)->num->K`
        (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      ABBREV_TAC
       `dX0 = RESTRICTION (group_carrier (Gv:E group))
               (\g. group_mul (FST(trace_zero_module (k:K ring)
                                     (free_module k {i:num | i < 2})))
                      (hom_module_action Gv (free_module k {i | i < 2})
                         (rb:E->(num->K)->num->K) rb g X0)
                      (group_inv (FST(trace_zero_module k
                                        (free_module k {i | i < 2})))
                         (X0:(num->K)->num->K)))` THEN
      SUBGOAL_THEN
       `dX0 IN principal_crossed_homomorphisms (Gv:E group)
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb)`
      ASSUME_TAC THENL
       [REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
        EXISTS_TAC `X0:(num->K)->num->K` THEN EXPAND_TAC "dX0" THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `(c:E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb) /\
        dX0 IN continuous_crossed_homomorphisms Gv topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MP_TAC(ISPECL
           [`k:K ring`; `Gv:E group`; `topv:E topology`;
            `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
            `hom_module_action (Gv:E group)
             (free_module (k:K ring) {i:num | i < 2})
               (rb:E->(num->K)->num->K) rb`]
            PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET]] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `!g. g IN group_carrier (Gv:E group)
            ==> (c:E->(num->K)->num->K) g IN
                group_carrier(FST(trace_zero_module (k:K ring)
                                    (free_module k {i:num | i < 2}))) /\
                dX0 g IN group_carrier(FST(trace_zero_module k
                                    (free_module k {i | i < 2})))`
      ASSUME_TAC THENL
       [MP_TAC(ASSUME `(c:E->(num->K)->num->K) IN
              continuous_crossed_homomorphisms Gv topv
               (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
               (hom_module_action Gv (free_module k {i | i < 2})
                  (rb:E->(num->K)->num->K) rb)`) THEN
        MP_TAC(ASSUME `dX0 IN
              continuous_crossed_homomorphisms (Gv:E group) topv
               (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
               (hom_module_action Gv (free_module k {i | i < 2})
                  (rb:E->(num->K)->num->K) rb)`) THEN
        REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                    IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `!g. g IN group_carrier Gv
            ==> group_mul (FST(trace_zero_module (k:K ring)
                                 (free_module k {i:num | i < 2})))
                  ((c:E->(num->K)->num->K) g) (dX0 g) IN sp`
      ASSUME_TAC THENL
       [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
        SUBGOAL_THEN `group_inv Gv (g:E) IN group_carrier Gv` ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `(pl:L->K)((psi:E->L) g)`)) (concl th) &&
          not(can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th)) &&
          (try is_exists(rand(snd(dest_forall(concl th)))) with Failure _ ->
           false))) THEN
        DISCH_THEN(fun th ->
          MP_TAC(MATCH_MP th (ASSUME `(g:E) IN group_carrier Gv`)) THEN
          MP_TAC(MATCH_MP th
                 (ASSUME `group_inv Gv (g:E) IN group_carrier Gv`))) THEN
        DISCH_THEN(X_CHOOSE_THEN `z':K` STRIP_ASSUME_TAC) THEN
        DISCH_THEN(X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC) THEN
        FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I
                    [group_module] o
          check (fun th -> aconv (concl th)
            `group_module (k:K ring) (Gv:E group)
             (free_module k {i:num | i < 2})
               (rb:E->(num->K)->num->K)`)) THEN
        DISCH_THEN(fun th ->
          ASSUME_TAC(MATCH_MP th (ASSUME `(g:E) IN group_carrier Gv`)) THEN
          ASSUME_TAC(MATCH_MP th
                     (ASSUME `group_inv Gv (g:E) IN group_carrier Gv`))) THEN
        SUBGOAL_THEN
         `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
              ==> (rb:E->(num->K)->num->K) g (rb (group_inv Gv g) x) = x`
        ASSUME_TAC THENL
         [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`k:K ring`; `Gv:E group`;
                         `free_module (k:K ring) {i:num | i < 2}`;
                         `rb:E->(num->K)->num->K`] GROUP_MODULE_ACTION) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th ->
            MP_TAC(SPECL [`g:E`; `group_inv Gv (g:E)`; `x:num->K`]
                     (el 3 (CONJUNCTS th))) THEN
            MP_TAC(SPEC `x:num->K` (el 2 (CONJUNCTS th)))) THEN
          ASM_SIMP_TAC[GROUP_MUL_RINV] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(pl:L->K)((psi:E->L) g) IN ring_carrier k /\
                      pl(psi(group_inv Gv g)) IN ring_carrier k`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `(rb:E->(num->K)->num->K) g`;
                       `(rb:E->(num->K)->num->K) (group_inv Gv g)`;
                       `ring_mul k ((pl:L->K)((psi:E->L) g)) z`;
                       `ring_mul k ((pl:L->K)((psi:E->L) (group_inv Gv g))) z'`;
                       `z:K`; `z':K`] FREE_MODULE_2_LINE_SCALARS_INVERSE) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; STRIP_TAC] THEN
        SUBGOAL_THEN
         `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
              ==> (rb:E->(num->K)->num->K) (group_inv Gv g) (rb g x) = x`
        ASSUME_TAC THENL
         [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`k:K ring`; `Gv:E group`;
                         `free_module (k:K ring) {i:num | i < 2}`;
                         `rb:E->(num->K)->num->K`] GROUP_MODULE_ACTION) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th ->
            MP_TAC(SPECL [`group_inv Gv (g:E)`; `g:E`; `x:num->K`]
                     (el 3 (CONJUNCTS th))) THEN
            MP_TAC(SPEC `x:num->K` (el 2 (CONJUNCTS th)))) THEN
          ASM_SIMP_TAC[GROUP_MUL_LINV] THEN MESON_TAC[];
          ALL_TAC] THEN
        ABBREV_TAC
         `C = group_mul (FST(trace_zero_module (k:K ring)
                               (free_module k {i:num | i < 2})))
                ((c:E->(num->K)->num->K) g) (dX0 g)` THEN
        SUBGOAL_THEN
         `(C:(num->K)->num->K) IN group_carrier(FST(trace_zero_module (k:K ring)
                                    (free_module k {i:num | i < 2})))`
        ASSUME_TAC THENL
         [EXPAND_TAC "C" THEN MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
           `(C:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K ring)
               (free_module k {i:num | i < 2},free_module k {i | i < 2}))) /\
            module_trace k (free_module k {i | i < 2}) C = ring_0 k`
          STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC `(C:(num->K)->num->K) IN
                         group_carrier(FST(trace_zero_module
                           (k:K ring) (free_module k {i:num | i < 2})))` THEN
            ASM_REWRITE_TAC[IN_ELIM_THM];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `module_homomorphism k (free_module (k:K ring) {i:num | i < 2},
                                   free_module k {i | i < 2})
                                     (C:(num->K)->num->K)`
          ASSUME_TAC THENL
           [UNDISCH_TAC `(C:(num->K)->num->K) IN group_carrier(FST(hom_module k
               (free_module (k:K ring) {i:num | i < 2},free_module k
                {i | i < 2})))` THEN
            MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                           `free_module (k:K ring) {i:num | i < 2}`]
                             HOM_MODULE_GEN) THEN
            REWRITE_TAC[MODULE_FREE_MODULE] THEN
            DISCH_THEN(fun th ->
                       REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
            SIMP_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!w. w IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
                ==> (C:(num->K)->num->K) w =
                    group_mul (FST(free_module k {i | i < 2}))
                      ((c:E->(num->K)->num->K) g w)
                      (group_mul (FST(free_module k {i | i < 2}))
                         ((rb:E->(num->K)->num->K) g
                          (X (rb (group_inv Gv g) w)))
                         (group_inv (FST(free_module k {i | i < 2}))
                            ((X:(num->K)->num->K) w)))`
          ASSUME_TAC THENL
           [X_GEN_TAC `w:num->K` THEN DISCH_TAC THEN EXPAND_TAC "C" THEN
            FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
              lhs(concl th) = `dX0:E->(num->K)->num->K`)) THEN
            REWRITE_TAC[trace_zero_module; SUBGROUP_GENERATED;
                        HOM_MODULE_INV] THEN
            MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                           `free_module (k:K ring) {i:num | i < 2}`]
                             HOM_MODULE_GEN) THEN
            REWRITE_TAC[MODULE_FREE_MODULE] THEN
            DISCH_THEN(fun th ->
                       REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
            ASM_REWRITE_TAC[RESTRICTION; hom_module_action];
            ALL_TAC] THEN
        FIRST_ASSUM(X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC o C MP (ASSUME
            `(g:E) IN group_carrier Gv`) o SPEC `g:E` o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th) &&
            can (find_term ((=) `X:(num->K)->num->K`)) (concl th) &&
            (let v,b = dest_forall(concl th) in fst(dest_var v) = "g" &&
             is_imp b && is_exists(rand b)))) THEN
          SUBGOAL_THEN
           `(C:(num->K)->num->K) ((rb:E->(num->K)->num->K) g u) =
            SND(free_module (k:K ring) {i:num | i < 2})
              (ring_mul k ((pl:L->K)((psi:E->L) g)) y) u /\
            !v. v IN group_carrier(FST(free_module k {i | i < 2}))
                ==> ?a. a IN ring_carrier k /\
                        C(rb g v) =
                        group_mul (FST(free_module k {i | i < 2}))
                          (SND(free_module k {i | i < 2}) y v)
                          (SND(free_module k {i | i < 2}) a u)`
          STRIP_ASSUME_TAC THENL
           [SUBGOAL_THEN
             `!v. v IN group_carrier(FST(free_module (k:K ring)
                                         {i:num | i < 2}))
                  ==> (C:(num->K)->num->K) ((rb:E->(num->K)->num->K) g v) =
                      group_mul (FST(free_module k {i | i < 2}))
                        ((c:E->(num->K)->num->K) g (rb g v))
                        (group_div (FST(free_module k {i | i < 2}))
                           (rb g ((X:(num->K)->num->K) v)) (X (rb g v)))`
            ASSUME_TAC THENL
             [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
              SUBGOAL_THEN `(rb:E->(num->K)->num->K) g v IN
                            group_carrier(FST(free_module (k:K ring)
                                              {i:num | i < 2}))`
              ASSUME_TAC THENL
               [FIRST_ASSUM(MATCH_MP_TAC o
                            MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
                  check (fun th -> rand(concl th) =
                         `(rb:E->(num->K)->num->K) g`)) THEN
                ASM_REWRITE_TAC[];
                ALL_TAC] THEN
              ASM_SIMP_TAC[group_div];
              ALL_TAC] THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
        MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `(rb:E->(num->K)->num->K) g`;
                         `(rb:E->(num->K)->num->K) (group_inv Gv g)`;
                         `C:(num->K)->num->K`; `(pl:L->K)((psi:E->L) g)`; `z:K`;
                         `ring_mul k ((pl:L->K)((psi:E->L)
                                                (group_inv Gv g))) z'`;
                         `z':K`; `y:K`]
                           FREE_MODULE_2_TANGENT_SHAPE_NILPOTENT) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; STRIP_TAC] THEN
          FIRST_ASSUM(MP_TAC o SPEC `C:(num->K)->num->K` o check (fun th ->
            is_forall(concl th) &&
            (let v,b = dest_forall(concl th) in
             fst(dest_var v) = "X" && is_imp b &&
             can (find_term ((=) `n0:(num->K)->num->K`)) b))) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `c0:K` STRIP_ASSUME_TAC) THEN
          FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `sp:((num->K)->num->K)->bool` &&
            (try fst(dest_const(rator(lhs(concl th)))) = "GSPEC"
             with Failure _ -> false))) THEN
          REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c0:K` THEN
          ASM_REWRITE_TAC[SND_TZ_RQ2];
        ALL_TAC] THEN
    ABBREV_TAC
       `c' = group_mul (FST(product_module (group_carrier (Gv:E group))
                 (\g. trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2}))))
               (c:E->(num->K)->num->K) dX0` THEN
    SUBGOAL_THEN
       `!g. g IN group_carrier (Gv:E group)
            ==> (c':E->(num->K)->num->K) g =
                group_mul (FST(trace_zero_module (k:K ring)
                                 (free_module k {i:num | i < 2})))
                  ((c:E->(num->K)->num->K) g) (dX0 g)`
      ASSUME_TAC THENL
       [X_GEN_TAC `g:E` THEN DISCH_TAC THEN EXPAND_TAC "c'" THEN
        REWRITE_TAC[product_module; PRODUCT_GROUP] THEN
        ASM_REWRITE_TAC[RESTRICTION];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `(c':E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`k:K ring`; `Gv:E group`; `topv:E topology`;
          `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
          `hom_module_action (Gv:E group)
           (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb`]
          SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
         [`k:K ring`;
          `FST(product_module (group_carrier (Gv:E group))
                 (\g. trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2})))`;
          `SND(product_module (group_carrier (Gv:E group))
                 (\g. trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2})))`;
          `continuous_crossed_homomorphisms (Gv:E group) topv
             (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
             (hom_module_action Gv (free_module k {i | i < 2})
                (rb:E->(num->K)->num->K) rb)`] SUBMODULE_IMP_SUBGROUP))) THEN
        REWRITE_TAC[subgroup_of] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        EXPAND_TAC "c'" THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
    SUBGOAL_THEN
       `(c':E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
          (Mn:((num->K)->num->K) group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb)`
      ASSUME_TAC THENL
       [EXPAND_TAC "Mn" THEN
        MP_TAC(ISPECL
         [`Gv:E group`; `topv:E topology`;
          `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
          `hom_module_action (Gv:E group)
           (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb`;
          `sp:((num->K)->num->K)->bool`;
          `c':E->(num->K)->num->K`]
            CONTINUOUS_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `g:E` THEN DISCH_TAC THEN
        FIRST_ASSUM((fun th ->
                     REWRITE_TAC[MATCH_MP th
                                 (ASSUME `(g:E) IN group_carrier Gv`)]) o
          check (fun th -> is_forall(concl th) &&
            (let v,b = dest_forall(concl th) in fst(dest_var v) = "g"
             && is_imp b &&
             is_eq(rand b) &&
             lhs(rand b) = `(c':E->(num->K)->num->K) g`))) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    MP_TAC(ISPECL
       [`k:K ring`; `Gv:E group`; `topv:E topology`;
        `Mn:((num->K)->num->K) group#(K->((num->K)->num->K)->(num->K)->num->K)`;
        `hom_module_action (Gv:E group) (free_module (k:K ring) {i:num | i < 2})
           (rb:E->(num->K)->num->K) rb`;
        `c':E->(num->K)->num->K`]
          CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [discrete_group_module] o check (fun th ->
                can (find_term ((=) `Mn:((num->K)->num->K) group#
                        (K->((num->K)->num->K)->(num->K)->num->K)`))
                          (concl th) &&
                (try fst(dest_const(fst(strip_comb(concl th)))) =
                     "discrete_group_module" with Failure _ -> false)));
        STRIP_TAC] THEN
    MAP_EVERY (fun t ->
        MP_TAC(ISPECL
         [`k:K ring`; `Gv:E group`; `topv:E topology`;
          `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
          `hom_module_action (Gv:E group)
           (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb`; t]
               CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
       [`c:E->(num->K)->num->K`; `c':E->(num->K)->num->K`] THEN
    SUBGOAL_THEN
       `abelian_group(FST(product_module (group_carrier (Gv:E group))
          (\g. trace_zero_module (k:K ring)
           (free_module k {i:num | i < 2})))) /\
        (c:E->(num->K)->num->K) IN group_carrier(FST(product_module
          (group_carrier Gv)
            (\g. trace_zero_module k (free_module k {i | i < 2})))) /\
        (c':E->(num->K)->num->K) IN group_carrier(FST(product_module
          (group_carrier Gv)
            (\g. trace_zero_module k (free_module k {i | i < 2})))) /\
        dX0 IN group_carrier(FST(product_module
          (group_carrier Gv)
            (\g. trace_zero_module k (free_module k {i | i < 2}))))`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`k:K ring`; `Gv:E group`; `topv:E topology`;
          `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
          `hom_module_action (Gv:E group)
           (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb`]
          SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
         [`k:K ring`;
          `FST(product_module (group_carrier (Gv:E group))
                 (\g. trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2})))`;
          `SND(product_module (group_carrier (Gv:E group))
                 (\g. trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2})))`;
          `continuous_crossed_homomorphisms (Gv:E group) topv
             (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
             (hom_module_action Gv (free_module k {i | i < 2})
                (rb:E->(num->K)->num->K) rb)`] SUBMODULE_IMP_SUBGROUP))) THEN
        DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN
                                 FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`k:K ring`;
          `FST(product_module (group_carrier (Gv:E group))
                 (\g. trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2})))`;
          `SND(product_module (group_carrier (Gv:E group))
                 (\g. trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2})))`]
          MODULE_IMP_ABELIAN_GROUP)) THEN
        MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
        ASM_SMT_TAC[GROUP_MODULE_ACTION];
        ALL_TAC] THEN
    REWRITE_TAC[group_image; IN_IMAGE] THEN
      EXISTS_TAC
       `right_coset
         (subgroup_generated
           (FST(group_cochains (Gv:E group)
                 (Mn:((num->K)->num->K) group#
                     (K->((num->K)->num->K)->(num->K)->num->K)) 1))
           (group_continuous_cocycles Gv topv Mn
             (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
                (rb:E->(num->K)->num->K) rb) 1))
         (group_continuous_coboundaries Gv topv Mn
            (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1)
         (RESTRICTION (group_tuples Gv 1)
          (\t. (c':E->(num->K)->num->K) (t 0)))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
          `RESTRICTION (group_tuples (Gv:E group) 1)
             (\t. (c':E->(num->K)->num->K) (t 0)) IN
           group_continuous_cocycles Gv topv
             (Mn:((num->K)->num->K) group#
                 (K->((num->K)->num->K)->(num->K)->num->K))
             (hom_module_action Gv (free_module (k:K ring) {i:num | i < 2})
                (rb:E->(num->K)->num->K) rb) 1`)]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> try fst(dest_const t) =
                  "group_continuous_cohomology_map" with Failure _ -> false))
              (concl th))) THEN
        REWRITE_TAC[group_cochain_map] THEN
        SUBGOAL_THEN
         `RESTRICTION (group_tuples (Gv:E group) 1)
            (\t. RESTRICTION (group_tuples Gv 1)
                   (\t. (c':E->(num->K)->num->K) (t 0)) t) =
          RESTRICTION (group_tuples Gv 1) (\t. c' (t 0))`
        SUBST1_TAC THENL
         [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
          ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`k:K ring`; `Gv:E group`; `topv:E topology`;
          `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
          `hom_module_action (Gv:E group)
           (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb`;
          `RESTRICTION (group_tuples (Gv:E group) 1)
             (\t. (c':E->(num->K)->num->K) (t 0))`;
          `RESTRICTION (group_tuples (Gv:E group) 1)
             (\t. (c:E->(num->K)->num->K) (t 0))`]
          GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MAP_EVERY (fun t -> FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o
          check (fun th -> is_eq(concl th) && rhs(concl th) = t &&
            can (find_term (fun t -> try fst(dest_const t) = "group_tuples"
                                     with Failure _ -> false))
                                       (lhs(concl th)))))
         [`c':E->(num->K)->num->K`; `c:E->(num->K)->num->K`] THEN
        SUBGOAL_THEN
         `group_div (FST(product_module (group_carrier (Gv:E group))
            (\g. trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))))
            (c':E->(num->K)->num->K) c = dX0`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL
           [`FST(product_module (group_carrier (Gv:E group))
              (\g. trace_zero_module (k:K ring)
               (free_module k {i:num | i < 2})))`;
            `c':E->(num->K)->num->K`; `c:E->(num->K)->num->K`;
            `dX0:E->(num->K)->num->K`] ABELIAN_GROUP_DIV_EQ) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        MP_TAC(ISPECL
         [`k:K ring`; `Gv:E group`; `topv:E topology`;
          `Mn:((num->K)->num->K) group#
              (K->((num->K)->num->K)->(num->K)->num->K)`;
          `hom_module_action (Gv:E group)
           (free_module (k:K ring) {i:num | i < 2})
             (rb:E->(num->K)->num->K) rb`; `1`]
          CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `RESTRICTION (group_tuples (Gv:E group) 1)
                      (\t. (c':E->(num->K)->num->K) (t 0))` THEN
        ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* At an actual place of Q-bar over an odd prime p: the hypotheses of        *)
(* STRICT_ORDINARY_LOCAL_CONDITION other than those on rb and psi, for D_V,  *)
(* its subspace Krull topology and the inertia group, from earlier           *)
(* theorems. The cyclotomic hypothesis on psi (pl o psi is the mod p         *)
(* cyclotomic character on D_V) belongs to the strictly ordinary datum.      *)
(* ------------------------------------------------------------------------- *)

let STRICT_ORDINARY_LOCAL_HYPOTHESES_QBAR = prove
 (`!(qb:A ring) p v m (k:K ring) (l:L ring) (pl:L->K) (psi:(A->A)->L).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ODD p /\
        valuation_subring qb v /\ maximal_ideal (subring_generated qb v) m /\
        (!n. ring_of_int qb n IN m <=> &p divides n) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        (!g. g IN group_carrier
                    (decomposition_group(subfield_generated qb {},qb) I
                       (m INTER ring_carrier(ring_of_integers qb)))
             ==> pl(psi g) = ring_of_int k (cyclotomic_character qb p g))
        ==> ~(ring_char k divides 2) /\
            profinite_group
             (decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)))
             (subtopology
               (krull_topology(subfield_generated qb {},qb) I)
               (group_carrier
                 (decomposition_group(subfield_generated qb {},qb) I
                   (m INTER ring_carrier(ring_of_integers qb))))) /\
            group_carrier
             (inertia_group(subfield_generated qb {},qb) I
                (subring_generated qb v) m) SUBSET
            group_carrier
             (decomposition_group(subfield_generated qb {},qb) I
                (m INTER ring_carrier(ring_of_integers qb))) /\
            (?s. s IN group_carrier
                        (inertia_group(subfield_generated qb {},qb) I
                           (subring_generated qb v) m) /\
                 ~(pl(psi s) = ring_1 k)) /\
            !(M:B group#(K->B->B)) act.
                discrete_group_module k
                  (decomposition_group(subfield_generated qb {},qb) I
                     (m INTER ring_carrier(ring_of_integers qb)))
                  (subtopology
                    (krull_topology(subfield_generated qb {},qb) I)
                    (group_carrier
                      (decomposition_group(subfield_generated qb {},qb)
                         I (m INTER ring_carrier(ring_of_integers qb)))))
                  M act /\
                FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
                (!g x. g IN group_carrier
                              (decomposition_group
                                (subfield_generated qb {},qb) I
                                (m INTER ring_carrier(ring_of_integers qb))) /\
                       x IN group_carrier(FST M)
                       ==> act g x = SND M (pl(psi g)) x)
                ==> FINITE(group_carrier(FST(group_continuous_cohomology
                      (decomposition_group(subfield_generated qb {},qb)
                         I (m INTER ring_carrier(ring_of_integers qb)))
                      (subtopology
                        (krull_topology(subfield_generated qb {},qb) I)
                        (group_carrier
                          (decomposition_group
                            (subfield_generated qb {},qb) I
                            (m INTER ring_carrier(ring_of_integers qb)))))
                      M act 1))) /\
                    module_dimension k
                     (group_continuous_cohomology
                       (decomposition_group(subfield_generated qb
                                            {},qb)
                          I (m INTER ring_carrier(ring_of_integers qb)))
                       (subtopology
                         (krull_topology(subfield_generated qb
                                         {},qb) I)
                         (group_carrier
                           (decomposition_group
                             (subfield_generated qb {},qb) I
                             (m INTER ring_carrier(ring_of_integers qb)))))
                       M act 1) <= 2`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 2) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ODD 2` THEN REWRITE_TAC[ARITH];
      ASM_MESON_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated qb {},(qb:A ring)) I`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `2`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[PRIME_2];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `m:A->bool`]
      QBAR_DECOMPOSITION_GROUP_PROFINITE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group(subfield_generated qb {},(qb:A ring)) I
        (subring_generated qb v) m) SUBSET
    group_carrier
     (decomposition_group(subfield_generated qb {},qb) I
        (m INTER ring_carrier(ring_of_integers qb)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[inertia_group; decomposition_group] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`] QBAR_CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `\g:A->A. num_of_int(cyclotomic_character qb p g)`]
      QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[valuation_lies_over] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[INT_DIVIDES_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:A->A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
        (decomposition_group(subfield_generated qb {},qb) I
           (m INTER ring_carrier(ring_of_integers qb)))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM RING_OF_INT_1; RING_OF_INT_EQ] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= cyclotomic_character (qb:A ring) p s` ASSUME_TAC THENL
     [SUBGOAL_THEN `(s:A->A) IN group_carrier
                      (galois_group(subfield_generated qb {},qb) I)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(s:A->A) IN group_carrier
          (decomposition_group(subfield_generated qb {},qb) I
             (m INTER ring_carrier(ring_of_integers qb)))` THEN
        REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `s:A->A` o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
        o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
        CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism] o check (fun th ->
          (try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
           with Failure _ -> false))) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "num_of_int"
                               with Failure _ -> false)) (concl th))) THEN
    BETA_TAC THEN REWRITE_TAC[num_congruent] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`M:B group#(K->B->B)`; `act:(A->A)->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier
                (decomposition_group(subfield_generated qb {},qb) I
                   (m INTER ring_carrier(ring_of_integers qb))) /\
          x IN group_carrier(FST(M:B group#(K->B->B)))
          ==> (act:(A->A)->B->B) g x =
              SND M (ring_of_int (k:K ring) (cyclotomic_character qb p g)) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `k:K ring`;
                 `M:B group#(K->B->B)`; `act:(A->A)->B->B`]
    QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `k:K ring`;
                 `M:B group#(K->B->B)`; `act:(A->A)->B->B`]
    QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[HAS_SIZE]);;
