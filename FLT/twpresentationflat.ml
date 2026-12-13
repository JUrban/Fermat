(* ========================================================================= *)
(* Lemmas for the Taylor-Wiles presentation of D_Q with the flat condition   *)
(* at p. At p the semistable curve is ordinary or flat (good supersingular   *)
(* reduction).                                                               *)
(* The condition at p is flat_condition (r_V,qb) I 2 /\ kernel_condition,    *)
(* for r_V = v INTER Fix(D_V) the DVR of the decomposition field             *)
(* (flatlocal.ml's place form).                                              *)
(*                                                                           *)
(* The local clause at p (FLAT_LOCAL_CONDITION_QBAR) takes the strict,       *)
(* continuous and principal parts from flatlocal.ml's                        *)
(* FLAT_CONDITION_COCYCLES, the submodule part from defcondition.ml's        *)
(* DEFORMATION_CONDITION_TANGENT with the four axioms                        *)
(* (FLAT_CONDITION_STRICT, _RESIDUE_FIELD, _JOINT, _PUSHFORWARD), and the    *)
(* bound h^0 + 1 from the named hypothesis flat_tangent_bound.               *)
(* QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP identifies galois_group(r_V,qb) I   *)
(* with D_V, and the Krull topology of r_V with the subspace topology of     *)
(* D_V. FLAT_KERNEL_CONDITION_AXIOMS gives the closure axioms of the         *)
(* condition at any coefficient types.                                       *)
(*                                                                           *)
(* flat_tangent_bound qb (v,m) k rb pl is the ?Lt clause of the local        *)
(* condition at p of TAYLOR_WILES_TANGENT_SPACE_Q for the flat condition at  *)
(* the place (v,m): a submodule Lt of H^1_cont(D_V, ad^0) of dimension at    *)
(* most h^0(D_V, ad^0) + 1 containing the classes of the trace-zero tangent  *)
(* cocycles of the flat condition with open kernel. The cocycles are         *)
(* continuous by the open kernel (contlocal.ml's                             *)
(* CONDITION_COCYCLES_CONTINUOUS_SUBGROUP), so the classes are classes.      *)
(* ========================================================================= *)

needs "FLT/twpresentation.ml";;
needs "FLT/flatlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* The flat tangent bound at a place over p (a named hypothesis).            *)
(* ------------------------------------------------------------------------- *)

let flat_tangent_bound = new_definition
 `flat_tangent_bound (qb:A ring) (v,m) (k:K ring) (rb:(A->A)->(num->K)->num->K)
  (pl:L->K) <=>
  ?Lt. submodule k
    (group_continuous_cohomology
     (decomposition_group(subfield_generated qb {},qb) I
      (m INTER ring_carrier(ring_of_integers qb)))
     (subtopology (krull_topology(subfield_generated qb {},qb) I)
      (group_carrier(decomposition_group(subfield_generated qb {},qb) I
                     (m INTER ring_carrier(ring_of_integers qb)))))
     (trace_zero_module k (free_module k {i:num | i < 2}))
     (hom_module_action
      (decomposition_group(subfield_generated qb {},qb) I
       (m INTER ring_carrier(ring_of_integers qb)))
      (free_module k {i:num | i < 2}) rb rb) 1) Lt /\
       module_dimension k
         (subgroup_generated
          (FST(group_continuous_cohomology
               (decomposition_group(subfield_generated qb {},qb) I
                (m INTER ring_carrier(ring_of_integers qb)))
               (subtopology (krull_topology(subfield_generated qb {},
                                            qb) I)
                (group_carrier(decomposition_group(subfield_generated qb
                                                   {},qb) I
                               (m INTER ring_carrier(ring_of_integers qb)))))
               (trace_zero_module k (free_module k {i:num | i < 2}))
               (hom_module_action
                (decomposition_group(subfield_generated qb {},qb) I
                 (m INTER ring_carrier(ring_of_integers qb)))
                (free_module k {i:num | i < 2}) rb rb) 1)) Lt,
          SND(group_continuous_cohomology
              (decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)))
              (subtopology (krull_topology(subfield_generated qb {},qb)
                            I)
               (group_carrier(decomposition_group(subfield_generated qb
                                                  {},qb) I
                              (m INTER ring_carrier(ring_of_integers qb)))))
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action
               (decomposition_group(subfield_generated qb {},qb) I
                (m INTER ring_carrier(ring_of_integers qb)))
               (free_module k {i:num | i < 2}) rb rb) 1)) <=
       module_dimension k
         (group_continuous_cohomology
          (decomposition_group(subfield_generated qb {},qb) I
           (m INTER ring_carrier(ring_of_integers qb)))
          (subtopology (krull_topology(subfield_generated qb {},qb) I)
           (group_carrier(decomposition_group(subfield_generated qb {},
                                              qb) I
                          (m INTER ring_carrier(ring_of_integers qb)))))
          (trace_zero_module k (free_module k {i:num | i < 2}))
          (hom_module_action
           (decomposition_group(subfield_generated qb {},qb) I
            (m INTER ring_carrier(ring_of_integers qb)))
           (free_module k {i:num | i < 2}) rb rb) 0) + 1 /\
       {right_coset (subgroup_generated
                     (FST(group_cochains
                          (decomposition_group(subfield_generated qb
                                               {},qb) I
                           (m INTER ring_carrier(ring_of_integers qb)))
                          (trace_zero_module k (free_module k {i:num | i < 2}))
                          1)) (group_continuous_cocycles
                               (decomposition_group(subfield_generated qb
                                                    {},qb) I
                                (m INTER ring_carrier(ring_of_integers qb)))
                               (subtopology (krull_topology(subfield_generated
                                                            qb {},qb)
                                             I)
                    (group_carrier(decomposition_group(subfield_generated qb
                      {},qb) I (m INTER ring_carrier(ring_of_integers
                      qb))))) (trace_zero_module k (free_module k {i:num | i <
                      2})) (hom_module_action
                      (decomposition_group(subfield_generated qb {},qb)
                      I (m INTER ring_carrier(ring_of_integers qb)))
                      (free_module k {i:num | i < 2}) rb rb) 1))
                      (group_continuous_coboundaries
                      (decomposition_group(subfield_generated qb {},qb)
                      I (m INTER ring_carrier(ring_of_integers qb)))
                      (subtopology (krull_topology(subfield_generated qb {},qb) I)
                      (group_carrier(decomposition_group(subfield_generated qb
                      {},qb) I (m INTER ring_carrier(ring_of_integers
                      qb))))) (trace_zero_module k (free_module k {i:num | i <
                      2})) (hom_module_action
                      (decomposition_group(subfield_generated qb {},qb)
                      I (m INTER ring_carrier(ring_of_integers qb)))
                      (free_module k {i:num | i < 2}) rb rb) 1) (RESTRICTION
                      (group_tuples (decomposition_group(subfield_generated qb
                      {},qb) I (m INTER ring_carrier(ring_of_integers
                      qb))) 1) (\t. c(t 0))) |c| c IN {d | d IN
                      condition_cocycles (decomposition_group(subfield_generated
                      qb {},qb) I (m INTER
                      ring_carrier(ring_of_integers qb))) 2 k rb pl
                      (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                      (rho:(A->A)->(num->K#K)->num->K#K). flat_condition
                      (subring_generated qb (v INTER fixed_field qb
                      (group_carrier(decomposition_group(subfield_generated qb
                      {},qb) I (m INTER ring_carrier(ring_of_integers
                      qb))))),qb) I 2 x rho /\ kernel_condition
                      (decomposition_group(subfield_generated qb {},qb)
                      I (m INTER ring_carrier(ring_of_integers qb))) 2 {h | h
                      subgroup_of (decomposition_group(subfield_generated qb
                      {},qb) I (m INTER ring_carrier(ring_of_integers
                      qb))) /\ open_in (subtopology
                      (krull_topology(subfield_generated qb {},qb) I)
                      (group_carrier(decomposition_group(subfield_generated qb
                      {},qb) I (m INTER ring_carrier(ring_of_integers
                      qb))))) h} x rho) /\ !g. g IN
                      group_carrier(decomposition_group(subfield_generated qb
                      {},qb) I (m INTER ring_carrier(ring_of_integers
                      qb))) ==> module_trace k (free_module k {i:num | i < 2})
                      (d g) = ring_0 k}} SUBSET Lt`;;

(* ------------------------------------------------------------------------- *)
(* The flat condition at an actual place over p: the local clause of         *)
(* TAYLOR_WILES_TANGENT_SPACE_Q with the bound from flat_tangent_bound       *)
(* (FLAT_LOCAL_CONDITION_QBAR), and the closure axioms at any coefficient    *)
(* types (FLAT_KERNEL_CONDITION_AXIOMS).                                     *)
(* ------------------------------------------------------------------------- *)

let FLAT_LOCAL_CONDITION_QBAR = prove
 (`!(qb:A ring) p v m (k:K ring) (Gv:(A->A)group) topv rb (l:L ring)
    (pl:L->K).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ valuation_lies_over qb (v,m) p /\
        Gv = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topv = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gv) /\
        field k /\ FINITE(ring_carrier k) /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        flat_galois_module
          (subring_generated qb
           (v INTER fixed_field qb (group_carrier Gv)),qb) I
          (FST(free_module k {i | i < 2})) rb /\
        flat_tangent_bound qb (v,m) k rb pl
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
               (rho:(A->A)->(num->K#K)->num->K#K).
                 flat_condition (subring_generated qb
                                 (v INTER fixed_field qb (group_carrier Gv)),qb)
                   I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            submodule k
              (product_module (group_carrier Gv)
                 (\g. hom_module k (free_module k {i | i < 2},
                                    free_module k {i | i < 2})))
              (condition_cocycles Gv 2 k rb pl
                 (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                   (rho:(A->A)->(num->K#K)->num->K#K).
                    flat_condition (subring_generated qb
                                    (v INTER fixed_field qb (group_carrier Gv)),
                                    qb) I 2 x rho /\
                    kernel_condition Gv 2
                      {h | h subgroup_of Gv /\ open_in topv h} x rho)) /\
            principal_crossed_homomorphisms Gv
              (hom_module k (free_module k {i | i < 2},
                             free_module k {i | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2}) rb rb)
            SUBSET
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:(A->A)->(num->K#K)->num->K#K).
                 flat_condition (subring_generated qb
                                 (v INTER fixed_field qb (group_carrier Gv)),qb)
                   I 2 x rho /\
                 kernel_condition Gv 2
                   {h | h subgroup_of Gv /\ open_in topv h} x rho) /\
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:(A->A)->(num->K#K)->num->K#K).
                 flat_condition (subring_generated qb
                                 (v INTER fixed_field qb (group_carrier Gv)),qb)
                   I 2 x rho /\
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
                                (rho:(A->A)->(num->K#K)->num->K#K).
                                 flat_condition (subring_generated qb
                                                 (v INTER fixed_field qb
                                                  (group_carrier Gv)),qb)
                                   I 2 x rho /\
                                 kernel_condition Gv 2
                                   {h | h subgroup_of Gv /\ open_in topv h}
                                   x rho) /\
                            !g. g IN group_carrier Gv
                                ==> module_trace k
                                      (free_module k {i | i < 2}) (d g) =
                                    ring_0 k}}
                 SUBSET Lt`,
  let f1_rV = `subring_generated qb (v INTER fixed_field (qb:A ring)
                 (group_carrier (Gv:(A->A)group)))` in
  let f1_tv = `subtopology
               (krull_topology(subfield_generated qb {},qb) I)
                 (group_carrier (Gv:(A->A)group))` in
  let f1_geq_tm = `galois_group(subring_generated qb
                                (v INTER fixed_field (qb:A ring)
                   (group_carrier (Gv:(A->A)group))),qb) I = Gv` in
  let f1_keq_tm = mk_eq(`krull_topology(subring_generated qb
                                        (v INTER fixed_field
                   (qb:A ring) (group_carrier (Gv:(A->A)group))),qb)
                     I`, f1_tv) in
  let f1_Q ty =
    let tys = "(" ^ string_of_type ty ^ ")" in
    vsubst [f1_tv,`tt:(A->A)topology`]
     (parse_term
      ("\\(x:" ^ tys ^ " ring#(L->" ^ tys ^ ")#(" ^ tys ^ "->K)) " ^
       "(rho:(A->A)->(num->" ^ tys ^ ")->num->" ^ tys ^ "). " ^
       "flat_condition (subring_generated qb (v INTER fixed_field (qb:A ring) "
         ^
       "(group_carrier (Gv:(A->A)group))),qb) I 2 x rho /\\ " ^
       "kernel_condition Gv 2 {h | h subgroup_of Gv /\\ " ^
       "open_in (tt:(A->A)topology) h} x rho")) in
  let rq6_is_const s t = is_const t && fst(dest_const t) = s in
  let rq6_has_const s th = can (find_term (rq6_is_const s)) (concl th) in
  let f1_inst th = REWRITE_RULE[ASSUME f1_geq_tm; ASSUME f1_keq_tm]
    (ISPECL [f1_rV; `qb:A ring`; `I:A->A`]
      (INST_TYPE [`:Z1`,`:A`; `:Z2`,`:B`; `:Z3`,`:D`] th)) in
  let F1_AX_TAC =
    FIRST [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ;
           MATCH_MP_TAC LIFT_CONDITION_JOINT_CONJ;
           MATCH_MP_TAC LIFT_CONDITION_RESIDUE_FIELD_CONJ;
           MATCH_MP_TAC LIFT_CONDITION_PUSHFORWARD_CONJ] THEN
    REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [FIRST [MATCH_MP_TAC (f1_inst FLAT_CONDITION_STRICT);
             MATCH_MP_TAC (f1_inst FLAT_CONDITION_RESIDUE_FIELD);
             MATCH_MP_TAC (f1_inst FLAT_CONDITION_JOINT);
             MATCH_MP_TAC (f1_inst FLAT_CONDITION_PUSHFORWARD)] THEN
      ASM_REWRITE_TAC[];
      FIRST [MATCH_ACCEPT_TAC KERNEL_CONDITION_STRICT;
             MATCH_MP_TAC KERNEL_CONDITION_JOINT;
             MATCH_MP_TAC KERNEL_CONDITION_RESIDUE_FIELD;
             MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD] THEN
      ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `topv:(A->A)topology`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MATCH_MP VALUATION_LIES_OVER_PRIME (ASSUME `prime p`)] o
    check (fun th -> concl th = `valuation_lies_over (qb:A ring) (v,m) p`)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DVR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(decomposition_group(subfield_generated qb {},qb) I
      (m INTER ring_carrier(ring_of_integers qb))) SUBSET
    group_carrier(galois_group(subfield_generated qb {},qb) (I:A->A))`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [flat_tangent_bound] o
    check (fun th -> rq6_has_const "flat_tangent_bound" th)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Gv:(A->A)group`)) THEN
  SUBGOAL_THEN f1_keq_tm ASSUME_TAC THENL
   [ASM_REWRITE_TAC[krull_topology] THEN
    REWRITE_TAC[pointwise_topology; SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated qb (v INTER fixed_field
                 (qb:A ring) (group_carrier (Gv:(A->A)group))),qb)
                   I /\ field qb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier qb /\
        (!g. g IN group_carrier (Gv:(A->A)group) ==> g y = y)
        ==> ?p q. p IN ring_carrier (subring_generated qb
                     (v INTER fixed_field (qb:A ring) (group_carrier Gv))) /\
                  q IN ring_carrier (subring_generated qb
                     (v INTER fixed_field qb (group_carrier Gv))) /\
                  ~(q = ring_0 (subring_generated qb
                     (v INTER fixed_field qb (group_carrier Gv)))) /\
                  ring_mul qb (I q) y = I p`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o check (fun th -> is_forall(concl th) &&
      (try is_exists(rand(snd(dest_forall(concl th)))) with Failure
       _ -> false) &&
      rq6_has_const "galois_group" th)) THEN
    ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (mk_comb(mk_comb(`topological_group:(A->A)group->(A->A)topology->bool`,
                  `Gv:(A->A)group`), f1_tv)) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; f1_rV; `qb:A ring`]
      TOPOLOGICAL_GROUP_KRULL_TOPOLOGY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [discrete_group_module] o
    check (fun th -> rq6_has_const "discrete_group_module" th)) THEN
  SUBGOAL_THEN
   (vsubst [f1_tv,`tt:(A->A)topology`]
    `kernel_filter (Gv:(A->A)group) {h | h subgroup_of Gv /\ open_in tt h} /\
     lift_kernel Gv 2 (k:K ring) (rb:(A->A)->(num->K)->num->K) IN
     {h | h subgroup_of Gv /\ open_in tt h}`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[KERNEL_FILTER_OPEN_SUBGROUPS] THEN
    MP_TAC(ISPECL [`Gv:(A->A)group`; f1_tv; `2`; `k:K ring`;
                   `rb:(A->A)->(num->K)->num->K`; `{}:num->bool`;
                   `(\v g. ARB):num->(A->A)->(num->K)->num->K`]
      CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(f1_inst FLAT_CONDITION_COCYCLES) THEN
  DISCH_THEN(MP_TAC o SPECL [`2`; `k:K ring`; `rb:(A->A)->(num->K)->num->K`;
                             `l:L ring`; `pl:L->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Gv:(A->A)group`; `2`; `k:K ring`;
                 `rb:(A->A)->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                 f1_Q `:K#K`; f1_Q `:K#(num->K)`]
    DEFORMATION_CONDITION_TANGENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN F1_AX_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let FLAT_KERNEL_CONDITION_AXIOMS = prove
 (`!(qb:A ring) p v m (Gv:(A->A)group) topv (k:K ring) rb (l:L ring) (pl:L->K).
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ valuation_lies_over qb (v,m) p /\
        Gv = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topv = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gv) /\
        FINITE(ring_carrier k) /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        flat_galois_module
          (subring_generated qb
           (v INTER fixed_field qb (group_carrier Gv)),qb) I
          (FST(free_module k {i | i < 2})) rb
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:Z1 ring#(L->Z1)#(Z1->K)) (rho:(A->A)->(num->Z1)->num->Z1).
                 flat_condition (subring_generated qb
                   (v INTER fixed_field qb (group_carrier Gv)),qb) I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_residue_field Gv 2 k rb (l,pl)
              (\(x:Z1 ring#(L->Z1)#(Z1->K)) (rho:(A->A)->(num->Z1)->num->Z1).
                 flat_condition (subring_generated qb
                   (v INTER fixed_field qb (group_carrier Gv)),qb) I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_joint Gv 2 k rb (l,pl)
              (\(x:Z3 ring#(L->Z3)#(Z3->K)) (rho:(A->A)->(num->Z3)->num->Z3).
                 flat_condition (subring_generated qb
                   (v INTER fixed_field qb (group_carrier Gv)),qb) I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:Z1 ring#(L->Z1)#(Z1->K)) (rho:(A->A)->(num->Z1)->num->Z1).
                 flat_condition (subring_generated qb
                   (v INTER fixed_field qb (group_carrier Gv)),qb) I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:Z2 ring#(L->Z2)#(Z2->K)) (rho:(A->A)->(num->Z2)->num->Z2).
                 flat_condition (subring_generated qb
                   (v INTER fixed_field qb (group_carrier Gv)),qb) I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_pushforward Gv 2 k rb (l,pl)
              (\(x:Z1 ring#(L->Z1)#(Z1->K)) (rho:(A->A)->(num->Z1)->num->Z1).
                 flat_condition (subring_generated qb
                   (v INTER fixed_field qb (group_carrier Gv)),qb) I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:Z2 ring#(L->Z2)#(Z2->K)) (rho:(A->A)->(num->Z2)->num->Z2).
                 flat_condition (subring_generated qb
                   (v INTER fixed_field qb (group_carrier Gv)),qb) I 2 x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)`,
  let f1_rV = `subring_generated qb (v INTER fixed_field (qb:A ring)
                 (group_carrier (Gv:(A->A)group)))` in
  let f1_tv = `subtopology
               (krull_topology(subfield_generated qb {},qb) I)
                 (group_carrier (Gv:(A->A)group))` in
  let f1_geq_tm = `galois_group(subring_generated qb
                                (v INTER fixed_field (qb:A ring)
                   (group_carrier (Gv:(A->A)group))),qb) I = Gv` in
  let f1_keq_tm = mk_eq(`krull_topology(subring_generated qb
                                        (v INTER fixed_field
                   (qb:A ring) (group_carrier (Gv:(A->A)group))),qb)
                     I`, f1_tv) in
  let f1_Q ty =
    let tys = "(" ^ string_of_type ty ^ ")" in
    vsubst [f1_tv,`tt:(A->A)topology`]
     (parse_term
      ("\\(x:" ^ tys ^ " ring#(L->" ^ tys ^ ")#(" ^ tys ^ "->K)) " ^
       "(rho:(A->A)->(num->" ^ tys ^ ")->num->" ^ tys ^ "). " ^
       "flat_condition (subring_generated qb (v INTER fixed_field (qb:A ring) "
         ^
       "(group_carrier (Gv:(A->A)group))),qb) I 2 x rho /\\ " ^
       "kernel_condition Gv 2 {h | h subgroup_of Gv /\\ " ^
       "open_in (tt:(A->A)topology) h} x rho")) in
  let rq6_is_const s t = is_const t && fst(dest_const t) = s in
  let rq6_has_const s th = can (find_term (rq6_is_const s)) (concl th) in
  let f1_inst th = REWRITE_RULE[ASSUME f1_geq_tm; ASSUME f1_keq_tm]
    (ISPECL [f1_rV; `qb:A ring`; `I:A->A`]
      (INST_TYPE [`:Z1`,`:A`; `:Z2`,`:B`; `:Z3`,`:D`] th)) in
  let F1_AX_TAC =
    FIRST [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ;
           MATCH_MP_TAC LIFT_CONDITION_JOINT_CONJ;
           MATCH_MP_TAC LIFT_CONDITION_RESIDUE_FIELD_CONJ;
           MATCH_MP_TAC LIFT_CONDITION_PUSHFORWARD_CONJ] THEN
    REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [FIRST [MATCH_MP_TAC (f1_inst FLAT_CONDITION_STRICT);
             MATCH_MP_TAC (f1_inst FLAT_CONDITION_RESIDUE_FIELD);
             MATCH_MP_TAC (f1_inst FLAT_CONDITION_JOINT);
             MATCH_MP_TAC (f1_inst FLAT_CONDITION_PUSHFORWARD)] THEN
      ASM_REWRITE_TAC[];
      FIRST [MATCH_ACCEPT_TAC KERNEL_CONDITION_STRICT;
             MATCH_MP_TAC KERNEL_CONDITION_JOINT;
             MATCH_MP_TAC KERNEL_CONDITION_RESIDUE_FIELD;
             MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD] THEN
      ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `topv:(A->A)topology`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MATCH_MP VALUATION_LIES_OVER_PRIME (ASSUME `prime p`)] o
    check (fun th -> concl th = `valuation_lies_over (qb:A ring) (v,m) p`)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DVR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(decomposition_group(subfield_generated qb {},qb) I
      (m INTER ring_carrier(ring_of_integers qb))) SUBSET
    group_carrier(galois_group(subfield_generated qb {},qb) (I:A->A))`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Gv:(A->A)group`)) THEN
  SUBGOAL_THEN f1_keq_tm ASSUME_TAC THENL
   [ASM_REWRITE_TAC[krull_topology] THEN
    REWRITE_TAC[pointwise_topology; SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated qb (v INTER fixed_field
                 (qb:A ring) (group_carrier (Gv:(A->A)group))),qb)
                   I /\ field qb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier qb /\
        (!g. g IN group_carrier (Gv:(A->A)group) ==> g y = y)
        ==> ?p q. p IN ring_carrier (subring_generated qb
                     (v INTER fixed_field (qb:A ring) (group_carrier Gv))) /\
                  q IN ring_carrier (subring_generated qb
                     (v INTER fixed_field qb (group_carrier Gv))) /\
                  ~(q = ring_0 (subring_generated qb
                     (v INTER fixed_field qb (group_carrier Gv)))) /\
                  ring_mul qb (I q) y = I p`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o check (fun th -> is_forall(concl th) &&
      (try is_exists(rand(snd(dest_forall(concl th)))) with Failure
       _ -> false) &&
      rq6_has_const "galois_group" th)) THEN
    ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (mk_comb(mk_comb(`topological_group:(A->A)group->(A->A)topology->bool`,
                  `Gv:(A->A)group`), f1_tv)) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; f1_rV; `qb:A ring`]
      TOPOLOGICAL_GROUP_KRULL_TOPOLOGY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [discrete_group_module] o
    check (fun th -> rq6_has_const "discrete_group_module" th)) THEN
  SUBGOAL_THEN
   (vsubst [f1_tv,`tt:(A->A)topology`]
    `kernel_filter (Gv:(A->A)group) {h | h subgroup_of Gv /\ open_in tt h} /\
     lift_kernel Gv 2 (k:K ring) (rb:(A->A)->(num->K)->num->K) IN
     {h | h subgroup_of Gv /\ open_in tt h}`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[KERNEL_FILTER_OPEN_SUBGROUPS] THEN
    MP_TAC(ISPECL [`Gv:(A->A)group`; f1_tv; `2`; `k:K ring`;
                   `rb:(A->A)->(num->K)->num->K`; `{}:num->bool`;
                   `(\v g. ARB):num->(A->A)->(num->K)->num->K`]
      CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN F1_AX_TAC);;
