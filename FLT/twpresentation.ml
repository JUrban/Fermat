(* ========================================================================= *)
(* Lemmas for the Taylor-Wiles presentation of D_Q at the places of Q-bar.   *)
(* The real place 0 has the group <c> for an involution c of G_Q, with the   *)
(* discrete topology. A prime v in Smin u Q has the decomposition group D_V  *)
(* of a chosen place (V v,M v) over v, with the subspace Krull topology.     *)
(*                                                                           *)
(* The local clauses. At the Taylor-Wiles primes,                            *)
(* TAYLOR_WILES_PRIME_LOCAL_DATA_QBAR turns the per-prime facts (unramified, *)
(* q == 1 mod p^n, distinct Frobenius eigenvalues) into the tame structure,  *)
(* ring_of_num k q = 1, triviality on I_V and a non-scalar Frobenius         *)
(* (MATRIX_ACTION_DISTINCT_EIGENVALUES_NONSCALAR). At 0,                     *)
(* INVOLUTION_LOCAL_DATA_QBAR. At p, STRICT_ORDINARY_LOCAL_CONDITION_QBAR    *)
(* (ordinarybound.ml's STRICT_ORDINARY_LOCAL_CONDITION with its QBAR         *)
(* hypotheses). At q in Smin - {p}, UNIPOTENT_LOCAL_CONDITION_QBAR           *)
(* (unipotentbound.ml's UNIPOTENT_LOCAL_CONDITION with inertiaprocyclic.ml's *)
(* presentation of D_V/I_V). The closure axioms of the actual conditions at  *)
(* any coefficient types are STRICT_ORDINARY_KERNEL_CONDITION_AXIOMS and     *)
(* UNIPOTENT_KERNEL_CONDITION_AXIOMS.                                        *)
(* GALOIS_REP_RESTRICTION_UNRAMIFIED_OUTSIDE_SUPERSET moves r between K_S    *)
(* and K_{S u Q}.                                                            *)
(* ========================================================================= *)

needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/ordinarybound.ml";;
needs "FLT/unipotentbound.ml";;
needs "FLT/tameqbar.ml";;
needs "FLT/galrepdeform.ml";;
needs "FLT/maxunramified.ml";;
needs "FLT/inertiaprocyclic.ml";;

(* ------------------------------------------------------------------------- *)
(* Two small tools. A 2 x 2 matrix with distinct eigenvalues does not act as *)
(* a scalar (MATRIX_ACTION_DISTINCT_EIGENVALUES_NONSCALAR: a scalar action a *)
(* forces trace 2a and determinant a^2, so (x - y)^2 = 0). A representation  *)
(* factoring through K_S also factors through K_S' for S SUBSET S'           *)
(* (GALOIS_REP_RESTRICTION_UNRAMIFIED_OUTSIDE_SUPERSET).                     *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_DISTINCT_EIGENVALUES_NONSCALAR = prove
 (`!(k:K ring) (r:H->K^2^2) g x y.
        integral_domain k /\ ring_matrix k (r g) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        ring_matrix_trace k (r g) = ring_add k x y /\
        ring_matrix_det k (r g) = ring_mul k x y
        ==> ~(?a. a IN ring_carrier k /\
                  !v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
                      ==> matrix_action k r g v =
                          SND(free_module k {i | i < 2}) a v)`,
  let lemma = INTEGRAL_DOMAIN_RULE
   `!k a x y:A.
        integral_domain k /\ a IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k a a = ring_add k x y /\
        ring_sub k (ring_mul k a a) (ring_mul k (ring_0 k) (ring_0 k)) =
        ring_mul k x y
        ==> x = y` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
  SUBGOAL_THEN
   `!i j. i < 2 /\ j < 2
          ==> (r:H->K^2^2) g$(i + 1)$(j + 1) =
              if i = j then a else ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `free_module_basis (k:K ring) {i:num | i < 2} j`) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o C AP_THM `i:num`) THEN
    ASM_SIMP_TAC[MATRIX_ACTION_COMPONENT; DIMINDEX_2] THEN
    REWRITE_TAC[FREE_MODULE; RESTRICTION; IN_ELIM_THM; free_module_basis] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
      `j < 2 ==> j = 0 \/ j = 1`)) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
      `i < 2 ==> i = 0 \/ i = 1`)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_2 o
      lhand o lhand o snd) THEN
    BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[RING_MUL; RING_1; RING_0; RING_MUL_RID; RING_MUL_RZERO;
                 RING_ADD_RZERO; RING_ADD_LZERO; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:H->K^2^2) g = ring_mat2 a (ring_0 k) (ring_0 k) a`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`0`; `0`] th) THEN MP_TAC(SPECL [`0`; `1`] th) THEN
      MP_TAC(SPECL [`1`; `0`] th) THEN MP_TAC(SPECL [`1`; `1`] th)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_matrix_trace k ((r:H->K^2^2) g) = ring_add k x y` THEN
  UNDISCH_TAC `ring_matrix_det k ((r:H->K^2^2) g) = ring_mul k x y` THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0] THEN
  REPEAT DISCH_TAC THEN UNDISCH_TAC `~(x:K = y)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:K ring`; `a:K`] lemma) THEN
  ASM_REWRITE_TAC[]);;

let GALOIS_REP_RESTRICTION_UNRAMIFIED_OUTSIDE_SUPERSET = prove
 (`!(qb:A ring) (r:(A->A)->C) S S' g.
        S SUBSET S' /\
        (!g. r g =
             r (\x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I S
                    then g x else x))
        ==> r (\x. if x IN maximal_unramified_outside
                             (subfield_generated qb {},qb) I S'
                   then g x else x) = r g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `maximal_unramified_outside (subfield_generated qb {},qb) I S
    SUBSET
    maximal_unramified_outside (subfield_generated qb {},qb)
      (I:A->A) S'`
  ASSUME_TAC THENL
   [REWRITE_TAC[maximal_unramified_outside] THEN
    MATCH_MP_TAC SUBSET_UNIONS THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; unramified_outside] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [th]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local data at the Taylor-Wiles primes and at the real place. At (v,m)     *)
(* over a prime q with q == 1 mod p^n (n <> 0), r unramified at q and the    *)
(* Frobenius at (v,m) with distinct eigenvalues, a Frobenius f gives         *)
(* tame_local_structure for D_V with I_V and q (tameqbar.ml's                *)
(* QBAR_DECOMPOSITION_LOCAL_DATA), ring_of_num k q = 1, rb trivial on I_V    *)
(* and rb(f) not scalar (TAYLOR_WILES_PRIME_LOCAL_DATA_QBAR). For an         *)
(* involution c of G_Q, <c> = {1,c} is profinite in the discrete topology,   *)
(* restriction to K_S' is a continuous homomorphism on it, and det rb(c) =   *)
(* -1 when r is odd (INVOLUTION_LOCAL_DATA_QBAR).                            *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_PRIME_LOCAL_DATA_QBAR = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S S' p n q v m.
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        field k /\ ring_char k = p /\ ~(n = 0) /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group k) r /\
        S SUBSET S' /\
        (!g. r g =
             r (\x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I S
                    then g x else x)) /\
        prime q /\ (q == 1) (mod (p EXP n)) /\
        galois_rep_unramified_at (subfield_generated qb {},qb) I
          (general_linear_group k) r q /\
        (!v m f. valuation_lies_over qb (v,m) q /\
                 is_frobenius_at (subfield_generated qb {},qb) I
                   (v,m) q f
                 ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                           ~(x = y) /\
                           ring_matrix_trace k (r f) = ring_add k x y /\
                           ring_matrix_det k (r f) = ring_mul k x y) /\
        valuation_lies_over qb (v,m) q
        ==> ?f. is_frobenius_at (subfield_generated qb {},qb) I
                  (v,m) q f /\
                tame_local_structure
                 (decomposition_group(subfield_generated qb {},qb) I
                    (m INTER ring_carrier(ring_of_integers qb)),
                  subtopology
                   (krull_topology(subfield_generated qb {},qb) I)
                   (group_carrier
                     (decomposition_group(subfield_generated qb {},qb)
                        I (m INTER ring_carrier(ring_of_integers qb)))))
                 (group_carrier
                   (inertia_group(subfield_generated qb {},qb) I
                      (subring_generated qb v) m))
                 f q /\
                ring_of_num k q = ring_1 k /\
                (!g x. g IN group_carrier
                              (inertia_group
                                (subfield_generated qb {},qb) I
                                (subring_generated qb v) m) /\
                       x IN group_carrier(FST(free_module k {i:num | i < 2}))
                       ==> matrix_action k r
                             (\y. if y IN maximal_unramified_outside
                                           (subfield_generated qb {},
                                            qb) I S'
                                  then g y else y) x = x) /\
                ~(?a. a IN ring_carrier k /\
                      !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
                          ==> matrix_action k r
                                (\y. if y IN maximal_unramified_outside
                                              (subfield_generated qb
                                                {},qb) I S'
                                     then f y else y) x =
                              SND(free_module k {i | i < 2}) a x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. (r:(A->A)->K^2^2)
          (\y. if y IN maximal_unramified_outside
                         (subfield_generated qb {},qb) I S'
               then g y else y) = r g`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC GALOIS_REP_RESTRICTION_UNRAMIFIED_OUTSIDE_SUPERSET THEN
    EXISTS_TAC `S:(A->bool)->bool` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `S:(A->bool)->bool`)) (concl th))) THEN
  SUBGOAL_THEN
   `!g:A->A. matrix_action k (r:(A->A)->K^2^2)
               (\y. if y IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I S'
                    then g y else y) = matrix_action k r g`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->A`) THEN
  EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `S':(A->bool)->bool`; `q:num`; `v:A->bool`;
                 `m:A->bool`; `f:A->A`] QBAR_DECOMPOSITION_LOCAL_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th])) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p EXP n` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `1`; `n:num`] DIVIDES_EXP_LE_IMP) THEN
    REWRITE_TAC[EXP_1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:num->K`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `galois_rep_unramified_at (subfield_generated qb {},qb) I
        (general_linear_group k) (r:(A->A)->K^2^2) q` THEN
    REWRITE_TAC[galois_rep_unramified_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `g:A->A`]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[matrix_action] THEN
    MP_TAC(ISPECL [`k:K ring`; `ring_matrix_1 k:K^2^2`]
      RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE) THEN
    REWRITE_TAC[RING_MATRIX_1; DIMINDEX_2] THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL [`k:K ring`; `r:(A->A)->K^2^2`; `f:A->A`]
      MATRIX_ACTION_DISTINCT_EIGENVALUES_NONSCALAR) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `f:A->A`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=)
                                       `ring_matrix_trace:K ring->K^2^2->K`))
                           (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:K` (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o SPECL [`x:K`; `y:K`]) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated qb {},qb)
                (I:A->A)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `is_frobenius_at (subfield_generated qb {},qb) I
                   (v,m) q (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[]]);;

let INVOLUTION_LOCAL_DATA_QBAR = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S S' c.
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        field k /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group k) r /\
        galois_rep_odd (subfield_generated qb {},qb) I k r /\
        S SUBSET S' /\
        (!g. r g =
             r (\x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I S
                    then g x else x)) /\
        c IN group_carrier(galois_group(subfield_generated qb
                                        {},qb) I) /\
        group_mul (galois_group(subfield_generated qb {},qb) I) c c =
        group_id (galois_group(subfield_generated qb {},qb) I) /\
        ~(c = group_id (galois_group(subfield_generated qb {},qb) I))
        ==> profinite_group
             (subgroup_generated
               (galois_group(subfield_generated qb {},qb) I) {c})
             (discrete_topology(group_carrier(subgroup_generated
               (galois_group(subfield_generated qb {},qb) I) {c}))) /\
            group_homomorphism
             (subgroup_generated
               (galois_group(subfield_generated qb {},qb) I) {c},
              galois_group(subfield_generated qb {},
                           subfield_generated qb
                            (maximal_unramified_outside
                              (subfield_generated qb {},qb) I S')) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I S'
                    then f x else x) /\
            continuous_map
             (discrete_topology(group_carrier(subgroup_generated
               (galois_group(subfield_generated qb {},qb) I) {c})),
              krull_topology(subfield_generated qb {},
                             subfield_generated qb
                              (maximal_unramified_outside
                                (subfield_generated qb {},qb) I S')) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I S'
                    then f x else x) /\
            c IN group_carrier(subgroup_generated
               (galois_group(subfield_generated qb {},qb) I) {c}) /\
            (!g. g IN group_carrier(subgroup_generated
                   (galois_group(subfield_generated qb {},qb) I) {c})
                 ==> g = group_id(subgroup_generated
                   (galois_group(subfield_generated qb {},
                                 qb) I) {c}) \/
                     g = c) /\
            module_det k (free_module k {i:num | i < 2})
             (matrix_action k r
               (\x. if x IN maximal_unramified_outside
                              (subfield_generated qb {},qb) I S'
                    then c x else x)) =
            ring_neg k (ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `r:(A->A)->K^2^2`; `S:(A->bool)->bool`;
                 `S':(A->bool)->bool`; `c:A->A`]
    GALOIS_REP_RESTRICTION_UNRAMIFIED_OUTSIDE_SUPERSET) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `S:(A->bool)->bool`)) (concl th))) THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated qb {},qb) (I:A->A)` THEN
  SUBGOAL_THEN `{group_id G,c:A->A} subgroup_of G` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; INSERT_SUBSET; EMPTY_SUBSET; FORALL_IN_INSERT;
                NOT_IN_EMPTY; IN_INSERT] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID] THEN
    SUBGOAL_THEN `group_inv G c:A->A = c` SUBST1_TAC THENL
     [ASM_SMT_TAC[GROUP_RINV_EQ; GROUP_LINV_EQ]; ALL_TAC] THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {c:A->A}) = {group_id G,c}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THENL
       [MP_TAC(ISPEC `subgroup_generated G {c:A->A}` GROUP_ID) THEN
        REWRITE_TAC[SUBGROUP_GENERATED];
        MP_TAC(ISPECL [`G:(A->A)group`; `{c:A->A}`]
          SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET) THEN
        ASM SET_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `{}:A->bool`; `S':(A->bool)->bool`]
    GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; RING_0] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `subgroup_generated G {c:A->A}`
      PROFINITE_GROUP_FINITE_DISCRETE) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY; krull_topology;
                TOPSPACE_POINTWISE_TOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE
     `!(f:A->B) s t u. s SUBSET t /\ IMAGE f t SUBSET u
                       ==> IMAGE f s SUBSET u`) THEN
    EXISTS_TAC `group_carrier(G:(A->A)group)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GROUP_ID];
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> is_comb(concl th) &&
                         fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_homomorphism" &&
                         can (find_term ((=) `G:(A->A)group`)) (concl th) &&
                         can (find_term ((=) `S':(A->bool)->bool`))
                             (concl th))) THEN
      REWRITE_TAC[]];
    REWRITE_TAC[IN_INSERT];
    ASM_REWRITE_TAC[IN_INSERT; SUBGROUP_GENERATED; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    SUBGOAL_THEN
     `matrix_action k (r:(A->A)->K^2^2)
        (\x. if x IN maximal_unramified_outside
                       (subfield_generated qb {},qb) I S'
             then c x else x) = matrix_action k r c`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `G:(A->A)group`; `r:(A->A)->K^2^2`; `c:A->A`]
      MODULE_DET_MATRIX_ACTION) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; DIMINDEX_2] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `galois_rep_odd (subfield_generated qb {},qb) I k
                   (r:(A->A)->K^2^2)` THEN
    ASM_REWRITE_TAC[galois_rep_odd] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local clauses at p and at the ramified q in Smin - {p}, at actual     *)
(* places: ordinarybound.ml's STRICT_ORDINARY_LOCAL_CONDITION with           *)
(* STRICT_ORDINARY_LOCAL_HYPOTHESES_QBAR                                     *)
(* (STRICT_ORDINARY_LOCAL_CONDITION_QBAR), and unipotentbound.ml's           *)
(* UNIPOTENT_LOCAL_CONDITION with QBAR_DECOMPOSITION_LOCAL_DATA (Frobenius   *)
(* lift from QBAR_FROBENIUS_LIFT) and inertiaprocyclic.ml's                  *)
(* QBAR_DECOMPOSITION_INERTIA_PROCYCLIC (UNIPOTENT_LOCAL_CONDITION_QBAR).    *)
(* Each has its group, topology and inertia set as variables with defining   *)
(* equations. The closure axioms of the two conditions (strict, residue      *)
(* field, joint and pushforward, at arbitrary coefficient types) are         *)
(* STRICT_ORDINARY_KERNEL_CONDITION_AXIOMS and                               *)
(* UNIPOTENT_KERNEL_CONDITION_AXIOMS, from the axiom lemmas of ordinary.ml,  *)
(* unipotent.ml and defcondbase.ml through the _CONJ lemmas.                 *)
(* ------------------------------------------------------------------------- *)

let STRICT_ORDINARY_LOCAL_CONDITION_QBAR = prove
 (`!(qb:A ring) p v m (k:K ring) (Gv:(A->A)group) topv rb (l:L ring)
    (pl:L->K) N (psi:(A->A)->L).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over qb (v,m) p /\
        Gv = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topv = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gv) /\
        N = group_carrier(inertia_group(subfield_generated qb {},qb) I
                            (subring_generated qb v) m) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        (!g. g IN group_carrier Gv
             ==> psi g IN ring_carrier l /\
                 pl(psi g) = ring_of_int k (cyclotomic_character qb p g)) /\
        strict_ordinary_condition (group_carrier Gv) N psi (k,pl,(I:K->K)) rb
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
               (rho:(A->A)->(num->K#K)->num->K#K).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            submodule k
              (product_module (group_carrier Gv)
                 (\g. hom_module k (free_module k {i | i < 2},
                                    free_module k {i | i < 2})))
              (condition_cocycles Gv 2 k rb pl
                 (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                   (rho:(A->A)->(num->K#K)->num->K#K).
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
                (rho:(A->A)->(num->K#K)->num->K#K).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2
                   {h | h subgroup_of Gv /\ open_in topv h} x rho) /\
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:(A->A)->(num->K#K)->num->K#K).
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
                                (rho:(A->A)->(num->K#K)->num->K#K).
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `N:(A->A)->bool`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `topv:(A->A)topology`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Gv:(A->A)group`)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `k:K ring`;
                 `l:L ring`; `pl:L->K`; `psi:(A->A)->L`]
    (INST_TYPE [`:(num->K)->num->K`,`:B`]
      STRICT_ORDINARY_LOCAL_HYPOTHESES_QBAR)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[PRIME_ODD];
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  MATCH_MP_TAC STRICT_ORDINARY_LOCAL_CONDITION THEN
  EXISTS_TAC `s:A->A` THEN ASM_SIMP_TAC[]);;

let UNIPOTENT_LOCAL_CONDITION_QBAR = prove
 (`!(qb:A ring) q v m (k:K ring) (Gv:(A->A)group) topv rb (l:L ring)
    (pl:L->K) Iv.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime q /\ valuation_lies_over qb (v,m) q /\
        Gv = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topv = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gv) /\
        Iv = group_carrier(inertia_group(subfield_generated qb {},qb)
                             I (subring_generated qb v) m) /\
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
        ~(ring_char k divides q) /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        (!g. g IN Iv
             ==> module_charpoly k (free_module k {i | i < 2}) (rb g) =
                 poly_pow k (poly_sub k (poly_var k one)
                                        (poly_const k (ring_1 k))) 2) /\
        ~(!g x. g IN Iv /\ x IN group_carrier(FST(free_module k {i | i < 2}))
                ==> rb g x = x)
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
               (rho:(A->A)->(num->K#K)->num->K#K).
                 unipotent_condition 2 Iv x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            submodule k
              (product_module (group_carrier Gv)
                 (\g. hom_module k (free_module k {i | i < 2},
                                    free_module k {i | i < 2})))
              (condition_cocycles Gv 2 k rb pl
                 (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                   (rho:(A->A)->(num->K#K)->num->K#K).
                    unipotent_condition 2 Iv x rho /\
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
                 unipotent_condition 2 Iv x rho /\
                 kernel_condition Gv 2
                   {h | h subgroup_of Gv /\ open_in topv h} x rho) /\
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:(A->A)->(num->K#K)->num->K#K).
                 unipotent_condition 2 Iv x rho /\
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
                     0) /\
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
                                 unipotent_condition 2 Iv x rho /\
                                 kernel_condition Gv 2
                                   {h | h subgroup_of Gv /\ open_in topv h}
                                   x rho) /\
                            !g. g IN group_carrier Gv
                                ==> module_trace k
                                      (free_module k {i | i < 2}) (d g) =
                                    ring_0 k}}
                 SUBSET Lt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Iv:(A->A)->bool`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `topv:(A->A)topology`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Gv:(A->A)group`)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_INERTIA_PROCYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:(A->A)->bool`
     (X_CHOOSE_TAC `pr:num->((A->A)->bool)->int`)))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    QBAR_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `{}:(A->bool)->bool`; `q:num`; `v:A->bool`;
                 `m:A->bool`; `f:A->A`] QBAR_DECOMPOSITION_LOCAL_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th])) THEN
  MATCH_MP_TAC UNIPOTENT_LOCAL_CONDITION THEN
  MAP_EVERY EXISTS_TAC [`f:A->A`; `q:num`; `s:(A->A)->bool`;
                        `pr:num->((A->A)->bool)->int`] THEN
  ASM_REWRITE_TAC[]);;

let STRICT_ORDINARY_KERNEL_CONDITION_AXIOMS = prove
 (`!(Gv:E group) topv (k:K ring) rb (l:L ring) (pl:L->K) N (psi:E->L) s.
        topological_group Gv topv /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        N SUBSET group_carrier Gv /\
        (!g. g IN group_carrier Gv ==> psi g IN ring_carrier l) /\
        s IN N /\ ~(pl(psi s) = ring_1 k) /\
        strict_ordinary_condition (group_carrier Gv) N psi (k,pl,(I:K->K)) rb
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_residue_field Gv 2 k rb (l,pl)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_joint Gv 2 k rb (l,pl)
              (\(x:C ring#(L->C)#(C->K)) (rho:E->(num->C)->num->C).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:B ring#(L->B)#(B->K)) (rho:E->(num->B)->num->B).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_pushforward Gv 2 k rb (l,pl)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:B ring#(L->B)#(B->K)) (rho:E->(num->B)->num->B).
                 strict_ordinary_condition (group_carrier Gv) N psi x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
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
  REPEAT CONJ_TAC THEN
  (FIRST [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ;
          MATCH_MP_TAC LIFT_CONDITION_JOINT_CONJ;
          MATCH_MP_TAC LIFT_CONDITION_RESIDUE_FIELD_CONJ;
          MATCH_MP_TAC LIFT_CONDITION_PUSHFORWARD_CONJ] THEN
   REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
    [FIRST [MATCH_MP_TAC STRICT_ORDINARY_CONDITION_STRICT;
            MATCH_MP_TAC STRICT_ORDINARY_CONDITION_RESIDUE_FIELD;
            MATCH_MP_TAC STRICT_ORDINARY_CONDITION_JOINT THEN
            EXISTS_TAC `s:E`;
            MATCH_MP_TAC STRICT_ORDINARY_CONDITION_PUSHFORWARD] THEN
     ASM_REWRITE_TAC[SUBSET_REFL];
     FIRST [MATCH_ACCEPT_TAC KERNEL_CONDITION_STRICT;
            MATCH_MP_TAC KERNEL_CONDITION_JOINT;
            MATCH_MP_TAC KERNEL_CONDITION_RESIDUE_FIELD;
            MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD] THEN
     ASM_REWRITE_TAC[]]));;

let UNIPOTENT_KERNEL_CONDITION_AXIOMS = prove
 (`!(Gv:E group) topv (k:K ring) rb (l:L ring) (pl:L->K) N.
        topological_group Gv topv /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        N SUBSET group_carrier Gv /\
        (!g. g IN N
             ==> module_charpoly k (free_module k {i | i < 2}) (rb g) =
                 poly_pow k (poly_sub k (poly_var k one)
                                        (poly_const k (ring_1 k))) 2)
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 unipotent_condition 2 N x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_residue_field Gv 2 k rb (l,pl)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 unipotent_condition 2 N x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_joint Gv 2 k rb (l,pl)
              (\(x:C ring#(L->C)#(C->K)) (rho:E->(num->C)->num->C).
                 unipotent_condition 2 N x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 unipotent_condition 2 N x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:B ring#(L->B)#(B->K)) (rho:E->(num->B)->num->B).
                 unipotent_condition 2 N x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            lift_condition_pushforward Gv 2 k rb (l,pl)
              (\(x:A ring#(L->A)#(A->K)) (rho:E->(num->A)->num->A).
                 unipotent_condition 2 N x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)
              (\(x:B ring#(L->B)#(B->K)) (rho:E->(num->B)->num->B).
                 unipotent_condition 2 N x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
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
  REPEAT CONJ_TAC THEN
  (FIRST [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ;
          MATCH_MP_TAC LIFT_CONDITION_JOINT_CONJ;
          MATCH_MP_TAC LIFT_CONDITION_RESIDUE_FIELD_CONJ;
          MATCH_MP_TAC LIFT_CONDITION_PUSHFORWARD_CONJ] THEN
   REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
    [FIRST [MATCH_MP_TAC UNIPOTENT_CONDITION_STRICT;
            MATCH_MP_TAC UNIPOTENT_CONDITION_RESIDUE_FIELD;
            MATCH_MP_TAC UNIPOTENT_CONDITION_JOINT;
            MATCH_MP_TAC UNIPOTENT_CONDITION_PUSHFORWARD] THEN
     ASM_REWRITE_TAC[];
     FIRST [MATCH_ACCEPT_TAC KERNEL_CONDITION_STRICT;
            MATCH_MP_TAC KERNEL_CONDITION_JOINT;
            MATCH_MP_TAC KERNEL_CONDITION_RESIDUE_FIELD;
            MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD] THEN
     ASM_REWRITE_TAC[]]));;
