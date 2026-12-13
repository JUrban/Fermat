(* ========================================================================= *)
(* The flat deformation condition. flat_condition (r,w) u n is a condition   *)
(* of the type of defcondbase.ml on lifts rho over Artinian local algebras   *)
(* (a,h,p): the module a^n with the action rho of G = galois_group(r,w) u is *)
(* a flat Galois module over r (finflat.ml's flat_galois_module). For the    *)
(* local condition at p, r is the DVR of a prime P of Q-bar in the           *)
(* decomposition field, w is Q-bar and G is the decomposition group D_P;     *)
(* Library/galois.ml's GALOIS_GROUP_SUBFIELD_GENERATED_IMAGE identifies      *)
(* galois_group(r,w) u with the Galois group of the fraction field of r, and *)
(* galrep.ml gives its Krull topology                                        *)
(* (KRULL_TOPOLOGY_SUBFIELD_GENERATED_IMAGE) and the continuous restriction  *)
(* D_P -> G_{Q,S} (GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS),  *)
(* through which restriction_condition consumes the condition. The condition *)
(* is invariant under strict equivalence (FLAT_CONDITION_STRICT) and holds   *)
(* over every copy of the residue field when rb is flat                      *)
(* (FLAT_CONDITION_RESIDUE_FIELD), both by isomorphism invariance            *)
(* (FLAT_GALOIS_MODULE_ISOMORPHIC). Over a PID with the descent hypothesis,  *)
(* the closure laws of flat Galois modules in finflat.ml (finite products,   *)
(* monomorphic preimages and epimorphic images) give the joint axiom         *)
(* (FLAT_CONDITION_JOINT) and, when the residue field k is finite, the       *)
(* pushforward axiom (FLAT_CONDITION_PUSHFORWARD).                           *)
(* ========================================================================= *)

needs "FLT/finflat.ml";;
needs "FLT/defcondbase.ml";;

(* ------------------------------------------------------------------------- *)
(* The condition and its first two axioms. flat_condition (r,w) u n (a,h,p)  *)
(* rho: FST(free_module a {i | i < n}), with the action rho, is a flat       *)
(* Galois module over r. A strict equivalence of lifts is a module           *)
(* isomorphism compatible with the actions, so the condition is invariant    *)
(* under it (FLAT_CONDITION_STRICT). When the residue map p is injective it  *)
(* is an isomorphism a ~= k, and residue_vector n p is an isomorphism of a^n *)
(* onto k^n carrying rho to rb, so the condition holds when rb is flat       *)
(* (FLAT_CONDITION_RESIDUE_FIELD). The hypotheses mention only r, w, u, n, k *)
(* and rb, as D1 instantiates the condition at several coefficient types.    *)
(* ------------------------------------------------------------------------- *)

let flat_condition = new_definition
 `flat_condition (r:R ring,w:W ring) (u:R->W) n (a:A ring,h:L->A,p:A->K)
                 (rho:(W->W)->(num->A)->num->A) <=>
        flat_galois_module (r,w) u (FST(free_module a {i | i < n})) rho`;;

let FLAT_CONDITION_STRICT = prove
 (`!(r:R ring) (w:W ring) u n (k:K ring) rb (l:L ring) (pl:L->K).
        ring_homomorphism(r,w) u
        ==> lift_condition_strict (galois_group(r,w) u) n k rb (l,pl)
              (flat_condition (r,w) u n:
               A ring#(L->A)#(A->K)->((W->W)->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_strict; flat_condition;
              strictly_equivalent_lifts] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `w:W ring`; `u:R->W`;
                 `FST(free_module (a:A ring) {i:num | i < n})`;
                 `rho:(W->W)->(num->A)->num->A`;
                 `FST(free_module (a:A ring) {i:num | i < n})`;
                 `rho':(W->W)->(num->A)->num->A`; `f:(num->A)->num->A`]
    FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_ISOMORPHISM_GEN]) THEN
  ASM_SIMP_TAC[]);;

let FLAT_CONDITION_RESIDUE_FIELD = prove
 (`!(r:R ring) (w:W ring) u n (k:K ring) rb (l:L ring) (pl:L->K).
        ring_homomorphism(r,w) u /\
        flat_galois_module (r,w) u (FST(free_module k {i | i < n})) rb
        ==> lift_condition_residue_field (galois_group(r,w) u) n k rb (l,pl)
              (flat_condition (r,w) u n:
               A ring#(L->A)#(A->K)->((W->W)->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_residue_field; flat_condition] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_epimorphism(a:A ring,k:K ring) p` ASSUME_TAC THENL
   [ASM_SMT_TAC[artinian_local_algebra; residue_map]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(free_module a {i:num | i < n}),
                        FST(free_module k {i:num | i < n}))
                       (residue_vector n (p:A->K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n:num`; `a:A ring`; `k:K ring`; `p:A->K`]
      RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
    ALL_TAC] THEN
  (SUBGOAL_THEN
   `group_isomorphism (FST(free_module a {i:num | i < n}),
                       FST(free_module k {i:num | i < n}))
                      (residue_vector n (p:A->K))`
  MP_TAC THENL
   [(ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN CONJ_TAC) THENL
     [((MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM]) THEN
      (X_GEN_TAC `y:num->K` THEN STRIP_TAC) THEN
      (SUBGOAL_THEN
   `!i. i < n ==> ?x. x IN ring_carrier a /\ (p:A->K) x = (y:num->K) i`
  MP_TAC THENL
       [(X_GEN_TAC `i:num` THEN DISCH_TAC) THEN (SUBGOAL_THEN `(y:num->K) i IN
           IMAGE (p:A->K) (ring_carrier a)` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]]);
        (DISCH_THEN(X_CHOOSE_TAC `c:num->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `RESTRICTION {i:num | i < n} (c:num->A)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[residue_vector; FUN_EQ_THM; RESTRICTION; o_THM;
                IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM; IN]) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]])]));
      (REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; RESIDUE_VECTOR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i:num < n` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM; IN]) THEN
    ASM_SMT_TAC[]])];
    (REWRITE_TAC[group_isomorphism; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `q:(num->K)->num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `w:W ring`; `u:R->W`;
                 `FST(free_module (k:K ring) {i:num | i < n})`;
                 `rb:(W->W)->(num->K)->num->K`;
                 `FST(free_module (a:A ring) {i:num | i < n})`;
                 `rho:(W->W)->(num->A)->num->A`; `q:(num->K)->num->A`]
    FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN
    EXISTS_TAC `residue_vector n (p:A->K)` THEN
    ASM_SMT_TAC[GROUP_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [deformation_lift]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MAP_EVERY X_GEN_TAC [`g:W->W`; `x:num->K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(q:(num->K)->num->A) x IN group_carrier(FST(free_module a {i:num | i < n}))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o
      check (fun th -> rand(concl th) = `q:(num->K)->num->A`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(q:(num->K)->num->A) (residue_vector n (p:A->K)
      ((rho:(W->W)->(num->A)->num->A) g (q x)))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!z. z IN s ==> (q:(num->K)->num->A)
                          (residue_vector n (p:A->K) z) = z`) (concl th))) THEN
    ASM_SIMP_TAC[]])]));;

(* ------------------------------------------------------------------------- *)
(* The pushforward and joint axioms. Let r be a PID and u: r -> w injective  *)
(* into a field w, with the descent hypothesis for galois_group(r,w) u.      *)
(* Joint: for f: d -> a and g: d -> b jointly injective, v |->               *)
(* (residue_vector n f v, residue_vector n g v) embeds d^n in a^n x b^n,     *)
(* equivariantly for rho and the pushforwards (PUSHFORWARD_MAP), so d^n is   *)
(* flat when a^n and b^n are (FLAT_CONDITION_JOINT, by                       *)
(* FLAT_GALOIS_MODULE_PROD and FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE).     *)
(* Pushforward along f: a -> b: when k is finite, so is b                    *)
(* (ARTINIAN_LOCAL_ALGEBRA_FINITE), and x |-> sum_{j in b} j (residue_vector *)
(* n f (x j)) maps the product of copies of a^n indexed by the elements of   *)
(* b, which is flat (FLAT_GALOIS_MODULE_PRODUCT), equivariantly onto b^n     *)
(* with the pushforward action (FLAT_CONDITION_PUSHFORWARD, by               *)
(* FLAT_GALOIS_MODULE_EPIMORPHIC_IMAGE). It is a module map over a by        *)
(* MODULE_HOMOMORPHISM_GROUP_SUM, onto b^n through indicator vectors, and    *)
(* equivariant because pushforward_map is b-linear.                          *)
(* ------------------------------------------------------------------------- *)

let FLAT_CONDITION_JOINT = prove
 (`!(r:R ring) (w:W ring) u n (k:K ring) rb (l:L ring) (pl:L->K).
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p)
        ==> lift_condition_joint (galois_group(r,w) u) n k rb (l,pl)
              (flat_condition (r,w) u n:
               D ring#(L->D)#(D->K)->((W->W)->(num->D)->num->D)->bool)
              (flat_condition (r,w) u n:
               A ring#(L->A)#(A->K)->((W->W)->(num->A)->num->A)->bool)
              (flat_condition (r,w) u n:
               B ring#(L->B)#(B->K)->((W->W)->(num->B)->num->B)->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[lift_condition_joint; flat_condition] THEN
  MAP_EVERY X_GEN_TAC
   [`d:D ring`; `hd:L->D`; `pd:D->K`; `a:A ring`; `ha:L->A`; `pa:A->K`;
    `b:B ring`; `hb:L->B`; `pb:B->K`; `f:D->A`; `g:D->B`;
    `rho:(W->W)->(num->D)->num->D`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [deformation_lift] o
    check (fun th -> concl th =
      `deformation_lift (galois_group(r:R ring,w:W ring) (u:R->W)) n
         (k:K ring) rb (d:D ring) (pd:D->K)
         (rho:(W->W)->(num->D)->num->D)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MATCH_MP_TAC(INST_TYPE [`:R`,`:A`; `:W`,`:D`; `:num->D`,`:W`;
                          `:(num->A)#(num->B)`,`:V`]
    FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  MAP_EVERY EXISTS_TAC
   [`prod_group (FST(free_module (a:A ring) {i:num | i < n}))
                (FST(free_module (b:B ring) {i:num | i < n}))`;
    `\s (x,y). pushforward_lift n (d:D ring) (a:A ring) (f:D->A)
                 (rho:(W->W)->(num->D)->num->D) s x,
               pushforward_lift n d (b:B ring) (g:D->B) rho s y`;
    `\v. residue_vector n (f:D->A) v,residue_vector n (g:D->B) v`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FLAT_GALOIS_MODULE_PROD THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM_PAIRED; ETA_AX] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`n:num`; `d:D ring`; `a:A ring`; `f:D->A`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
      MP_TAC(ISPECL [`n:num`; `d:D ring`; `b:B ring`; `g:D->B`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
      REWRITE_TAC[PAIR_EQ; RESIDUE_VECTOR_EQ; CARRIER_FREE_MODULE;
                  IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:num->D`; `y:num->D`] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i:num < n` THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `f:D->A`)) (concl th) &&
          can (find_term ((=) `g:D->B`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM; IN]) THEN
        ASM_SMT_TAC[]]];
    MAP_EVERY X_GEN_TAC [`s:W->W`; `v:num->D`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[PAIR_EQ; pushforward_lift] THEN
    SUBGOAL_THEN
     `module_homomorphism (d:D ring)
        (free_module d {i:num | i < n},free_module d {i | i < n})
        ((rho:(W->W)->(num->D)->num->D) s)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module] o
        check (fun th -> can (term_match []
          `group_module (d:D ring) G' M' (rho:(W->W)->(num->D)->num->D)`)
          (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`; `d:D ring`; `a:A ring`; `f:D->A`;
                   `(rho:(W->W)->(num->D)->num->D) s`] PUSHFORWARD_MAP) THEN
    MP_TAC(ISPECL [`n:num`; `d:D ring`; `b:B ring`; `g:D->B`;
                   `(rho:(W->W)->(num->D)->num->D) s`] PUSHFORWARD_MAP) THEN
    ASM_SIMP_TAC[]]);;

let FLAT_CONDITION_PUSHFORWARD = prove
 (`!(r:R ring) (w:W ring) u n (k:K ring) rb (l:L ring) (pl:L->K).
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(ring_carrier k)
        ==> lift_condition_pushforward (galois_group(r,w) u) n k rb (l,pl)
              (flat_condition (r,w) u n:
               A ring#(L->A)#(A->K)->((W->W)->(num->A)->num->A)->bool)
              (flat_condition (r,w) u n:
               B ring#(L->B)#(B->K)->((W->W)->(num->B)->num->B)->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[lift_condition_pushforward; flat_condition] THEN
  MAP_EVERY X_GEN_TAC
   [`a:A ring`; `h:L->A`; `p:A->K`; `b:B ring`; `h':L->B`; `p':B->K`;
    `f:A->B`; `rho:(W->W)->(num->A)->num->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `FINITE(ring_carrier(b:B ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_FINITE THEN
    MAP_EVERY EXISTS_TAC
     [`l:L ring`; `k:K ring`; `pl:L->K`; `h':L->B`; `p':B->K`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [deformation_lift] o
    check (fun th -> concl th =
      `deformation_lift (galois_group(r:R ring,w:W ring) (u:R->W)) n
         (k:K ring) rb (a:A ring) (p:A->K)
         (rho:(W->W)->(num->A)->num->A)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:R ring`; `w:W ring`; `u:R->W`; `ring_carrier(b:B ring)`;
                 `\j:B. FST(free_module (a:A ring) {i:num | i < n})`;
                 `\j:B. (rho:(W->W)->(num->A)->num->A)`]
    FLAT_GALOIS_MODULE_PRODUCT) THEN
  ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (a:A ring)
      (FST(free_module (b:B ring) {i:num | i < n}),
       \c. SND(free_module b {i:num | i < n}) ((f:A->B) c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                   `FST(free_module (b:B ring) {i:num | i < n})`;
                   `SND(free_module (b:B ring) {i:num | i < n})`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j v. j IN ring_carrier b /\
          v IN group_carrier(FST(free_module (a:A ring) {i:num | i < n}))
          ==> SND(free_module b {i:num | i < n}) j
                (residue_vector n (f:A->B) v) IN
              group_carrier(FST(free_module (b:B ring) {i:num | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
     (ISPECL [`b:B ring`; `{i:num | i < n}`] MODULE_FREE_MODULE)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
      RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:R`,`:A`; `:W`,`:D`; `:B->num->A`,`:V`;
                          `:num->B`,`:W`]
    FLAT_GALOIS_MODULE_EPIMORPHIC_IMAGE) THEN
  MAP_EVERY EXISTS_TAC
   [`product_group (ring_carrier(b:B ring))
      (\j:B. FST(free_module (a:A ring) {i:num | i < n}))`;
    `\g x. RESTRICTION (ring_carrier(b:B ring))
             (\j:B. (rho:(W->W)->(num->A)->num->A) g ((x:B->num->A) j))`;
    `\x:B->num->A.
       group_sum (FST(free_module (b:B ring) {i:num | i < n})) (ring_carrier b)
         (\j. SND(free_module b {i:num | i < n}) j
                (residue_vector n (f:A->B) (x j)))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `module_homomorphism (a:A ring)
        (sum_module (ring_carrier(b:B ring))
           (\j:B. free_module a {i:num | i < n}),
         (FST(free_module (b:B ring) {i:num | i < n}),
          \c. SND(free_module b {i:num | i < n}) ((f:A->B) c)))
        (\x. group_sum (FST(free_module b {i:num | i < n})) (ring_carrier b)
               (\j. (\j v. SND(free_module b {i:num | i < n}) j
                             (residue_vector n f v)) j (x j)))`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_SUM THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
      X_GEN_TAC `j:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                     `FST(free_module (b:B ring) {i:num | i < n})`;
                     `SND(free_module (b:B ring) {i:num | i < n})`;
                     `FST(free_module (b:B ring) {i:num | i < n})`;
                     `SND(free_module (b:B ring) {i:num | i < n})`;
                     `SND(free_module (b:B ring) {i:num | i < n}) j`]
        MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
      ASM_SIMP_TAC[PAIR; MODULE_HOMOMORPHISM_SCALAR_GEN;
                   MODULE_FREE_MODULE] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(\v. SND(free_module (b:B ring) {i:num | i < n}) j
               (residue_vector n (f:A->B) v)) =
        SND(free_module b {i:num | i < n}) j o residue_vector n f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(FST(free_module (b:B ring) {i:num | i < n}),
         \c. SND(free_module b {i:num | i < n}) ((f:A->B) c))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; product_module] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!z i. (!j. j IN ring_carrier b
                 ==> (z:B->num->B) j IN
                     group_carrier
                      (FST(free_module (b:B ring) {i:num | i < n}))) /\
            i < n
            ==> group_sum (FST(free_module b {i:num | i < n}))
                          (ring_carrier b) z i =
                ring_sum b (ring_carrier b) (\j. z j i)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`FST(free_module (b:B ring) {i:num | i < n})`;
                     `ring_additive_group (b:B ring)`; `\x:num->B. x i`;
                     `ring_carrier(b:B ring)`; `z:B->num->B`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[FREE_MODULE; ABELIAN_SUM_GROUP;
                  ABELIAN_RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL [`\i:num. ring_additive_group(b:B ring)`;
                     `{i:num | i < n}`; `i:num`]
        GROUP_EPIMORPHISM_SUM_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[group_epimorphism] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_homomorphism")) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:num->B` THEN DISCH_TAC THEN
    ABBREV_TAC
     `ind = \j:B. RESTRICTION {i:num | i < n}
                   (\i. if (y:num->B) i = j then ring_1 (a:A ring)
                        else ring_0 a)` THEN
    SUBGOAL_THEN
     `(!j:B. (ind:B->num->A) j IN
             group_carrier(FST(free_module (a:A ring) {i:num | i < n}))) /\
      (!j i. i < n
             ==> (ind:B->num->A) j i =
                 if (y:num->B) i = j then ring_1 a else ring_0 a)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ind" THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM; CARRIER_FREE_MODULE] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      GEN_TAC THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION (ring_carrier(b:B ring)) (ind:B->num->A)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT]] THEN
    SUBGOAL_THEN
     `group_sum (FST(free_module (b:B ring) {i:num | i < n})) (ring_carrier b)
        (\j. SND(free_module b {i:num | i < n}) j
               (residue_vector n (f:A->B)
                 (RESTRICTION (ring_carrier b) (ind:B->num->A) j))) =
      group_sum (FST(free_module b {i:num | i < n})) (ring_carrier b)
        (\j. SND(free_module b {i:num | i < n}) j
               (residue_vector n f (ind j)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{i:num | i < n}` THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `(y:num->B) IN
        group_carrier(FST(free_module (b:B ring) {i:num | i < n}))` THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; IN];
      MP_TAC(ISPECL [`FST(free_module (b:B ring) {i:num | i < n})`;
                     `ring_carrier(b:B ring)`;
                     `\j. SND(free_module (b:B ring) {i:num | i < n}) j
                            (residue_vector n (f:A->B) ((ind:B->num->A) j))`]
        GROUP_SUM) THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; IN];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`\j. SND(free_module (b:B ring) {i:num | i < n}) j
             (residue_vector n (f:A->B) ((ind:B->num->A) j))`; `i:num`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_sum:B ring->(B->bool)->(B->B)->B`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE; residue_vector] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; o_THM] THEN
    SUBGOAL_THEN `(y:num->B) i IN ring_carrier b` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:num->B) IN
        group_carrier(FST(free_module (b:B ring) {i:num | i < n}))` THEN
      ASM_SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum b (ring_carrier b)
        (\j. if j = (y:num->B) i then y i else ring_0 b)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `(y:num->B) i = j` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                                       MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th ->
        concl th = `ring_homomorphism(a:A ring,b:B ring) f`)) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`s:W->W`; `x:B->num->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[pushforward_lift] THEN
    SUBGOAL_THEN
     `module_homomorphism (a:A ring)
        (free_module a {i:num | i < n},free_module a {i | i < n})
        ((rho:(W->W)->(num->A)->num->A) s)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module] o
        check (fun th -> can (term_match []
          `group_module (a:A ring) G' M' (rho:(W->W)->(num->A)->num->A)`)
          (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`;
                   `(rho:(W->W)->(num->A)->num->A) s`] PUSHFORWARD_MAP) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. j IN ring_carrier b
          ==> (x:B->num->A) j IN
              group_carrier(FST(free_module (a:A ring) {i:num | i < n}))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:B->num->A) IN
        group_carrier(product_group (ring_carrier(b:B ring))
                       (\j. FST(free_module (a:A ring) {i:num | i < n})))` THEN
      SIMP_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(free_module (b:B ring) {i:num | i < n})`;
      `FST(free_module (b:B ring) {i:num | i < n})`;
      `pushforward_map n (a:A ring) (b:B ring) (f:A->B)
         ((rho:(W->W)->(num->A)->num->A) s)`;
      `ring_carrier(b:B ring)`;
      `\j. SND(free_module (b:B ring) {i:num | i < n}) j
             (residue_vector n (f:A->B) ((x:B->num->A) j))`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[FREE_MODULE; ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    SUBGOAL_THEN
     `residue_vector n (f:A->B) ((x:B->num->A) j) IN
      group_carrier(FST(free_module (b:B ring) {i:num | i < n}))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                      FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;
