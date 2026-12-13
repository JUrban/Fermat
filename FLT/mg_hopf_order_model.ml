(* ========================================================================= *)
(* THE MODEL OF A HOPF ORDER, AND HOPF ORDERS FROM A PLACE TO Z_(p).         *)
(*                                                                           *)
(* Two theorems of FLT/flatrep.ml end in the bare flat_galois_module         *)
(* and so lose the lattice of functions that their proofs construct:         *)
(* FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA builds a Hopf algebra on the ring of  *)
(* the lattice and FLAT_GALOIS_MODULE_OF_PLACE builds the lattice over Z_(p) *)
(* from one over the valuation ring of a decomposition field. Here both are  *)
(* stated so that the lattice comes out, in the vocabulary of                *)
(* FLT/hopforders.ml (hopf_order (r,w) u M m B), and with it every           *)
(* congruence that holds for the elements of the lattice. The two theorems   *)
(* of flatrep.ml are corollaries of the ones here.                           *)
(*                                                                           *)
(*  - HOPF_ORDER_MODEL: for a Hopf order B of a finite group M over a        *)
(*    principal ideal domain r inside a field w, with Galois descent to r,   *)
(*    the ring s of B (subring_generated (product_ring (group_carrier M)     *)
(*    (\x. w)) B, with the constants as structure map) carries a Hopf        *)
(*    algebra (d,e,i) over r that is finite and flat, and cocommutative when *)
(*    M is abelian; the evaluations x |-> (f |-> f x) are a group            *)
(*    isomorphism from M onto its points in w, equivariant for the Galois    *)
(*    group; the counit is the evaluation at the unit: u (e f) = f 1.        *)
(*  - HOPF_ORDER_MODEL_CONGRUENT: the same for abelian M with the inverse    *)
(*    isomorphism f from the points onto M, and a congruence clause: if      *)
(*    f x - f 1 lies in a set mm for every f in B and every x of M with      *)
(*    pm x, then every point q with pm (f q) has q z - u (e z) in mm for all *)
(*    z of s. (For a place over p, pm the kernel of a reduction map and mm   *)
(*    the maximal ideal: the points over the kernel are congruent to the     *)
(*    counit. The two Hopf orders of a group of order two over Z_(2), all    *)
(*    functions and the functions with f y = f 1 modulo 2, have the same     *)
(*    flat_galois_module statement; the clause tells them apart.)            *)
(*  - HOPF_ORDER_OF_PLACE: for a field k of characteristic 0, Galois over    *)
(*    its prime field, a valuation ring v of k with maximal ideal m over a   *)
(*    prime p, and a finite group M at finite level on which the Galois      *)
(*    group acts by homomorphisms: if S is a Hopf order of M over the        *)
(*    valuation ring of the decomposition field of (v,m), then the elements  *)
(*    of S that are equivariant for the whole Galois group form a Hopf order *)
(*    over Z_(p) (rat_localized_at k p). It is a part of S, so it inherits   *)
(*    every congruence of S. M need not be abelian.                          *)
(*  - HOPF_ORDER_OF_PLACE_MODEL: the two together: from a Hopf order over    *)
(*    the valuation ring of the decomposition field with a congruence clause *)
(*    to a finite flat cocommutative Hopf algebra over Z_(p) with the        *)
(*    clause, the whole Galois group acting on its points.                   *)
(*                                                                           *)
(* The proofs. HOPF_ORDER_MODEL and HOPF_ORDER_OF_PLACE repeat the proofs of *)
(* FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA and FLAT_GALOIS_MODULE_OF_PLACE with  *)
(* a new head and a new end. In the first the Hopf algebra (d by the unique  *)
(* tensor with the values f (x y), e by descent of f 1, i by f (x^-1)) is    *)
(* kept instead of being passed to FLAT_GALOIS_MODULE_ANY_TYPE, and "M       *)
(* abelian" is used for cocommutativity only. In the second the lattice S is *)
(* an antecedent instead of coming from                                      *)
(* FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA, and the end proves the seven     *)
(* clauses of hopf_order for the equivariant part instead of applying        *)
(* FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA to it. The middle of each proof only  *)
(* adds assumptions; it runs under HIDE_GOAL_TAC, which replaces the goal by *)
(* a fresh boolean variable while a tactic runs, so that the rewriting steps *)
(* of the middle cannot touch the longer conclusions.                        *)
(*                                                                           *)
(* HIDE_GOAL_TAC is a general tactical.                                      *)
(*                                                                           *)
(* The file needs FLT/hopforders.ml only; its text is read with num on       *)
(* top, then real, then int, and the interface and type_invention_error are  *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_hopf_order_model_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/hopforders.ml";;
type_invention_error := true;;

let mg_hopf_order_model_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* HIDE_GOAL_TAC tac runs tac on the given assumptions with a fresh boolean  *)
(* variable in the place of the goal; tac must leave exactly one subgoal,    *)
(* with that variable as its conclusion; the result is the given goal under  *)
(* the assumptions of that subgoal. So a tactic that only adds assumptions   *)
(* can be replayed under another goal without rewriting it. (Justification:  *)
(* from A' |- w get A', w ==> v |- v, then A, w ==> v |- v by the            *)
(* justification of tac, and A |- w by instantiating v to w. The variables   *)
(* that tac chooses must not be free in the goal.)                           *)
(* ------------------------------------------------------------------------- *)

let (HIDE_GOAL_TAC:tactic->tactic) =
  fun tac (asl,w) ->
    let v = genvar bool_ty in
    let (mvs,inst),gls,just = tac (asl,v) in
    match gls with
      [asl',w'] when w' = v ->
        (mvs,inst),[asl',w],
        (fun i ths ->
           match ths with
             [th] ->
               let w0 = concl th in
               let imp = mk_imp(w0,v) in
               let th1 = just i [MP (ASSUME imp) th] in
               MP (INST [w0,v] (DISCH imp th1)) (DISCH w0 (ASSUME w0))
           | _ -> failwith "HIDE_GOAL_TAC: justification")
    | _ -> failwith "HIDE_GOAL_TAC: the tactic must leave one goal";;

(* ------------------------------------------------------------------------- *)
(* The model of a Hopf order: the ring of the order is a finite flat Hopf    *)
(* algebra whose points are the group, through the evaluations. The proof is *)
(* that of FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA (flatrep.ml) up to its last   *)
(* step, which there forgets the algebra.                                    *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_MODEL = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g)) /\
        hopf_order (r,w) u M m B
        ==> ?d e i.
              hopf_algebra
               (r,subring_generated
                    (product_ring (group_carrier M) (\x. w)) B)
               (\a. RESTRICTION (group_carrier M) (\x. u a)) (d,e,i) /\
              (abelian_group M
               ==> hopf_cocommutative
                    (r,subring_generated
                         (product_ring (group_carrier M) (\x. w)) B)
                    (\a. RESTRICTION (group_carrier M) (\x. u a)) d) /\
              finite_algebra
               (r,subring_generated
                    (product_ring (group_carrier M) (\x. w)) B)
               (\a. RESTRICTION (group_carrier M) (\x. u a)) /\
              flat_algebra
               (r,subring_generated
                    (product_ring (group_carrier M) (\x. w)) B)
               (\a. RESTRICTION (group_carrier M) (\x. u a)) /\
              group_isomorphism
               (M,
                hopf_point_group
                 (r,subring_generated
                      (product_ring (group_carrier M) (\x. w)) B,w)
                 ((\a. RESTRICTION (group_carrier M) (\x. u a)),u) (d,e,i))
               (\x. RESTRICTION B (\f. f x)) /\
              (!f. f IN B
                   ==> e f IN ring_carrier r /\ u(e f) = f(group_id M)) /\
              (!g x. g IN group_carrier(galois_group(r,w) u) /\
                     x IN group_carrier M
                     ==> hopf_point_action
                          (subring_generated
                            (product_ring (group_carrier M) (\x. w)) B) g
                          (RESTRICTION B (\f. f x)) =
                         RESTRICTION B (\f. f(m g x)))`,
  let DCHAR_TAC =
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = rand(snd(strip_forall(concl th))) in
       is_eq c && is_comb(lhs c) &&
       rator(lhs c) = `d:(V->W)->((V->W)#(V->W)->A)->bool`))) in
  let LIFT_TAC =
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `(x:V) IN group_carrier M`)
            (ASSUME `(y:V) IN group_carrier M`)))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_ring_lift")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_homomorphism")) (concl th))) in
  let POINTWISE_TAC i =
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(i(MATCH_MP th
      (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`))))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "RESTRICTION")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_mul")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_add")) (concl th))) in
  let DPROP_TAC =
    FIRST_ASSUM((fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(g:V->W) IN B`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t ->
          t = `d:(V->W)->((V->W)#(V->W)->A)->bool`)) (concl th) &&
        not(is_eq(rand(snd(strip_forall(concl th))))))) THEN
    REPEAT STRIP_TAC in
  let ECHAR_TAC =
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = rand(snd(strip_forall(concl th))) in
       is_eq c && is_comb(lhs c) && rator(lhs c) = `e:(V->W)->A`))) in
  let EPROP_TAC tm =
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME tm))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `e:(V->W)->A`)) (concl th) &&
        not(is_imp(rand(snd(strip_forall(concl th))))))) in
  REPEAT GEN_TAC THEN PURE_REWRITE_TAC[hopf_order] THEN
  ABBREV_TAC `P = product_ring (group_carrier M) (\x:V. (w:W ring))` THEN
  ABBREV_TAC `s = subring_generated (P:(V->W) ring) B` THEN
  ABBREV_TAC `h = \a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)` THEN
  STRIP_TAC THEN
  HIDE_GOAL_TAC(
  ABBREV_TAC `ev = \x:V. RESTRICTION B (\f:V->W. f x)` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `ring_carrier(s:(V->W) ring) = B` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `B SUBSET ring_carrier(P:(V->W) ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,s:(V->W) ring) h` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
      EXPAND_TAC "h" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; ETA_AX];
      EXPAND_TAC "h" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> (ev:V->(V->W)->W) x IN
            hopf_points (r:A ring,s,w) (h,u:A->W)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
    REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `\f:V->W. f x` THEN
      ASM_SIMP_TAC[RESTRICTION] THEN EXPAND_TAC "s" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      EXPAND_TAC "P" THEN
      MP_TAC(ISPECL [`\x:V. (w:W ring)`; `group_carrier(M:V group)`; `x:V`]
        RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\
          (ev:V->(V->W)->W) x = ev y
          ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `f:V->W` o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `ev:V->(V->W)->W`)) THEN
    EXPAND_TAC "ev" THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN B /\ g IN B
          ==> ring_mul (s:(V->W) ring) f g =
              RESTRICTION (group_carrier M) (\x:V. ring_mul w (f x) (g x)) /\
              ring_add s f g =
              RESTRICTION (group_carrier M) (\x:V. ring_add w (f x) (g x))`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBRING_GENERATED; PRODUCT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (s:(V->W) ring) = RESTRICTION (group_carrier M) (\x:V. ring_0 w) /\
    ring_1 s = RESTRICTION (group_carrier M) (\x:V. ring_1 w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBRING_GENERATED; PRODUCT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:V->W. f IN B
             ==> EXTENSIONAL (group_carrier M) f /\
                 !x. x IN group_carrier M ==> f x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:V->W) IN ring_carrier(P:(V->W) ring)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "P" THEN
    REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN
    MESON_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `flat_algebra (r:A ring,s:(V->W) ring) h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[flat_algebra] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:(V->W) ring) h`]
      FLAT_MODULE_PID) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[algebra_module; module_torsion; FST; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM] THEN
    X_GEN_TAC `f:V->W` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(h:A->V->W) a IN B` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `a:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul (s:(V->W) ring) ((h:A->V->W) a) f =
        RESTRICTION (group_carrier M) (\x:V. ring_0 (w:W ring))` THEN
      ASM_SIMP_TAC[RESTRICTION_EXTENSION] THEN EXPAND_TAC "h" THEN
      ASM_SIMP_TAC[RESTRICTION] THEN DISCH_TAC THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(M:V group)` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; MESON[IN]
       `!s (f:V->W). f IN EXTENSIONAL s <=> EXTENSIONAL s f`] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(u:A->W) a IN ring_carrier w` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x:V. ring_0 (w:W ring)) IN B`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_0 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_0 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_0) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1(r:A ring)` THEN
      SUBGOAL_THEN `(h:A->V->W) (ring_1 r) IN B` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_1; RESTRICTION_EXTENSION] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
        EXPAND_TAC "h" THEN
        ASM_SIMP_TAC[RESTRICTION; RING_MUL_RZERO; RING_1;
                     MATCH_MP RING_HOMOMORPHISM_1
                      (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `h:A->V->W`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `h:A->V->W`; `b:(V->W)->bool`]
    MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:(V->W)->bool) SUBSET B` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_spanning (r:A ring,s:(V->W) ring) h b` THEN
    ASM_SIMP_TAC[ring_spanning];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier M /\ z IN B
          ==> (ev:V->(V->W)->W) x z = z x`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> ring_homomorphism(s:(V->W) ring,w:W ring)
              ((ev:V->(V->W)->W) x) /\
            !a. a IN ring_carrier r ==> ev x ((h:A->V->W) a) = (u:A->W) a`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_points")) (concl th))) THEN
    ASM_REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!f. f IN b ==> c f IN ring_carrier r) /\
        (!x. x IN group_carrier M
             ==> ring_sum w b (\f:V->W. ring_mul w ((u:A->W)(c f)) (f x)) =
                 ring_0 w)
        ==> !f. f IN b ==> c f = ring_0 (r:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(V->W)->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `s:(V->W) ring`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_sum")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!f. f IN b
          ==> ring_mul (s:(V->W) ring) ((h:A->V->W)((c:(V->W)->A) f)) f IN B`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(h:A->V->W)((c:(V->W)->A) f) IN B /\ f IN B`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ASM SET_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`s:(V->W) ring`; `(h:A->V->W)((c:(V->W)->A) f)`;
                     `f:V->W`] RING_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `z = ring_sum (s:(V->W) ring) b
            (\f. ring_mul s ((h:A->V->W)((c:(V->W)->A) f)) f)` THEN
    SUBGOAL_THEN `(z:V->W) IN B` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN
      MP_TAC(ISPECL [`s:(V->W) ring`; `b:(V->W)->bool`;
                     `\f. ring_mul (s:(V->W) ring)
                            ((h:A->V->W)((c:(V->W)->A) f)) f`] RING_SUM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(M:V group)` THEN
    FIRST_ASSUM((fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(z:V->W) IN B`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; MESON[IN]
     `!s (f:V->W). f IN EXTENSIONAL s <=> EXTENSIONAL s f`] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(z:V->W) x = (ev:V->(V->W)->W) x z` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_homomorphism")) (concl th))) THEN
    EXPAND_TAC "z" THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC RAND_CONV
       [SYM(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_var t && fst(dest_var t) = "c"))
          (concl th))) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(h:A->V->W)((c:(V->W)->A) f) IN B /\ f IN B`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ASM SET_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:V` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
    EXISTS_TAC `(m:(W->W)->V->V) (inverse g) y` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let b = snd(strip_forall(concl th)) in
       is_imp b && is_eq(rand b) && is_var(lhs(rand b)) &&
       type_of(lhs(rand b)) = `:V` &&
       can (find_term (fun t -> t = `B:(V->W)->bool`)) b))) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      concl th =
      `(g:W->W) IN group_carrier(galois_group(r:A ring,w:W ring) u)`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(b:(V->W)->bool) <= CARD(group_carrier(M:V group))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`;
                   `group_carrier(galois_group(r:A ring,w:W ring) u)`;
                   `m:(W->W)->V->V`; `group_carrier(M:V group)`;
                   `\(i:V->W) (x:V). i x`; `b:(V->W)->bool`]
      EQUIVARIANT_FUNCTIONS_INDEPENDENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
        REWRITE_TAC[GSYM ring_automorphism] THEN
        FIRST_ASSUM(MATCH_ACCEPT_TAC o
          MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
        MAP_EVERY X_GEN_TAC [`i:V->W`; `x:V`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(i:V->W) IN B` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM((fun th ->
          MP_TAC(MATCH_MP th (ASSUME `(i:V->W) IN B`))) o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(i:V->W) IN B` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[]];
      DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`w:W ring`; `\(i:V->W) (x:V). i x`;
                           `b:(V->W)->bool`; `group_carrier(M:V group)`]
        FUNCTIONS_INDEPENDENT_CARD_LE) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`i:V->W`; `x:V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:V->W) IN B` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(i:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> ring_homomorphism(tensor_ring (r,s,s) (h:A->V->W,h),w:W ring)
                (tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                   ((ev:V->(V->W)->W) x,ev y)) /\
              (!f. f IN B
                   ==> tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y)
                         (tensor_ring_inl (r,s,s) (h,h) f) = f x) /\
              (!f. f IN B
                   ==> tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y)
                         (tensor_ring_inr (r,s,s) (h,h) f) = f y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(y:V) IN group_carrier M`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "hopf_points")) (concl th))) THEN
    REWRITE_TAC[IN_HOPF_POINTS] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`; `w:W ring`;
                   `h:A->V->W`; `h:A->V->W`; `u:A->W`;
                   `(ev:V->(V->W)->W) x`; `(ev:V->(V->W)->W) y`]
      TENSOR_RING_LIFT) THEN
    ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z'. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
           z' IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
           (!x y. x IN group_carrier M /\ y IN group_carrier M
                  ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                        ((ev:V->(V->W)->W) x,ev y) z =
                      tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y) z')
           ==> z = z'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`; `w:W ring`;
                   `h:A->V->W`; `h:A->V->W`; `u:A->W`; `b:(V->W)->bool`;
                   `b:(V->W)->bool`;
                   `IMAGE (ev:V->(V->W)->W) (group_carrier M)`;
                   `IMAGE (ev:V->(V->W)->W) (group_carrier M)`]
      TENSOR_RING_POINTS_SEPARATE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL [`ev:V->(V->W)->W`; `group_carrier(M:V group)`]
        CARD_IMAGE_INJ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> ((ev:V->(V->W)->W) x = ev y <=> x = y)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z'. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
           z' IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
           (!x y. x IN group_carrier M /\ y IN group_carrier M
                  ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                        ((ev:V->(V->W)->W) x,ev y) z =
                      tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y) z')
           ==> ring_sub (tensor_ring (r,s,s) (h,h)) z z' =
               ring_0 (tensor_ring (r,s,s) (h,h))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    is_forall c &&
    (let b = snd(strip_forall c) in
     is_imp b &&
     (let q = rand b in
      (is_eq q && is_var(lhs q)) ||
      (is_forall q &&
       (let q' = snd(strip_forall q) in
        is_imp q' && is_eq(rand q') && is_comb(lhs(rand q')) &&
        is_var(rator(lhs(rand q')))))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`;
                 `h:A->V->W`; `h:A->V->W`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`;
                 `h:A->V->W`; `h:A->V->W`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN B
        ==> ?z. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
                !x y. x IN group_carrier M /\ y IN group_carrier M
                      ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                            ((ev:V->(V->W)->W) x,ev y) z =
                          f(group_mul M x y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_mul")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sum")) (concl th))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `f1:num->V->W`; `f2:num->V->W`] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `ring_sum (tensor_ring (r,s,s) (h:A->V->W,h)) {i | i < n}
        (\i. ring_mul (tensor_ring (r,s,s) (h,h))
               (tensor_ring_inl (r,s,s) (h,h) ((f1:num->V->W) i))
               (tensor_ring_inr (r,s,s) (h,h) ((f2:num->V->W) i)))` THEN
    REWRITE_TAC[RING_SUM] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `(x:V) IN group_carrier M`)
            (ASSUME `(y:V) IN group_carrier M`)))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_ring_lift")) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_mul")) (concl th)))) THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> tensor_ring_inl (r,s,s) (h:A->V->W,h) ((f1:num->V->W) i) IN
              ring_carrier(tensor_ring (r,s,s) (h,h)) /\
              tensor_ring_inr (r,s,s) (h,h) ((f2:num->V->W) i) IN
              ring_carrier(tensor_ring (r,s,s) (h,h))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:(V->W) ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `d = \f:V->W. @z. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
          !x y. x IN group_carrier M /\ y IN group_carrier M
                ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                      ((ev:V->(V->W)->W) x,ev y) z =
                    f(group_mul M x y)` THEN
  SUBGOAL_THEN
   `!f. f IN B
        ==> (d:(V->W)->((V->W)#(V->W)->A)->bool) f IN
            ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
            !x y. x IN group_carrier M /\ y IN group_carrier M
                  ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                        ((ev:V->(V->W)->W) x,ev y) (d f) =
                      f(group_mul M x y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN EXPAND_TAC "d" THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM((fun th -> ACCEPT_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(strip_forall(concl th)))) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_ring_lift")) (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. f IN B /\ z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
          (!x y. x IN group_carrier M /\ y IN group_carrier M
                 ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                       ((ev:V->(V->W)->W) x,ev y) z =
                     f(group_mul M x y))
          ==> (d:(V->W)->((V->W)#(V->W)->A)->bool) f = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tensor_ring (r,s,s) (h:A->V->W,h)`;
                   `(d:(V->W)->((V->W)#(V->W)->A)->bool) f`;
                   `z:((V->W)#(V->W)->A)->bool`]
      RING_SUB_EQ_0) THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t ->
          t = `d:(V->W)->((V->W)#(V->W)->A)->bool`)) (concl th) &&
        not(is_exists(rand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_sub")) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier (M:V group) /\ y IN group_carrier M
          ==> group_mul M x y IN group_carrier M`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h:A->V->W,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h)
      (d:(V->W)->((V->W)#(V->W)->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    REPEAT CONJ_TAC THENL
     [DCHAR_TAC THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_1];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
        ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      DPROP_TAC THEN DCHAR_TAC THEN REPEAT CONJ_TAC THENL
       [POINTWISE_TAC CONJUNCT2 THEN
        MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_ADD) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_ADD];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
        ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      DPROP_TAC THEN DCHAR_TAC THEN REPEAT CONJ_TAC THENL
       [POINTWISE_TAC CONJUNCT1 THEN
        MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_MUL) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
        ASM_SIMP_TAC[RESTRICTION]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->V->W) a IN B` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      DCHAR_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:(V->W) ring` THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        ASM_SIMP_TAC[] THEN EXPAND_TAC "h" THEN ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id M IN group_carrier(M:V group)` ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `group_id M IN group_carrier(M:V group)`))) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_homomorphism")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "tensor_ring_lift")) (concl th)))) THEN
  SUBGOAL_THEN `!y:V->W. y IN b ==> y IN B` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
      concl th = `(b:(V->W)->bool) SUBSET B`));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN B
        ==> ?c. (!y. y IN b ==> c y IN ring_carrier r) /\
                (z:V->W)(group_id M) =
                ring_sum w b (\y. ring_mul w ((u:A->W)(c y)) (y(group_id M)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `w:W ring`; `h:A->V->W`;
                   `u:A->W`; `b:(V->W)->bool`; `z:V->W`]
      HOPF_POINTS_SPANNING_EXPANSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(V->W)->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `z:V->W`)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(ev:V->(V->W)->W)(group_id M)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "hopf_points")) (concl th) &&
        can (find_term (fun t -> t = `z:V->W`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ev:V->(V->W)->W)(group_id M) z = (z:V->W)(group_id M)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `y:V->W` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC]  THEN
  SUBGOAL_THEN
   `!f. f IN B ==> (f:V->W)(group_id M) IN IMAGE (u:A->W) (ring_carrier r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FRACTION_IN_IMAGE THEN
    EXISTS_TAC `w:W ring` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:V->W)(group_id M) IN ring_carrier w` ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> MP_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(strip_forall(concl th)))) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "galois_group")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`f:V->W`; `g:W->W`; `group_id M:V`] o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 3 &&
          can (find_term (fun t -> t = `m:(W->W)->V->V`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID);
      ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:V->W`,`:K`] INTEGRAL_ELEMENT_FINITE_MODULE) THEN
    MAP_EVERY EXISTS_TAC [`b:(V->W)->bool`; `\q:V->W. q(group_id M)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:V->W) IN B` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_1(s:(V->W) ring)` o check (fun th ->
        is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))) &&
        can (find_term (fun t -> t = `b:(V->W)->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) IN B`
      (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION];
      X_GEN_TAC `j:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(j:V->W) IN B` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (s:(V->W) ring) f j` o
        check (fun th -> is_forall(concl th) &&
          is_exists(rand(snd(strip_forall(concl th)))) &&
          can (find_term (fun t -> t = `b:(V->W)->bool`)) (concl th))) THEN
      SUBGOAL_THEN `ring_mul (s:(V->W) ring) f j IN B` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `j:V->W`] RING_MUL) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(j:V->W) IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = \f:V->W. @a. a IN ring_carrier r /\ (u:A->W) a = f(group_id M)` THEN
  SUBGOAL_THEN
   `!f:V->W. f IN B
             ==> (e:(V->W)->A) f IN ring_carrier r /\
                 (u:A->W)(e f) = f(group_id M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN EXPAND_TAC "e" THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(f:V->W) IN B`) o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
        (concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f a. f IN B /\ a IN ring_carrier r /\ (u:A->W) a = f(group_id M)
          ==> (e:(V->W)->A) f = a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `e:(V->W)->A`)) (concl th) &&
        not(is_imp(rand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,r) (h:A->V->W,(\x:A. x)) (e:(V->W)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [ECHAR_TAC THEN REWRITE_TAC[RING_1] THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) IN B`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      EPROP_TAC `(f:V->W) IN B` THEN EPROP_TAC `(g:V->W) IN B` THEN
      ECHAR_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
      POINTWISE_TAC CONJUNCT2 THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_ADD) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
          (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
          (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "RESTRICTION")) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "ring_add")) (concl th))) THEN
        ASM_REWRITE_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      EPROP_TAC `(f:V->W) IN B` THEN EPROP_TAC `(g:V->W) IN B` THEN
      ECHAR_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
      POINTWISE_TAC CONJUNCT1 THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_MUL) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
          (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "RESTRICTION")) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "ring_add")) (concl th))) THEN
        ASM_REWRITE_TAC[RESTRICTION]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN ECHAR_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[];
        EXPAND_TAC "h" THEN ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `i = \f:V->W. RESTRICTION (group_carrier M) (\x. f(group_inv M x))` THEN
  SUBGOAL_THEN `!f:V->W. f IN B ==> (i:(V->W)->V->W) f IN B` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M ==> group_inv M x IN group_carrier(M:V group)`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s) (h:A->V->W,h) (i:(V->W)->V->W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) IN B`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "i" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:(V->W)->V->W) f IN B /\ i g IN B` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
        (CONJ (ASSUME `(i:(V->W)->V->W) f IN B`)
              (ASSUME `(i:(V->W)->V->W) g IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
        (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      EXPAND_TAC "i" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:(V->W)->V->W) f IN B /\ i g IN B` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (CONJ (ASSUME `(i:(V->W)->V->W) f IN B`)
              (ASSUME `(i:(V->W)->V->W) g IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      EXPAND_TAC "i" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      EXPAND_TAC "i" THEN EXPAND_TAC "h" THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> hopf_conv (r,s,w) (h:A->V->W,u:A->W)
                (d:(V->W)->((V->W)#(V->W)->A)->bool)
                ((ev:V->(V->W)->W) x) (ev y) =
              ev (group_mul M x y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[hopf_conv] THEN
    EXPAND_TAC "ev" THEN REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t ->
          t = `d:(V->W)->((V->W)#(V->W)->A)->bool`)) (concl th) &&
        not(is_eq(rand(snd(strip_forall(concl th))))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:V`; `y:V`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t ->
        t = `(d:(V->W)->((V->W)#(V->W)->A)->bool) f`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ev" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier M
        ==> (!f. f IN B
                 ==> ((u:A->W) o (e:(V->W)->A)) f =
                     (ev:V->(V->W)->W) (group_id M) f) /\
            (!f. f IN B
                 ==> (ev z o (i:(V->W)->V->W)) f = ev (group_inv M z) f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V` THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THENL
     [EPROP_TAC `(f:V->W) IN B` THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `(i:(V->W)->V->W) f IN B` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "i" THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier M
        ==> hopf_conv (r,s,w) (h:A->V->W,u:A->W)
              (d:(V->W)->((V->W)#(V->W)->A)->bool)
              ((u:A->W) o (e:(V->W)->A)) ((ev:V->(V->W)->W) z) = ev z /\
            hopf_conv (r,s,w) (h,u) d (ev z) (u o e) = ev z /\
            hopf_conv (r,s,w) (h,u) d (ev z o (i:(V->W)->V->W)) (ev z) =
            ev (group_id M) /\
            hopf_conv (r,s,w) (h,u) d (ev z) (ev z o i) = ev (group_id M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(z:V) IN group_carrier M`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `i:(V->W)->V->W`)) (concl th) &&
        can (find_term (fun t -> t = `e:(V->W)->A`)) (concl th))) THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,w) (h:A->V->W,u:A->W)
        (d:(V->W)->((V->W)#(V->W)->A)->bool) ((u:A->W) o (e:(V->W)->A)) =
      hopf_conv (r,s,w) (h,u) d ((ev:V->(V->W)->W) (group_id M)) /\
      (!q. hopf_conv (r,s,w) (h,u) d q (u o e) =
           hopf_conv (r,s,w) (h,u) d q (ev (group_id M))) /\
      hopf_conv (r,s,w) (h,u) d (ev z o (i:(V->W)->V->W)) =
      hopf_conv (r,s,w) (h,u) d (ev (group_inv M z)) /\
      (!q. hopf_conv (r,s,w) (h,u) d q (ev z o i) =
           hopf_conv (r,s,w) (h,u) d q (ev (group_inv M z)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      (GEN_TAC ORELSE (GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC)) THEN
      MATCH_MP_TAC HOPF_CONV_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RID;
                 GROUP_MUL_LINV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (ev:V->(V->W)->W) (group_carrier M)) = CARD(group_carrier M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `hopf_algebra (r,s) (h:A->V->W) (d,e,i)` ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_ALGEBRA_SEPARATING_POINTS THEN
    MAP_EVERY EXISTS_TAC
     [`w:W ring`; `u:A->W`; `b:(V->W)->bool`;
      `IMAGE (ev:V->(V->W)->W) (group_carrier M)`] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
                    RIGHT_FORALL_IMP_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:V` THEN DISCH_TAC THEN
      X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(z:V) IN group_carrier M`)]) o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "hopf_conv")) (concl th) &&
          can (find_term (fun t -> t = `i:(V->W)->V->W`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      X_GEN_TAC `z:V` THEN DISCH_TAC THEN
      X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(M:V group)
    ==> hopf_cocommutative (r,s) (h:A->V->W)
          (d:(V->W)->((V->W)#(V->W)->A)->bool)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC HOPF_COCOMMUTATIVE_SEPARATING_POINTS THEN
    MAP_EVERY EXISTS_TAC
     [`w:W ring`; `u:A->W`; `e:(V->W)->A`; `i:(V->W)->V->W`;
      `b:(V->W)->bool`; `IMAGE (ev:V->(V->W)->W) (group_carrier M)`] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
                    RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul M x y:V = group_mul M y x` ASSUME_TAC THENL
     [UNDISCH_TAC `abelian_group(M:V group)` THEN
      REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hopf_points (r,s,w) (h:A->V->W,u:A->W) =
    IMAGE (ev:V->(V->W)->W) (group_carrier M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `w:W ring`; `h:A->V->W`;
                   `u:A->W`; `b:(V->W)->bool`] HOPF_POINTS_CARD_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_LE THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(b:(V->W)->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (M,hopf_point_group (r,s,w) (h:A->V->W,u:A->W) (d,e,i))
     (ev:V->(V->W)->W)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; HOPF_POINT_GROUP;
                 SUBSET_REFL] THEN
    REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  MAP_EVERY EXISTS_TAC
   [`d:(V->W)->((V->W)#(V->W)->A)->bool`; `e:(V->W)->A`;
    `i:(V->W)->V->W`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "ev")) THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`g:W->W`; `x:V`] THEN STRIP_TAC THEN
    REWRITE_TAC[hopf_point_action] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
    X_GEN_TAC `q:V->W` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The model with the inverse isomorphism and a congruence clause: the form  *)
(* in which flat_galois_module states a model, with one clause more. A point *)
(* q of the model is the evaluation at x = f q, so q z = z x, and the counit *)
(* is the evaluation at the unit.                                            *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_MODEL_CONGRUENT = prove
 (`!r w (u:A->W) (M:V group) m B (pm:V->bool) (mm:W->bool).
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g)) /\
        hopf_order (r,w) u M m B /\
        (!f x. f IN B /\ x IN group_carrier M /\ pm x
               ==> ring_sub w (f x) (f(group_id M)) IN mm)
        ==> ?(s:(V->W) ring) h d e i f.
              hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
              finite_algebra (r,s) h /\ flat_algebra (r,s) h /\
              group_isomorphism
               (hopf_point_group (r,s,w) (h,u) (d,e,i),M) f /\
              (!sg q. sg IN group_carrier(galois_group(r,w) u) /\
                      q IN hopf_points (r,s,w) (h,u)
                      ==> f(hopf_point_action s sg q) = m sg (f q)) /\
              (!q. q IN hopf_points (r,s,w) (h,u) /\ pm (f q)
                   ==> !x. x IN ring_carrier s
                           ==> ring_sub w (q x) (u (e x)) IN mm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `s = subring_generated (product_ring (group_carrier M) (\x:V. (w:W ring)))
                          (B:(V->W)->bool)` THEN
  ABBREV_TAC `h = \a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(V->W)->((V->W)#(V->W)->A)->bool`
   (X_CHOOSE_THEN `e:(V->W)->A`
     (X_CHOOSE_THEN `i:(V->W)->V->W` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `ev = \x:V. RESTRICTION B (\f:V->W. f x)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `hopf_cocommutative (r,s) (h:A->V->W)
      (d:(V->W)->((V->W)#(V->W)->A)->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_imp(concl th) &&
      lhand(concl th) = `abelian_group(M:V group)`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(s:(V->W) ring) = B` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_order]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
          ==> group_homomorphism (M:V group,M) (m g)` THEN
    DISCH_THEN(MP_TAC o SPEC `g:W->W`) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
          x IN group_carrier M
          ==> hopf_point_action s g ((ev:V->(V->W)->W) x) =
              ev((m:(W->W)->V->V) g x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier M /\ z IN B
          ==> (ev:V->(V->W)->W) x z = z x`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `w:W ring`; `h:A->V->W`;
                 `u:A->W`; `d:(V->W)->((V->W)#(V->W)->A)->bool`;
                 `e:(V->W)->A`; `i:(V->W)->V->W`] HOPF_POINT_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `hopf_points (r,s,w) (h:A->V->W,u:A->W) =
    IMAGE (ev:V->(V->W)->W) (group_carrier M)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphism]) THEN
  DISCH_THEN(X_CHOOSE_TAC `f:((V->W)->W)->V`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  MAP_EVERY EXISTS_TAC
   [`s:(V->W) ring`; `h:A->V->W`;
    `d:(V->W)->((V->W)#(V->W)->A)->bool`; `e:(V->W)->A`;
    `i:(V->W)->V->W`; `f:((V->W)->W)->V`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `ev:V->(V->W)->W` THEN
    ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `z:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ev:V->(V->W)->W) x z = z x` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A->W)((e:(V->W)->A) z) = z(group_id M:V)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `mm:W->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From the valuation ring of the decomposition field at a place over p to   *)
(* Z_(p): the elements of a Hopf order S that are equivariant for the whole  *)
(* Galois group form a Hopf order over Z_(p). The proof is that of           *)
(* FLAT_GALOIS_MODULE_OF_PLACE (flatrep.ml), which takes S from a flat model *)
(* and passes the equivariant part to FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA.   *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_OF_PLACE = prove
 (`!(k:A ring) p v m (M:V group) (act:(A->A)->V->V) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        FINITE(group_carrier M) /\
        group_action
         (galois_group(subring_generated k (rat_localized_at k p),k) (\x. x))
         (group_carrier M) act /\
        (!g. g IN group_carrier
                   (galois_group(subring_generated k (rat_localized_at k p),k)
                                (\x. x))
             ==> group_homomorphism(M,M) (act g)) /\
        (?s. FINITE s /\ s SUBSET ring_carrier k /\
             !g. g IN group_carrier
                        (galois_group
                          (subring_generated k (rat_localized_at k p),k)
                          (\x. x)) /\
                 (!x. x IN s ==> g x = x)
                 ==> !y. y IN group_carrier M ==> act g y = y) /\
        hopf_order
         (subring_generated k
           (v INTER
            fixed_field k
             (group_carrier
               (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))))),k)
         (\x. x) M act S
        ==> hopf_order
             (subring_generated k (rat_localized_at k p),k) (\x. x) M act
             {f | f IN S /\
                  !g x. g IN group_carrier
                              (galois_group
                                (subring_generated k (rat_localized_at k p),k)
                                (\x. x)) /\
                        x IN group_carrier M
                        ==> f(act g x) = g(f x)}`,
  let ghom_tac =
    SUBGOAL_THEN `ring_homomorphism(k:A ring,k) g` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GALOIS_GROUP; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC]
  and biff th =
    let c = concl th in
    is_forall c &&
    let b = snd(dest_forall c) in
    is_iff b && rand(lhand b) = `B:(V->A)->bool` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `O = v INTER
        fixed_field k
         (group_carrier
           (decomposition_group(subfield_generated k {},k) I
             (m INTER ring_carrier(ring_of_integers (k:A ring)))))` THEN
  ABBREV_TAC `Z = rat_localized_at (k:A ring) p` THEN
  HIDE_GOAL_TAC(
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_APPROXIMATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    RAT_LOCALIZED_AT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Z:A->bool) SUBSET O` ASSUME_TAC THENL
   [UNDISCH_TAC `Z = v INTER ring_carrier(subfield_generated (k:A ring) {})`
    THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "O" THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_FIXED_FIELD; DECOMPOSITION_GROUP;
                IN_ELIM_THM; IN_GALOIS_GROUP; I_THM] THEN
    SIMP_TAC[] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated k O) = (O:A->bool) /\
    ring_carrier(subring_generated k Z) = (Z:A->bool) /\
    ring_0(subring_generated k O) = ring_0 k /\
    ring_0(subring_generated k Z) = ring_0 k /\
    (O:A->bool) SUBSET ring_carrier k /\ Z SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subring_generated k O,k) (\x. x))
        ==> g IN group_carrier
                  (galois_group(subring_generated k Z,k) (\x:A. x))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k p IN (Z:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `rat_localized_at k p = (Z:A->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[rat_localized_at] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`&p:int`; `&1:int`] THEN
    REWRITE_TAC[INT_DIVIDES_ONE; RING_OF_INT_OF_NUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ; INT_ARITH `~(&p:int = -- &1)`] THEN
      ASM_SMT_TAC[PRIME_1];
      REWRITE_TAC[RING_OF_NUM_1] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_DIV_1 THEN REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k p = ring_0 (k:A ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN v /\ x IN ring_carrier(subfield_generated k {})
        ==> x IN (Z:A->bool)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `Z = v INTER ring_carrier(subfield_generated (k:A ring) {})`))
  THEN
  SUBGOAL_THEN `!N. ring_of_int k N IN (Z:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC `rat_localized_at k p = (Z:A->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[rat_localized_at] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`N:int`; `&1:int`] THEN
    REWRITE_TAC[INT_DIVIDES_ONE; RING_OF_INT_OF_NUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ; INT_ARITH `~(&p:int = -- &1)`] THEN
      ASM_SMT_TAC[PRIME_1];
      REWRITE_TAC[RING_OF_NUM_1] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_DIV_1 THEN REWRITE_TAC[RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n c. c IN O
          ==> ?z d. z IN (Z:A->bool) /\ d IN O /\
                    ring_sub k c z =
                    ring_mul k (ring_pow k (ring_of_num k p) n) d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `c:A`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_of_int")) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_pow")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:int` (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))
    THEN MAP_EVERY EXISTS_TAC [`ring_of_int (k:A ring) N`; `d:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN (O:A->bool) /\ ~(c = ring_0 k)
        ==> ?s d. d IN O /\
                  ring_mul k c d = ring_pow k (ring_of_num k p) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_unit")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `uu:A` STRIP_ASSUME_TAC))
    THEN MP_TAC(ISPECL [`k:A ring`; `O:A->bool`; `uu:A`]
      RING_UNIT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`s:num`; `ring_inv (k:A ring) uu`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(uu:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_OF_NUM; RING_INV;
                 RING_MUL_RINV; RING_MUL_RID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hopf_order] o check (fun th ->
    let c = fst(strip_comb(concl th)) in
    is_const c && fst(dest_const c) = "hopf_order")) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x g. x IN group_carrier M /\
          g IN group_carrier
                (galois_group(subring_generated k Z,k) (\x:A. x)) /\
          (!y. y IN fixed_field k
                     {h | h IN group_carrier
                                 (galois_group(subring_generated k Z,k)
                                              (\x. x)) /\
                          act h x = x}
               ==> g y = y)
          ==> (act:(A->A)->V->V) g x = x`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_ACTION_FINITE_LEVEL_CLOSED_STABILIZERS THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `group_action (galois_group(subring_generated k Z,k) (\x:A. x))
                     (group_carrier M) (act:(A->A)->V->V)` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `s:A->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (Z:A->bool)`; `k:A ring`; `\x:A. x`;
                 `act:(A->A)->V->V`; `group_carrier(M:V group)`]
    EQUIVARIANT_FUNCTIONS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n0 = CARD(group_carrier(M:V group))` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->V->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a. (!i. i < n0 ==> a i IN ring_carrier k) /\
        (!x. x IN group_carrier M
             ==> ring_sum k {i | i < n0}
                   (\i. ring_mul k (a i) ((e:num->V->A) i x)) = ring_0 k)
        ==> {i | i < n0 /\ ~(a i = ring_0 k)} = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num->A` o check (fun th ->
      is_forall(concl th) &&
      (let b = snd(dest_forall(concl th)) in
       is_imp b && is_forall(rand b) &&
       (let c = snd(strip_forall(rand b)) in
        is_imp c && is_eq(rand c) && rand(rand c) = `ring_0 (k:A ring)`))))
    THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_forall(rand b) &&
     (let c = snd(strip_forall(rand b)) in
      is_imp c && is_eq(rand c) && rand(rand c) = `ring_0 (k:A ring)`)))) THEN
  MP_TAC(ISPECL [`subring_generated k (O:A->bool)`; `k:A ring`; `\x:A. x`;
                 `act:(A->A)->V->V`; `group_carrier(M:V group)`;
                 `S:(V->A)->bool`; `e:num->V->A`; `n0:num`]
    EQUIVARIANT_FUNCTIONS_SUBRING_MULTIPLE_FAMILY) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subring_generated k Z,k) (\x:A. x))
        ==> IMAGE ((act:(A->A)->V->V) g) (group_carrier M) = group_carrier M`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subring_generated k Z,k) (\x:A. x)`;
      `group_carrier(M:V group)`; `act:(A->A)->V->V`; `g:A->A`]
     GROUP_ACTION_BIJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_action (galois_group(subring_generated k Z,k) (\x:A. x))
                   (group_carrier M) (act:(A->A)->V->V)` THEN
    REWRITE_TAC[group_action] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))) &&
        can (find_term ((=) `O:A->bool`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "galois_group")) (concl th))) THEN
      REWRITE_TAC[I_DEF];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "IMAGE")) (concl th))) THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`g:A->A`; `x:V`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `e:num->V->A`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "galois_group")) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          can (find_term ((=) `subfield_generated (k:A ring) {}`))
            (rand(concl th)) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "galois_group")) (lhs(concl th)))) THEN
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "fixed_field")) (concl th) &&
    can (find_term ((=) `act:(A->A)->V->V`)) (concl th))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `s:A->bool`)) (concl th))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th =
    `!x y. x IN group_carrier M /\ y IN group_carrier M /\
           (!f. f IN S ==> (f:V->A) x = f y)
           ==> x = y`)) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP
    (CONJ (ASSUME `(q:A) IN O`) (ASSUME `~(q = ring_0 (k:A ring))`)) o
    check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_pow")) (concl th) &&
      not (can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_sub")) (concl th)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num` (X_CHOOSE_THEN `d0:A` STRIP_ASSUME_TAC))
  THEN
  ABBREV_TAC `ps = ring_pow k (ring_of_num k p) t0:A` THEN
  ABBREV_TAC
   `e2 = \i. RESTRICTION (group_carrier M)
              (\x:V. ring_mul k ps ((e:num->V->A) i x))` THEN
  SUBGOAL_THEN
   `ps IN ring_carrier k /\ ~(ps = ring_0 k) /\ (ps:A) IN Z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN group_carrier M
          ==> (e2:num->V->A) i x = ring_mul k ps ((e:num->V->A) i x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "e2" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n0 ==> (e2:num->V->A) i IN S` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(e2:num->V->A) i =
      ring_mul (product_ring (group_carrier M) (\x:V. (k:A ring)))
        (RESTRICTION (group_carrier M) (\x:V. (d0:A)))
        (RESTRICTION (group_carrier M)
          (\x. ring_mul k q ((e:num->V->A) i x)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "e2" THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      EXPAND_TAC "ps" THEN
      SUBGOAL_THEN `(e:num->V->A) i x IN ring_carrier k /\
                    q IN ring_carrier k /\ d0 IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_mul (k:A ring) q d0 = ps` THEN
      EXPAND_TAC "ps" THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) (ring_mul r q d) x =
        ring_mul r d (ring_mul r q x)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `S subring_of product_ring (group_carrier M) (\x:V. (k:A ring))` THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subring_generated k Z,k) (\x:A. x))
        ==> ring_homomorphism(k,k) g /\ (!z. z IN Z ==> g z = z) /\
            g IN group_carrier
                  (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `g IN group_carrier
                    (galois_group(subring_generated k Z,k) (\x:A. x))` THEN
      REWRITE_TAC[IN_GALOIS_GROUP] THEN
      SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_automorphism];
      UNDISCH_TAC `g IN group_carrier
                    (galois_group(subring_generated k Z,k) (\x:A. x))` THEN
      ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN SIMP_TAC[];
      UNDISCH_TAC `g IN group_carrier
                    (galois_group(subring_generated k Z,k) (\x:A. x))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i g x. i < n0 /\
            g IN group_carrier
                  (galois_group(subring_generated k Z,k) (\x:A. x)) /\
            x IN group_carrier M
            ==> (e2:num->V->A) i ((act:(A->A)->V->V) g x) = g(e2 i x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(act:(A->A)->V->V) g x IN group_carrier M` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ring_homomorphism(k:A ring,k)`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k:A ring,k) g`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < n0 /\ x IN group_carrier M
          ==> (e:num->V->A) i x IN ring_carrier k /\
              (e2:num->V->A) i x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!i. i < n0 ==> a i IN ring_carrier k) /\
        (!x. x IN group_carrier M
             ==> ring_sum k {i | i < n0}
                   (\i. ring_mul k (a i) ((e2:num->V->A) i x)) = ring_0 k)
        ==> {i | i < n0 /\ ~(a i = ring_0 k)} = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `\i. ring_mul k ((a:num->A) i) ps` o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `e:num->V->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "EMPTY")) (concl th))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
       [SYM(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) (ring_mul r a p) e =
        ring_mul r a (ring_mul r p e)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `(i:num) < n0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. (!x. x IN group_carrier M ==> f x IN ring_carrier k)
        ==> ?a. (!i. i < n0 ==> a i IN ring_carrier k) /\
                !x. x IN group_carrier M
                    ==> (f:V->A) x =
                        ring_sum k {i | i < n0}
                          (\i. ring_mul k (a i) ((e2:num->V->A) i x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `f:V->A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `e:num->V->A`)) (concl th) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. ring_mul k ((a:num->A) i) (ring_inv k ps)` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) ip p = ring_1 r
      ==> ring_mul r a e = ring_mul r (ring_mul r a ip) (ring_mul r p e)`))
    THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  ABBREV_TAC
   `B = {f:V->A | f IN S /\
                  !g x. g IN group_carrier
                              (galois_group(subring_generated k Z,k)
                                           (\x. x)) /\
                        x IN group_carrier M
                        ==> f((act:(A->A)->V->V) g x) = g(f x)}` THEN
  SUBGOAL_THEN
   `!f:V->A. f IN B <=>
             f IN S /\
             !g x. g IN group_carrier
                         (galois_group(subring_generated k Z,k) (\x. x)) /\
                   x IN group_carrier M
                   ==> f((act:(A->A)->V->V) g x) = g(f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier
               (galois_group(subring_generated k Z,k) (\x:A. x)) /\
          x IN group_carrier M
          ==> (act:(A->A)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN S /\ x IN group_carrier M ==> (f:V->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `S subring_of product_ring (group_carrier M) (\x:V. (k:A ring))` THEN
    REWRITE_TAC[subring_of; PRODUCT_RING; SUBSET; IN_CARTESIAN_PRODUCT] THEN
    SMT_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `B subring_of product_ring (group_carrier M) (\x:V. (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `S subring_of product_ring (group_carrier M) (\x:V. (k:A ring))` THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:V->A` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      UNDISCH_TAC `S SUBSET ring_carrier (product_ring (group_carrier M)
                                           (\x:V. (k:A ring)))` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PRODUCT_RING] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN ghom_tac THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PRODUCT_RING] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN ghom_tac THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `f:V->A` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[PRODUCT_RING] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN ghom_tac THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
                    (ASSUME `ring_homomorphism(k:A ring,k) g`)];
      MAP_EVERY X_GEN_TAC [`f:V->A`; `h:V->A`] THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[PRODUCT_RING] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN ghom_tac THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
                    (ASSUME `ring_homomorphism(k:A ring,k) g`)];
      MAP_EVERY X_GEN_TAC [`f:V->A`; `h:V->A`] THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[PRODUCT_RING] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN ghom_tac THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(k:A ring,k) g`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN (Z:A->bool) ==> RESTRICTION (group_carrier M) (\x:V. a) IN B`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "RESTRICTION")) (concl th) &&
        can (find_term ((=) `S:(V->A)->bool`)) (concl th) &&
        not(can (find_term ((=) `e:num->V->A`)) (concl th)))) THEN
      REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n0 ==> (e2:num->V->A) i IN B` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f h. f IN B /\ h IN B
          ==> ring_sum k (group_carrier M)
                (\x. ring_mul k ((f:V->A) x) ((h:V->A) x)) IN Z`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:V->A`; `h:V->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:V->A) IN S /\ (h:V->A) IN S` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier M
          ==> ring_mul k ((f:V->A) x) ((h:V->A) x) IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g x. g IN group_carrier
                 (galois_group(subring_generated k Z,k) (\x:A. x)) /\
            x IN group_carrier M
            ==> ring_mul k ((f:V->A) ((act:(A->A)->V->V) g x))
                           ((h:V->A) (act g x)) =
                g(ring_mul k (f x) (h x))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `ring_homomorphism(k:A ring,k)`))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(k:A ring,k) g`)] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (O:A->bool)`; `k:A ring`; `\x:A. x`;
                   `act:(A->A)->V->V`; `group_carrier(M:V group)`;
                   `\x. ring_mul k ((f:V->A) x) ((h:V->A) x)`]
      RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_ID; RING_MONOMORPHISM_INCLUSION] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th ->
          is_forall(concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))) &&
          can (find_term ((=) `O:A->bool`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "galois_group")) (concl th))) THEN
        REWRITE_TAC[I_DEF;
          ASSUME `ring_carrier(subring_generated k O) = (O:A->bool)`;
          ASSUME `ring_0(subring_generated k O) = ring_0 (k:A ring)`];
        X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "IMAGE")) (concl th))) THEN
        ASM_SMT_TAC[];
        X_GEN_TAC `x:V` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`subring_generated k (O:A->bool)`; `k:A ring`; `\x:A. x`;
          `group_carrier(M:V group)`; `S:(V->A)->bool`;
          `ring_mul (product_ring (group_carrier M) (\x:V. (k:A ring)))
             (f:V->A) (h:V->A)`; `x:V`]
          FUNCTION_ALGEBRA_VALUES_INTEGRAL) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
           `S subring_of product_ring (group_carrier M) (\x:V. (k:A ring))`
          THEN REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
          REWRITE_TAC[PRODUCT_RING] THEN ASM_SIMP_TAC[RESTRICTION]];
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `v:A->bool`)) (concl th) &&
      can (find_term ((=) `Z:A->bool`)) (concl th) &&
      not(can (find_term ((=) `O:A->bool`)) (concl th)))) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_sum k (group_carrier M)
         (\x. ring_mul k ((f:V->A) x) ((h:V->A) x)) IN O` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `O:A->bool` &&
        is_comb(lhs(concl th)) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "INTER")) (lhs(concl th)))) THEN
      SIMP_TAC[IN_INTER];
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                     `k:A ring`] FIXED_FIELD_GALOIS_GROUP) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_FIXED_FIELD; RING_SUM] THEN
      X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `g IN group_carrier(galois_group(subring_generated k Z,k) (\x:A. x))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQUIVARIANT_FIXED THEN
      EXISTS_TAC `(act:(A->A)->V->V) g` THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[IN_GALOIS_GROUP; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (Z:A->bool)`; `k:A ring`; `\x:A. x`;
                 `group_carrier(M:V group)`; `B:(V->A)->bool`;
                 `e2:num->V->A`; `n0:num`]
    FUNCTION_ALGEBRA_SPANNING_FINITE) THEN
  REWRITE_TAC[RING_MONOMORPHISM_INCLUSION; IMAGE_ID;
    ASSUME `ring_carrier(subring_generated k Z) = (Z:A->bool)`] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC PID_IMP_NOETHERIAN_RING THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Z:A->bool`; `O:A->bool`; `ring_of_num k p:A`;
                 `act:(A->A)->V->V`; `group_carrier(M:V group)`;
                 `S:(V->A)->bool`; `e2:num->V->A`; `n0:num`]
    EQUIVARIANT_FUNCTION_ALGEBRA_LATTICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))) &&
        can (find_term ((=) `O:A->bool`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "galois_group")) (concl th))) THEN
      REWRITE_TAC[I_DEF];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:num->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:num->A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `e2:num->V->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "EMPTY")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Z:A->bool`; `O:A->bool`; `M:V group`;
                 `act:(A->A)->V->V`; `S:(V->A)->bool`; `B:(V->A)->bool`;
                 `e2:num->V->A`; `n0:num`]
    FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:V->A` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:V->A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(f:V->A) IN S`) o
        check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `e2:num->V->A`)) (concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))) &&
          can (find_term ((=) `S:(V->A)->bool`)) (concl th))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:V->A` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->A` THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[]];
    DISCH_TAC]) THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = "B")) THEN
  REWRITE_TAC[hopf_order] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[ASSUME `ring_carrier(subring_generated k Z) = (Z:A->bool)`]
    THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:V->A`; `g:A->A`; `x:V`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o fst o EQ_IMP_RULE o SPEC `f:V->A` o
      check biff) THEN
    REWRITE_TAC[ASSUME `(f:V->A) IN B`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `f:V->A` THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check biff) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_inv")) (concl th) &&
        can (find_term ((=) `S:(V->A)->bool`)) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:(A->A)->V->V) g x IN group_carrier M /\
      group_inv M x IN group_carrier M /\
      group_homomorphism(M,M) ((act:(A->A)->V->V) g)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION] THEN
    REWRITE_TAC[ASSUME `(act:(A->A)->V->V) g x IN group_carrier M`;
                ASSUME `(x:V) IN group_carrier M`] THEN
    REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV
      (ASSUME `group_homomorphism(M,M) ((act:(A->A)->V->V) g)`))
      (ASSUME `(x:V) IN group_carrier M`))] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The two together: a Hopf order over the valuation ring of the             *)
(* decomposition field with a congruence clause gives a finite flat          *)
(* cocommutative Hopf algebra over Z_(p) with the clause, on whose points    *)
(* the whole Galois group acts as on M.                                      *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_OF_PLACE_MODEL = prove
 (`!(k:A ring) p v m (M:V group) (act:(A->A)->V->V) S
   (pm:V->bool) (mm:A->bool).
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        group_action
         (galois_group(subring_generated k (rat_localized_at k p),k) (\x. x))
         (group_carrier M) act /\
        (!g. g IN group_carrier
                   (galois_group(subring_generated k (rat_localized_at k p),k)
                                (\x. x))
             ==> group_homomorphism(M,M) (act g)) /\
        (?s. FINITE s /\ s SUBSET ring_carrier k /\
             !g. g IN group_carrier
                        (galois_group
                          (subring_generated k (rat_localized_at k p),k)
                          (\x. x)) /\
                 (!x. x IN s ==> g x = x)
                 ==> !y. y IN group_carrier M ==> act g y = y) /\
        hopf_order
         (subring_generated k
           (v INTER
            fixed_field k
             (group_carrier
               (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))))),k)
         (\x. x) M act S /\
        (!f x. f IN S /\ x IN group_carrier M /\ pm x
               ==> ring_sub k (f x) (f(group_id M)) IN mm)
        ==> ?(s:(V->A) ring) h d e i f.
              hopf_algebra
               (subring_generated k (rat_localized_at k p),s) h (d,e,i) /\
              hopf_cocommutative
               (subring_generated k (rat_localized_at k p),s) h d /\
              finite_algebra
               (subring_generated k (rat_localized_at k p),s) h /\
              flat_algebra
               (subring_generated k (rat_localized_at k p),s) h /\
              group_isomorphism
               (hopf_point_group
                 (subring_generated k (rat_localized_at k p),s,k)
                 (h,(\x. x)) (d,e,i),M) f /\
              (!sg q. sg IN group_carrier
                             (galois_group
                               (subring_generated k (rat_localized_at k p),k)
                               (\x. x)) /\
                      q IN hopf_points
                            (subring_generated k (rat_localized_at k p),s,k)
                            (h,(\x. x))
                      ==> f(hopf_point_action s sg q) = act sg (f q)) /\
              (!q. q IN hopf_points
                         (subring_generated k (rat_localized_at k p),s,k)
                         (h,(\x. x)) /\
                   pm (f q)
                   ==> !x. x IN ring_carrier s
                           ==> ring_sub k (q x) (e x) IN mm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `M:V group`; `act:(A->A)->V->V`; `S:(V->A)->bool`]
    HOPF_ORDER_OF_PLACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `B = {f:V->A | f IN S /\
                  !g x. g IN group_carrier
                              (galois_group
                                (subring_generated k (rat_localized_at k p),k)
                                (\x. x)) /\
                        x IN group_carrier M
                        ==> f((act:(A->A)->V->V) g x) = g(f x)}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated k (rat_localized_at (k:A ring) p)`; `k:A ring`;
    `\x:A. x`; `M:V group`; `act:(A->A)->V->V`; `B:(V->A)->bool`;
    `pm:V->bool`; `mm:A->bool`] HOPF_ORDER_MODEL_CONGRUENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term ((=) `mm:A->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_hopf_order_model_saved_interface;;
type_invention_error := mg_hopf_order_model_saved_tie;;
