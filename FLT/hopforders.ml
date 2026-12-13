(* ========================================================================= *)
(* Hopf orders of a finite Galois module.                                    *)
(*                                                                           *)
(* A Hopf order of a finite group M with a Galois action m, over a PID r     *)
(* inside a field w (u : r -> w), is a lattice B of w-valued functions on M. *)
(* hopf_order (r,w) u M m B says that B is a subring of product_ring         *)
(* (group_carrier M) (\x. w) with the constants u(a), finite over r,         *)
(* Galois-equivariant (f(m g x) = g(f x)), closed under the comultiplication *)
(* (f(x y) = sum_i f1_i(x) f2_i(y) with f1_i, f2_i in B) and the antipode (x *)
(* |-> f(x^-1)), and separating points. These are the hypotheses of          *)
(* flatrep.ml's FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA, so for abelian M with   *)
(* Galois descent to r a flat Galois module is one with a Hopf order         *)
(* (HOPF_ORDER_FLAT_GALOIS_MODULE). A lattice in the generic-fibre Hopf      *)
(* algebra agrees with this form in characteristic 0.                        *)
(*                                                                           *)
(* - Basics: values in the carrier, integral and equivariant; the value at   *)
(*   the identity lies in u(r) (HOPF_ORDER_COUNIT); sums over Galois-stable  *)
(*   sets (HOPF_ORDER_SUM_IN_IMAGE); an r-basis of |M| functions that is     *)
(*   also a w-basis of all functions on M (HOPF_ORDER_FREE_BASIS).           *)
(* - Models: the Hopf order of a finite Hopf algebra whose points are        *)
(*   identified with M (HOPF_ORDER_OF_MODEL, HOPF_ORDER_POINTS).             *)
(* - Maps: a homomorphism of point groups whose pull-back of functions is    *)
(*   realized in s1 comes from a Hopf homomorphism                           *)
(*   (HOPF_ORDER_HOMOMORPHISM).                                              *)
(* - Closed subgroups: the restriction B|N (HOPF_ORDER_RESTRICT).            *)
(* - Generation: finitely many equivariant integral functions that separate  *)
(*   points, with their inverses and comultiplications in the algebra they   *)
(*   generate, generate a Hopf order over any r (HOPF_ORDER_GENERATORS, the  *)
(*   proof of flatcoords.ml's FLAT_GALOIS_MODULE_GENERATORS, which needs no  *)
(*   PID or descent hypothesis in this form). B1 and the pull-back of B2     *)
(*   along an equivariant homomorphism lie in one Hopf order                 *)
(*   (HOPF_ORDER_GRAPH), and two Hopf orders on M lie in a third             *)
(*   (HOPF_ORDER_SUP).                                                       *)
(* - Base change and descent: for a subring O of w containing u(r), B and    *)
(*   the O-constants generate a Hopf order over O (HOPF_ORDER_BASE_CHANGE),  *)
(*   whose elements are the O-combinations of any family spanning B over r   *)
(*   (HOPF_ORDER_BASE_CHANGE_COEFFICIENTS). A second Hopf order B' over r    *)
(*   inside it lies in B when every element of O that is a fraction of r     *)
(*   lies in u(r) (HOPF_ORDER_DESCENT; this is O INTER K = R for the         *)
(*   fraction field K of R).                                                 *)
(* - Frobenius: the trace ideal {sum_x f(x) | f IN B} is tR with t nonzero   *)
(*   (HOPF_ORDER_TRACE_IDEAL; it contains |M| in characteristic 0). For a in *)
(*   the dual (sum_x a(x) g(x) IN u(r) for every g IN B) and f0 IN B, the    *)
(*   function (sum_x f0(x)) a lies in B (HOPF_ORDER_FROBENIUS, from a dual   *)
(*   basis and a(x y) = sum_j C(x,j) H_j(y); M need not be abelian). With    *)
(*   delta_1 in the dual (HOPF_ORDER_DELTA_DUAL), t delta_1 lies in B        *)
(*   (HOPF_ORDER_INTEGRAL).                                                  *)
(* - The five lemma: for Hopf orders S SUBSET S' on M and a Galois-stable    *)
(*   subgroup N, if S'|N = S|N and the N-invariant functions of S' lie in S, *)
(*   then S = S' (HOPF_ORDER_FIVE_LEMMA). Averaging over N divides by t      *)
(*   (HOPF_ORDER_AVERAGE), and f = sum_l q_l c_l, where theta IN S restricts *)
(*   to t delta_1 on N, theta(x^-1 z) = sum_l p_l(x^-1) q_l(z), and c_l is   *)
(*   the N-average of x |-> f(x) p_l(x^-1) divided by t.                     *)
(* - Quotients: for a Galois-stable subgroup N of an abelian M, the          *)
(*   N-invariant functions of B form a finite r-subalgebra                   *)
(*   (HOPF_ORDER_INVARIANTS_SUBALGEBRA) closed under the comultiplication    *)
(*   (HOPF_ORDER_INVARIANTS_COMULTIPLICATION), and in characteristic 0 they  *)
(*   separate the cosets of N (HOPF_ORDER_INVARIANTS_SEPARATING). Pushed     *)
(*   down to quotient_group M N, with the action C |-> IMAGE (m g) C, they   *)
(*   form a Hopf order (HOPF_ORDER_INVARIANTS).                              *)
(* - Greatest Hopf orders: for a Hopf order B on M with trace ideal tR, u(t) *)
(*   B' SUBSET B for every Hopf order B' on M (HOPF_ORDER_BOUND), so         *)
(*   Noetherian maximality and HOPF_ORDER_SUP give a greatest Hopf order     *)
(*   (HOPF_ORDER_GREATEST). The pull-back of a Hopf order along a            *)
(*   Galois-equivariant group automorphism of M is a Hopf order              *)
(*   (HOPF_ORDER_AUTOMORPHISM), so the greatest one is stable under such     *)
(*   automorphisms (HOPF_ORDER_GREATEST_AUTOMORPHISM).                       *)
(* - Duality and the least Hopf order: let bp : N x M -> w be                *)
(*   bimultiplicative, normalized, Galois-equivariant (bp (m' g n) (m g x) = *)
(*   g(bp n x)) and separating on N. The transforms n |-> sum_x a(x) bp(n,x) *)
(*   of the dual lattice {a | sum_x a(x) f(x) IN u(r) for every f IN B} form *)
(*   a Hopf order on N (HOPF_ORDER_DUAL; the equivariant dual basis behind   *)
(*   it is HOPF_ORDER_DUAL_BASIS_EQUIVARIANT). The transforms of the dual of *)
(*   a Hopf order on N that contains the dual of B lie in B                  *)
(*   (HOPF_ORDER_PREDUAL). If bp also separates M, the dual of the greatest  *)
(*   Hopf order on N is the least Hopf order on M (HOPF_ORDER_LEAST), and it *)
(*   is stable under equivariant automorphisms                               *)
(*   (HOPF_ORDER_LEAST_AUTOMORPHISM).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 49 theorems of this file are kept.  *)

needs "FLT/flatcoords.ml";;
needs "Library/ringtheory_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The constant hopf_order and its basic properties.                         *)
(* ------------------------------------------------------------------------- *)

let hopf_order = new_definition
 `hopf_order (r:A ring,w:D ring) (u:A->D) (M:V group) (m:(D->D)->V->V) B <=>
        B subring_of product_ring (group_carrier M) (\x. w) /\
        (!a. a IN ring_carrier r
             ==> RESTRICTION (group_carrier M) (\x. u a) IN B) /\
        finite_algebra
         (r,subring_generated (product_ring (group_carrier M) (\x. w)) B)
         (\a. RESTRICTION (group_carrier M) (\x. u a)) /\
        (!f g x. f IN B /\ g IN group_carrier(galois_group(r,w) u) /\
                 x IN group_carrier M
                 ==> f(m g x) = g(f x)) /\
        (!f. f IN B
             ==> ?(n:num) f1 f2.
                   (!i. i < n ==> f1 i IN B /\ f2 i IN B) /\
                   !x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> f(group_mul M x y) =
                             ring_sum w {i:num | i < n}
                               (\i. ring_mul w (f1 i x) (f2 i y))) /\
        (!f. f IN B
             ==> RESTRICTION (group_carrier M) (\x. f(group_inv M x)) IN B) /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M /\
               (!f. f IN B ==> f x = f y)
               ==> x = y)`;;

let HOPF_ORDER_IN_CARRIER = prove
 (`!r w (u:A->W) (M:V group) m B f x.
        hopf_order (r,w) u M m B /\ f IN B /\ x IN group_carrier M
        ==> f x IN ring_carrier w`,
  REWRITE_TAC[hopf_order; subring_of; SUBSET; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT] THEN
  SMT_TAC[]);;

let HOPF_ORDER_EXTENSIONAL = prove
 (`!r w (u:A->W) (M:V group) m B f.
        hopf_order (r,w) u M m B /\ f IN B
        ==> f IN EXTENSIONAL (group_carrier M)`,
  REWRITE_TAC[hopf_order; subring_of; SUBSET; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[IN] THEN SMT_TAC[]);;

let HOPF_ORDER_VALUES_INTEGRAL = prove
 (`!r w (u:A->W) (M:V group) m B f x.
        hopf_order (r,w) u M m B /\ f IN B /\ x IN group_carrier M
        ==> integral_element (r,w) u (f x)`,
  REWRITE_TAC[hopf_order] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FUNCTION_ALGEBRA_VALUES_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC [`group_carrier M:V->bool`; `B:(V->W)->bool`] THEN
  ASM_REWRITE_TAC[]);;

let HOPF_ORDER_EQUIVARIANT = prove
 (`!r w (u:A->W) (M:V group) m B f g x.
        hopf_order (r,w) u M m B /\ f IN B /\
        g IN group_carrier(galois_group(r,w) u) /\ x IN group_carrier M
        ==> f(m g x) = g(f x)`,
  REWRITE_TAC[hopf_order] THEN SMT_TAC[]);;

let HOPF_ORDER_COUNIT = prove
 (`!r w (u:A->W) (M:V group) m B f.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> m g (group_id M) = group_id M) /\
        hopf_order (r,w) u M m B /\ f IN B
        ==> f(group_id M) IN IMAGE u (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FRACTION_IN_IMAGE THEN
  EXISTS_TAC `w:W ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[HOPF_ORDER_VALUES_INTEGRAL; GROUP_ID]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER; GROUP_ID]; ALL_TAC] THEN
  X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`; `f:V->W`; `g:W->W`;
                 `group_id M:V`] HOPF_ORDER_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[]);;

let HOPF_ORDER_SUM_IN_IMAGE = prove
 (`!r w (u:A->W) (M:V group) m B f X.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        hopf_order (r,w) u M m B /\ f IN B /\
        FINITE X /\ X SUBSET group_carrier M /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) X = X)
        ==> ring_sum w X f IN IMAGE u (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE THEN
  EXISTS_TAC `m:(W->W)->V->V` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_VALUES_INTEGRAL; SUBSET];
    ASM_SMT_TAC[HOPF_ORDER_EQUIVARIANT; SUBSET]]);;

let HOPF_ORDER_FREE_BASIS = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B
        ==> ?b. (!i. i < CARD(group_carrier M) ==> b i IN B) /\
                (!f. f IN B
                     ==> ?c. (!i. i < CARD(group_carrier M)
                                  ==> c i IN ring_carrier r) /\
                             !x. x IN group_carrier M
                                 ==> f x =
                                     ring_sum w
                                      {i | i < CARD(group_carrier M)}
                                      (\i. ring_mul w (u(c i)) (b i x))) /\
                (!c. (!i. i < CARD(group_carrier M)
                          ==> c i IN ring_carrier w) /\
                     (!x. x IN group_carrier M
                          ==> ring_sum w {i | i < CARD(group_carrier M)}
                                (\i. ring_mul w (c i) (b i x)) = ring_0 w)
                     ==> !i. i < CARD(group_carrier M) ==> c i = ring_0 w) /\
                (!f. (!x. x IN group_carrier M ==> f x IN ring_carrier w)
                     ==> ?c. (!i. i < CARD(group_carrier M)
                                  ==> c i IN ring_carrier w) /\
                             !x. x IN group_carrier M
                                 ==> f x =
                                     ring_sum w
                                      {i | i < CARD(group_carrier M)}
                                      (\i. ring_mul w (c i) (b i x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order]) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`;
                 `B:(V->W)->bool`] FUNCTION_ALGEBRA_FREE_BASIS_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->V->W`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!i x. i < n /\ x IN group_carrier M
          ==> (b:num->V->W) i x IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> c i IN ring_carrier w) /\
        (!x. x IN group_carrier M
             ==> ring_sum w {i:num | i < n}
                   (\i. ring_mul w (c i) ((b:num->V->W) i x)) = ring_0 w)
        ==> !i. i < n ==> c i = ring_0 w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`;
      `group_carrier(galois_group(r,w) (u:A->W))`; `m:(W->W)->V->V`;
      `group_carrier M:V->bool`; `b:num->V->W`; `{i:num | i < n}`]
     EQUIVARIANT_FUNCTIONS_INDEPENDENT) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT] THEN
    MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `n <= CARD(group_carrier M:V->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:W ring`; `b:num->V->W`; `{i:num | i < n}`;
                   `group_carrier M:V->bool`]
      FUNCTIONS_INDEPENDENT_CARD_LE) THEN
    ASM_REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (b:num->V->W) i = b j ==> i = j`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:W ring`; `b:num->V->W`; `{i:num | i < n}`;
                   `group_carrier M:V->bool`]
      FUNCTIONS_INDEPENDENT_FREE_MODULE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
     `ring_carrier(subring_generated
        (product_ring (group_carrier M) (\x:V. w)) B) = (B:(V->W)->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [finite_algebra] th))) THEN
  MP_TAC(ISPECL
     [`r:A ring`;
      `subring_generated (product_ring (group_carrier M) (\x:V. w))
                         (B:(V->W)->bool)`;
      `w:W ring`;
      `\a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)`; `u:A->W`;
      `IMAGE (b:num->V->W) {i:num | i < n}`] HOPF_POINTS_CARD_LE) THEN
  ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FREE_BASIS_SPANNING_EQ o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN
        FIRST_X_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
                      GEN_REWRITE_RULE I [free_basis])];
      STRIP_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier M:V->bool) <= n` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS
     `CARD(hopf_points
        (r,subring_generated (product_ring (group_carrier M) (\x:V. w))
                             (B:(V->W)->bool),w)
        ((\a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)),u))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      TRANS_TAC LE_TRANS `CARD(IMAGE (b:num->V->W) {i:num | i < n})` THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[CARD_IMAGE_LE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]] THEN
    TRANS_TAC LE_TRANS
     `CARD(IMAGE (\x:V. RESTRICTION (B:(V->W)->bool) (\f:V->W. f x))
                 (group_carrier M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `f:V->W`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_HOPF_POINTS] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; algebra_homomorphism] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
        EXISTS_TAC `\f:V->W. f x` THEN ASM_SIMP_TAC[RESTRICTION] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        MP_TAC(ISPECL [`\x:V. (w:W ring)`; `group_carrier M:V->bool`; `x:V`]
          RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `n = CARD(group_carrier M:V->bool)` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `b:num->V->W` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FUNCTIONS_INDEPENDENT_SPAN THEN ASM_REWRITE_TAC[]);;

let HOPF_ORDER_FLAT_GALOIS_MODULE = prove
 (`!r w (u:A->W) (M:V group) m.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g))
        ==> (flat_galois_module (r,w) u M m <=>
             ?B. hopf_order (r,w) u M m B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hopf_order] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    STRIP_TAC THEN MATCH_MP_TAC FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA THEN
    EXISTS_TAC `B:(V->W)->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hopf order of a model.                                                *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_OF_MODEL = prove
 (`!r w (u:A->W) (M:V group) m (s:B ring) h d e i fi.
        ring_homomorphism(r,w) u /\
        hopf_algebra (r,s) h (d,e,i) /\ finite_algebra (r,s) h /\
        group_isomorphism (M,hopf_point_group (r,s,w) (h,u) (d,e,i)) fi /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> m g x IN group_carrier M /\
                   fi(m g x) = hopf_point_action s g (fi x))
        ==> hopf_order (r,w) u M m
             (IMAGE (\a. RESTRICTION (group_carrier M) (\x. fi x a))
                    (ring_carrier s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`;
                 `u:A->W`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> (fi:V->B->W) x IN hopf_points (r,s,w) (h:A->B,u:A->W)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
      (M,hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i))
      (fi:V->B->W)` THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> ring_homomorphism(s,w) ((fi:V->B->W) x) /\
            (!a. a IN ring_carrier (r:A ring)
                 ==> fi x ((h:A->B) a) = (u:A->W) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:V`) THEN
    ASM_REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ev = \a:B. RESTRICTION (group_carrier M) (\x:V. (fi:V->B->W) x a)` THEN
  SUBGOAL_THEN
   `!a x. x IN group_carrier M ==> (ev:B->V->W) a x = fi x a`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,product_ring (group_carrier M) (\x:V. w))
                     (ev:B->V->W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (ev:B->V->W) ((h:A->B) a) =
            RESTRICTION (group_carrier M) (\x. (u:A->W) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ev" THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\a. RESTRICTION (group_carrier M) (\x. (fi:V->B->W) x a))
          (ring_carrier s) = IMAGE (ev:B->V->W) (ring_carrier s)`
  SUBST1_TAC THENL [EXPAND_TAC "ev" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ev:B->V->W) (ring_carrier s) subring_of
    product_ring (group_carrier M) (\x:V. w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  REWRITE_TAC[hopf_order] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(h:A->B) a` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:B`,`:B`]
      FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
    MAP_EVERY EXISTS_TAC
     [`s:B ring`; `h:A->B`; `ev:B->V->W`] THEN
    ASM_SIMP_TAC[algebra_homomorphism; ring_epimorphism;
                 RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[hopf_point_action; RESTRICTION; o_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `?b. FINITE b /\ ring_spanning (r,s) (h:A->B) b`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
        FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN) THEN
      ASM_REWRITE_TAC[ring_spanning] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `finite_algebra (r,s) (h:A->B)` THEN
      SIMP_TAC[finite_algebra];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
      `h:A->B`; `b:B->bool`;
      `(d:B->(B#B->A)->bool) a`]
     TENSOR_RING_EXPANSION_INR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[algebra_homomorphism; RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(X_CHOOSE_THEN `c:B->B` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`b:B->bool`; `CARD(b:B->bool)`]
      HAS_SIZE_INDEX) THEN
    ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
    ABBREV_TAC `n = CARD(b:B->bool)` THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num->B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `\j. (ev:B->V->W) (c((k:num->B) j))`;
      `\j. (ev:B->V->W) ((k:num->B) j)`] THEN
    BETA_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SMT_TAC[ring_spanning; SUBSET];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x1:V`; `x2:V`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
     `group_homomorphism
       (M,hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i))
       (fi:V->B->W)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[hopf_conv; RESTRICTION; o_THM] THEN
    MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`; `s:B ring`; `s:B ring`; `w:W ring`;
        `h:A->B`; `h:A->B`; `u:A->W`;
        `(fi:V->B->W) x1`; `(fi:V->B->W) x2`;
        `c:B->B`; `\y:B. y`; `b:B->bool`]
       TENSOR_RING_LIFT_SUM_INL_INR)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[ring_spanning; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `b = IMAGE (k:num->B) {i | i < n}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(i:B->B) a` THEN CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
       `group_homomorphism
         (M,hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i))
         (fi:V->B->W)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RESTRICTION; o_THM]);
      ASM_SMT_TAC[algebra_homomorphism; RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(fi:V->B->W) x = fi y` ASSUME_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(s:B ring)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[group_isomorphism; group_isomorphisms]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to a closed subgroup.                                         *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_RESTRICT = prove
 (`!r w (u:A->W) (M:V group) m B N.
        hopf_order (r,w) u M m B /\ N subgroup_of M /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\ x IN N
               ==> m g x IN N)
        ==> hopf_order (r,w) u (subgroup_generated M N) m
              (IMAGE (RESTRICTION N) B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN `N SUBSET group_carrier(M:V group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`w:W ring`; `group_carrier M:V->bool`; `N:V->bool`]
    RING_HOMOMORPHISM_PRODUCT_RING_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (RESTRICTION N) (B:(V->W)->bool) subring_of
    product_ring N (\x:V. w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `product_ring (group_carrier M) (\x:V. (w:W ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hopf_order] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    ASM SET_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:V->W`,`:B`] FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated (product_ring (group_carrier M) (\x:V. w))
                         (B:(V->W)->bool)`;
      `\a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)`;
      `RESTRICTION (N:V->bool):(V->W)->V->W`] THEN
    ASM_SIMP_TAC[algebra_homomorphism; ring_epimorphism;
                 RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET_REFL] THEN
    REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  ASM SET_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN ASM SET_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?(n:num) f1 f2.
        (!i. i < n ==> f1 i IN B /\ f2 i IN B) /\
        !x y. x IN group_carrier M /\ y IN group_carrier M
              ==> (f:V->W)(group_mul M x y) =
                  ring_sum w {i:num | i < n}
                    (\i. ring_mul w (f1 i x) (f2 i y))`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f1:num->V->W`
      (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `\i. RESTRICTION (N:V->bool) ((f1:num->V->W) i)`;
      `\i. RESTRICTION (N:V->bool) ((f2:num->V->W) i)`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul M x y IN (N:V->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM SET_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier M) (\x:V. (f:V->W)(group_inv M x))` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:V` THEN ASM_CASES_TAC `(x:V) IN N` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_inv M (x:V) IN N` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ASM SET_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:V->W`) THEN
    ASM_REWRITE_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Hopf orders generated by finitely many functions.                         *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_GENERATORS = prove
 (`!r w (u:A->W) (M:V group) m (Sg:(V->W)->bool).
        ring_homomorphism(r,w) u /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g)) /\
        FINITE Sg /\
        Sg SUBSET ring_carrier(product_ring (group_carrier M) (\x. w)) /\
        (!h x. h IN Sg /\ x IN group_carrier M
               ==> integral_element (r,w) u (h x)) /\
        (!h g x. h IN Sg /\ g IN group_carrier(galois_group(r,w) u) /\
                 x IN group_carrier M
                 ==> h(m g x) = g(h x)) /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M /\
               (!h. h IN Sg ==> h x = h y)
               ==> x = y) /\
        (!h. h IN Sg
             ==> RESTRICTION (group_carrier M) (\x. h(group_inv M x)) IN
                 ring_carrier(subring_generated
                   (product_ring (group_carrier M) (\x. w))
                   (Sg UNION
                    IMAGE (\a. RESTRICTION (group_carrier M) (\x. u a))
                          (ring_carrier r)))) /\
        (!h. h IN Sg
             ==> ?(ix:J->bool) g1 g2.
                   FINITE ix /\
                   (!t. t IN ix
                        ==> g1 t IN
                            ring_carrier(subring_generated
                              (product_ring (group_carrier M) (\x. w))
                              (Sg UNION
                               IMAGE (\a. RESTRICTION (group_carrier M)
                                            (\x. u a))
                                     (ring_carrier r))) /\
                            g2 t IN
                            ring_carrier(subring_generated
                              (product_ring (group_carrier M) (\x. w))
                              (Sg UNION
                               IMAGE (\a. RESTRICTION (group_carrier M)
                                            (\x. u a))
                                     (ring_carrier r)))) /\
                   !x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> h(group_mul M x y) =
                             ring_sum w ix (\t. ring_mul w (g1 t x) (g2 t y)))
        ==> hopf_order (r,w) u M m
              (ring_carrier(subring_generated
                 (product_ring (group_carrier M) (\x. w))
                 (Sg UNION
                  IMAGE (\a. RESTRICTION (group_carrier M) (\x. u a))
                        (ring_carrier r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sep" o
    ONCE_REWRITE_RULE[TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`] o
    check (fun th ->
      is_forall(concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_eq(rand c) && is_var(lhs(rand c))))) THEN
  ABBREV_TAC `P = product_ring (group_carrier(M:V group)) (\x. (w:W ring))` THEN
  ABBREV_TAC
   `cst = \a:A. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a)` THEN
  ABBREV_TAC
   `S = (Sg:(V->W)->bool) UNION IMAGE (cst:A->V->W) (ring_carrier r)` THEN
  ABBREV_TAC `B = ring_carrier(subring_generated (P:(V->W) ring) S)` THEN
  SUBGOAL_THEN
   `(!h x. h IN ring_carrier(P:(V->W) ring) /\ x IN group_carrier M
           ==> h x IN ring_carrier w) /\
    (!(h:V->W) h' x. x IN group_carrier M
                     ==> ring_add P h h' x = ring_add w (h x) (h' x)) /\
    (!(h:V->W) h' x. x IN group_carrier M
                     ==> ring_mul P h h' x = ring_mul w (h x) (h' x)) /\
    (!(h:V->W) x. x IN group_carrier M
                  ==> ring_neg P h x = ring_neg w (h x)) /\
    (!x:V. x IN group_carrier M ==> ring_0 P x = ring_0 w) /\
    (!x:V. x IN group_carrier M ==> ring_1 P x = ring_1 w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[PRODUCT_RING; RESTRICTION; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,P:(V->W) ring) cst` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "cst"] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) = cst a`
  ASSUME_TAC THENL [EXPAND_TAC "cst" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x. x IN group_carrier M ==> (cst:A->V->W) a x = u a) /\
    (!a. a IN ring_carrier r ==> cst a IN ring_carrier(P:(V->W) ring)) /\
    S SUBSET ring_carrier P`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p1 /\ p2 /\ (p2 ==> p3) ==> p1 /\ p2 /\ p3`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "cst" THEN SIMP_TAC[RESTRICTION];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> concl th =
                         `ring_homomorphism(r:A ring,P:(V->W) ring) cst`)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN EXPAND_TAC "S" THEN REWRITE_TAC[UNION_SUBSET] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN B ==> h IN ring_carrier(P:(V->W) ring)) /\
    (!h. h IN S ==> h IN B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
      X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN Sg ==> (h:V->W) IN B) /\
    (!a. a IN ring_carrier r ==> (cst:A->V->W) a IN B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 P IN B /\ ring_1 P IN B /\
    (!h. h IN B ==> ring_neg P h IN B) /\
    (!h h'. h IN B /\ h' IN B ==> ring_add P h h' IN B) /\
    (!h h'. h IN B /\ h' IN B ==> ring_mul (P:(V->W) ring) h h' IN B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    MP_TAC(ISPEC `subring_generated (P:(V->W) ring) S` RING_0) THEN
    MP_TAC(ISPEC `subring_generated (P:(V->W) ring) S` RING_1) THEN
    MP_TAC(ISPEC `subring_generated (P:(V->W) ring) S` RING_NEG) THEN
    MP_TAC(ISPEC `subring_generated (P:(V->W) ring) S` RING_ADD) THEN
    MP_TAC(ISPEC `subring_generated (P:(V->W) ring) S` RING_MUL) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> ring_homomorphism(w,w) g /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a) /\
            (!x. x IN group_carrier M
                 ==> (m:(W->W)->V->V) g x IN group_carrier M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM th]) THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h g x. h IN B /\ g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            x IN group_carrier M
            ==> (h:V->W)((m:(W->W)->V->V) g x) = g(h x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN EXPAND_TAC "B" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `h:V->W` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_homomorphism(w:W ring,w)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      let hom t = MATCH_MP t th in
      ASM_SIMP_TAC[hom RING_HOMOMORPHISM_0; hom RING_HOMOMORPHISM_1;
                   hom RING_HOMOMORPHISM_NEG; hom RING_HOMOMORPHISM_ADD;
                   hom RING_HOMOMORPHISM_MUL]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h h':V->W.
      RESTRICTION (group_carrier M) (\x. ring_add P h h' (group_inv M x)) =
      ring_add P (RESTRICTION (group_carrier M) (\x. h(group_inv M x)))
                 (RESTRICTION (group_carrier M) (\x. h'(group_inv M x))) /\
      RESTRICTION (group_carrier M) (\x. ring_mul P h h' (group_inv M x)) =
      ring_mul P (RESTRICTION (group_carrier M) (\x. h(group_inv M x)))
                 (RESTRICTION (group_carrier M) (\x. h'(group_inv M x))) /\
      RESTRICTION (group_carrier M) (\x. ring_neg P h (group_inv M x)) =
      ring_neg P (RESTRICTION (group_carrier M) (\x. h(group_inv M x))) /\
      RESTRICTION (group_carrier M) (\x. ring_0 P (group_inv M x)) =
      ring_0 P /\
      RESTRICTION (group_carrier M) (\x. ring_1 P (group_inv M x)) =
      ring_1 P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[PRODUCT_RING] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN B
        ==> RESTRICTION (group_carrier M) (\x. (h:V->W)(group_inv M x)) IN B`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    X_GEN_TAC `h:V->W` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x. (cst:A->V->W) a (group_inv M x)) =
        cst a`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[GROUP_INV];
          ASM_REWRITE_TAC[]];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[hopf_order] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
    EXPAND_TAC "B" THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    EXPAND_TAC "S" THEN
    MATCH_MP_TAC FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["P"; "cst"] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_PRODUCT_RING_POINTWISE THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    MAP_EVERY EXPAND_TAC ["B"; "P"] THEN
    MATCH_MP_TAC FUNCTION_ALGEBRA_COMULTIPLICATION_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:V->W` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
     ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "FINITE"))
            (concl th) &&
        (let c = snd(strip_forall(concl th)) in
         is_imp c && is_exists(rand c)))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(u:A->W) a IN ring_carrier w` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [ring_homomorphism] o
          check (fun th -> concl th =
                           `ring_homomorphism(r:A ring,w:W ring) u`)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`{ARB:J}`; `\t:J. (cst:A->V->W) a`;
        `\t:J. ring_1(P:(V->W) ring)`] THEN
      ASM_SIMP_TAC[FINITE_SING; IN_SING; RING_SUM_SING; GROUP_MUL; RING_MUL;
                   RING_1; RING_MUL_RID]];
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    REMOVE_THEN "sep" (MP_TAC o SPECL [`x:V`; `y:V`]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:V->W` o check (fun th ->
      is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
      can (find_term ((=) `B:(V->W)->bool`)) (concl th) &&
      is_eq(rand(snd(strip_forall(concl th)))))) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The graph of an equivariant homomorphism, and the sup.                    *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_SPAN_IN_SUBRING = prove
 (`!r w (u:A->W) (N:V->bool) D n (b:num->V->W) f c.
        ring_homomorphism(r,w) u /\
        D subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN D) /\
        (!i. i < n ==> b i IN D) /\
        f IN EXTENSIONAL N /\
        (!i. i < n ==> c i IN ring_carrier r) /\
        (!x. x IN N
             ==> f x = ring_sum w {i | i < n} (\i. ring_mul w (u(c i)) (b i x)))
        ==> f IN D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f = ring_sum (product_ring N (\x:V. w)) {i:num | i < n}
          (\i. ring_mul (product_ring N (\x. w))
                 (RESTRICTION N (\x:V. (u:A->W)(c i))) ((b:num->V->W) i))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I
                [subring_of]) THEN
    ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `N:V->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`product_ring N (\x:V. (w:W ring))`;
                   `{i:num | i < n}`;
                   `\i:num. ring_mul (product_ring N (\x:V. (w:W ring)))
                     (RESTRICTION N (\x:V. (u:A->W)(c i))) ((b:num->V->W) i)`]
                   RING_SUM) THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN];
    ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_RING_SUM_EVAL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION]);;

let HOPF_ORDER_GRAPH = prove
 (`!r w (u:A->W) (M1:V group) m1 B1 (M2:X group) m2 B2 ph.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M1 /\ FINITE(group_carrier M1) /\
        FINITE(group_carrier M2) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M1,M1) (m1 g) /\
                 IMAGE (m1 g) (group_carrier M1) = group_carrier M1 /\
                 IMAGE (m2 g) (group_carrier M2) = group_carrier M2) /\
        hopf_order (r,w) u M1 m1 B1 /\ hopf_order (r,w) u M2 m2 B2 /\
        group_homomorphism (M1,M2) ph /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M1
               ==> ph(m1 g x) = m2 g (ph x))
        ==> ?D. hopf_order (r,w) u M1 m1 D /\ B1 SUBSET D /\
                IMAGE (\f. RESTRICTION (group_carrier M1) (f o ph)) B2
                SUBSET D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M1:V group`;
                 `m1:(W->W)->V->V`; `B1:(V->W)->bool`]
                   HOPF_ORDER_FREE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M2:X group`;
                 `m2:(W->W)->X->X`; `B2:(X->W)->bool`]
                   HOPF_ORDER_FREE_BASIS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:num->X->W` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:num->V->W` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `cst = \a:A. RESTRICTION (group_carrier(M1:V group)) (\x. (u:A->W) a)` THEN
  ABBREV_TAC
   `Sg = IMAGE (b1:num->V->W) {i | i < CARD(group_carrier(M1:V group))} UNION
         IMAGE (\i. RESTRICTION (group_carrier M1)
                      ((b2:num->X->W) i o (ph:V->X)))
                        {i | i < CARD(group_carrier(M2:X group))}` THEN
  ABBREV_TAC
   `D = ring_carrier(subring_generated
          (product_ring (group_carrier M1) (\x:V. (w:W ring)))
          (Sg UNION IMAGE (cst:A->V->W) (ring_carrier r)))` THEN
  EXISTS_TAC `D:(V->W)->bool` THEN
  SUBGOAL_THEN
   `(D:(V->W)->bool) subring_of product_ring (group_carrier M1) (\x:V. w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r ==> (cst:A->V->W) a IN D`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "D" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    EXPAND_TAC "cst" THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M1 ==> (ph:V->X) x IN group_carrier M2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (M1:V group,M2:X group) ph` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i < CARD(group_carrier(M1:V group)) ==> (b1:num->V->W) i IN D) /\
    (!i. i < CARD(group_carrier(M2:X group))
         ==> RESTRICTION (group_carrier M1)
               ((b2:num->X->W) i o (ph:V->X)) IN D)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN EXPAND_TAC "D" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    (CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "Sg" THEN ASM SET_TAC[]]) THENL
     [UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M1:V group) m1
                   (B1:(V->W)->bool)` THEN
      REWRITE_TAC[hopf_order; subring_of; SUBSET] THEN ASM_SMT_TAC[];
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; o_THM] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `u:A->W`; `M2:X group`; `m2:(W->W)->X->X`;
        `B2:(X->W)->bool`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B1:(V->W)->bool) SUBSET D` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `B1:(V->W)->bool`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_exists(rand c)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M1:V->bool`;
      `CARD(group_carrier(M1:V group))`; `b1:num->V->W`; `c:num->A`] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    SUBGOAL_THEN
     `!a:A. RESTRICTION (group_carrier M1) (\x:V. (u:A->W) a) = cst a`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "cst" THEN REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOPF_ORDER_EXTENSIONAL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`;
                          `m1:(W->W)->V->V`; `B1:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f. RESTRICTION (group_carrier M1) (f o (ph:V->X)))
          (B2:(X->W)->bool) SUBSET D`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:X->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:X->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `B2:(X->W)->bool`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_exists(rand c)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M1:V->bool`;
      `CARD(group_carrier(M2:X group))`;
      `\i. RESTRICTION (group_carrier M1) ((b2:num->X->W) i o (ph:V->X))`;
      `c:num->A`] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    SUBGOAL_THEN
     `!a:A. RESTRICTION (group_carrier M1) (\x:V. (u:A->W) a) = cst a`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "cst" THEN REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "D" THEN EXPAND_TAC "cst" THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:J`] HOPF_ORDER_GENERATORS) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated
       (product_ring (group_carrier M1) (\x:V. (w:W ring)))
       (Sg UNION IMAGE (\a:A. RESTRICTION (group_carrier M1) (\x. (u:A->W) a))
                       (ring_carrier r))) = D`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "D" THEN EXPAND_TAC "cst" THEN REFL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(Sg:(V->W)->bool) SUBSET D` ASSUME_TAC THENL
   [EXPAND_TAC "Sg" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "Sg" THEN SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ASM_SMT_TAC[SUBSET_TRANS; subring_of];
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM] THENL
   [MATCH_MP_TAC HOPF_ORDER_VALUES_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`M1:V group`; `m1:(W->W)->V->V`; `B1:(V->W)->bool`];
    MATCH_MP_TAC HOPF_ORDER_VALUES_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
      [`M2:X group`; `m2:(W->W)->X->X`; `B2:(X->W)->bool`]] THEN
  ASM_SIMP_TAC[];
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `(m1:(W->W)->V->V) g x IN group_carrier M1` ASSUME_TAC THENL
    [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC]) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM] THENL
   [MATCH_MP_TAC HOPF_ORDER_EQUIVARIANT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`; `M1:V group`;
                          `B1:(V->W)->bool`];
    MATCH_MP_TAC HOPF_ORDER_EQUIVARIANT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`; `M2:X group`;
                          `B2:(X->W)->bool`]] THEN
  ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
  UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M1:V group) m1 (B1:(V->W)->bool)` THEN
  REWRITE_TAC[hopf_order] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `B1:(V->W)->bool`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_exists(rand c)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  DISJ1_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[ETA_AX];
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `h:V->W` THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `i:num`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `(B1:(V->W)->bool) SUBSET D`)) THEN
    UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M1:V group) m1
                 (B1:(V->W)->bool)` THEN
    REWRITE_TAC[hopf_order] THEN
    DISCH_THEN(MATCH_MP_TAC o last o butlast o CONJUNCTS) THEN
    ASM_SIMP_TAC[ETA_AX];
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term ((=) `B2:(X->W)->bool`)) (concl th) &&
      can (term_match [] `s SUBSET (t:A->bool)`) (concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier M2)
                  (\y:X. (b2:num->X->W) i (group_inv M2 y))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
      X_GEN_TAC `x:V` THEN ASM_CASES_TAC `(x:V) IN group_carrier M1` THEN
      ASM_SIMP_TAC[GROUP_INV; MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
       `group_homomorphism (M1:V group,M2:X group) ph`)];
      UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M2:X group) m2
                   (B2:(X->W)->bool)` THEN
      REWRITE_TAC[hopf_order] THEN
      DISCH_THEN(MATCH_MP_TAC o last o butlast o CONJUNCTS) THEN
      ASM_SIMP_TAC[ETA_AX]]];
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `h:V->W` THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `i:num`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
   [UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M1:V group) m1
                 (B1:(V->W)->bool)` THEN
    REWRITE_TAC[hopf_order] THEN
    DISCH_THEN(MP_TAC o SPEC `(b1:num->V->W) i` o last o butlast o butlast o
               CONJUNCTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f1:num->V->W`
      (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
      [`{k:num | k < n}`; `f1:num->V->W`; `f2:num->V->W`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET];
    UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M2:X group) m2
                 (B2:(X->W)->bool)` THEN
    REWRITE_TAC[hopf_order] THEN
    DISCH_THEN(MP_TAC o SPEC `(b2:num->X->W) i` o last o butlast o butlast o
               CONJUNCTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f1:num->X->W`
      (X_CHOOSE_THEN `f2:num->X->W` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`{k:num | k < n}`;
      `\k. RESTRICTION (group_carrier M1) ((f1:num->X->W) k o (ph:V->X))`;
      `\k. RESTRICTION (group_carrier M1) ((f2:num->X->W) k o (ph:V->X))`] THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term ((=) `B2:(X->W)->bool`)) (concl th) &&
        can (term_match [] `s SUBSET (t:A->bool)`) (concl th))) THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM; GROUP_MUL;
                   MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
                    `group_homomorphism (M1:V group,M2:X group) ph`)]]]]);;

let HOPF_ORDER_SUP = prove
 (`!r w (u:A->W) (M:V group) m B1 B2.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B1 /\ hopf_order (r,w) u M m B2
        ==> ?D. hopf_order (r,w) u M m D /\ B1 SUBSET D /\ B2 SUBSET D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B1:(V->W)->bool`; `M:V group`;
                 `m:(W->W)->V->V`; `B2:(V->W)->bool`; `\x:V. x`]
    HOPF_ORDER_GRAPH) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:(V->W)->bool` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:V->W. x IN s ==> f x = x) ==> IMAGE f s SUBSET t ==> s SUBSET t`) THEN
  X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
  REWRITE_TAC[o_DEF; ETA_AX; RESTRICTION_FIXPOINT] THEN
  ASM_SMT_TAC[HOPF_ORDER_EXTENSIONAL]);;

(* ------------------------------------------------------------------------- *)
(* Base change to a larger subring of w, and descent.                        *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_BASE_CHANGE = prove
 (`!r w (u:A->W) (M:V group) m B O.
        ring_homomorphism(r,w) u /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g)) /\
        hopf_order (r,w) u M m B /\
        O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O
        ==> hopf_order (subring_generated w O,w) (\x. x) M m
              (ring_carrier(subring_generated
                 (product_ring (group_carrier M) (\x. w))
                 (B UNION
                  IMAGE (\a. RESTRICTION (group_carrier M) (\x. a)) O)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`)) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated w O) = (O:W->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated
      (product_ring (group_carrier M) (\x:V. (w:W ring))) B) = B`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. FINITE g /\ g SUBSET (B:(V->W)->bool) /\
        ring_span (r,product_ring (group_carrier M) (\x:V. (w:W ring)))
          (\a:A. RESTRICTION (group_carrier M) (\x. (u:A->W) a)) g = B`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_algebra] o
      check (fun th -> is_comb(concl th) &&
             can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "finite_algebra")) (concl th))) THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP
      FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN (CONJUNCT1 th)) THEN
      MP_TAC(CONJUNCT2 th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(V->W)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SPAN_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN O
        ==> RESTRICTION (group_carrier M) (\x:V. a) IN
            ring_carrier(product_ring (group_carrier M) (\x:V. (w:W ring)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `(O:W->bool) subring_of w` THEN SIMP_TAC[subring_of];
      ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; RESTRICTION] THEN
    REPEAT STRIP_TAC THENL
     [REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> concl th = `O SUBSET ring_carrier(w:W ring)`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `B SUBSET ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x:V. (w:W ring)))
       (g UNION IMAGE (\a. RESTRICTION (group_carrier M) (\x:V. a)) O))`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS
     `ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x:V. (w:W ring)))
       (IMAGE (\a:A. RESTRICTION (group_carrier M) (\x. (u:A->W) a))
              (ring_carrier r) UNION g))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_eq(concl th) &&
           can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_span")) (concl th)
        then GEN_REWRITE_TAC LAND_CONV [SYM th] else NO_TAC) THEN
      REWRITE_TAC[RING_SPAN_SUBSET_SUBRING_GENERATED];
      MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_UNION;
                  IN_IMAGE] THEN
      CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `(u:A->W) a` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `IMAGE (u:A->W) (ring_carrier r) SUBSET O` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x:V. (w:W ring)))
       (B UNION IMAGE (\a. RESTRICTION (group_carrier M) (\x:V. a)) O)) =
    ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x:V. (w:W ring)))
       (g UNION IMAGE (\a. RESTRICTION (group_carrier M) (\x:V. a)) O))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED; UNION_SUBSET] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:W` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `a:W` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
      UNDISCH_TAC `(g:(V->W)->bool) SUBSET B` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(subring_generated w O,w) (\x:W. x))
        ==> s IN group_carrier(galois_group(r,w) (u:A->W))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `s:W->W` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `IMAGE (u:A->W) (ring_carrier r) SUBSET O` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x y. f IN B /\ x IN group_carrier M /\ y IN group_carrier M /\
            (!h:V->W. h IN g ==> h x = h y)
            ==> (f:V->W) x = f y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:V->W) IN B` THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_span")) (concl th)
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th] else NO_TAC) THEN
    SPEC_TAC(`f:V->W`,`f:V->W`) THEN REWRITE_TAC[GSYM SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC ring_span_INDUCT THEN
    ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `h:V->W` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `g:(V->W)->bool`)) (concl th) &&
      can (find_term ((=) `y:V`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated w (O:W->bool)`; `w:W ring`; `\x:W. x`;
                 `M:V group`; `m:(W->W)->V->V`; `g:(V->W)->bool`]
    (INST_TYPE [`:num`,`:J`] HOPF_ORDER_GENERATORS)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
    ASM_SIMP_TAC[];
    TRANS_TAC SUBSET_TRANS `B:(V->W)->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(B:(V->W)->bool) subring_of product_ring (group_carrier M) (\x:V. w)` THEN
    SIMP_TAC[subring_of];
    MAP_EVERY X_GEN_TAC [`h:V->W`; `x:V`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[I_DEF] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOPF_ORDER_VALUES_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`M:V group`; `m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:(V->W)->bool) SUBSET B` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`h:V->W`; `s:W->W`; `x:V`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`; `h:V->W`; `s:W->W`;
                   `x:V`] HOPF_ORDER_EQUIVARIANT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(g:(V->W)->bool) SUBSET B` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_eq(rand c) && is_var(lhs(rand c))))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `g:(V->W)->bool`)) (concl th) &&
      can (find_term ((=) `B:(V->W)->bool`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_eq(rand c)))) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_comb(concl th) && is_comb(rator(concl th)) &&
      (try fst(dest_const(rator(rator(concl th)))) = "SUBSET" &&
           lhand(concl th) = `B:(V->W)->bool`
       with Failure _ -> false))) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `group_inv (M:V group)`)) (concl th))) THEN
    UNDISCH_TAC `(g:(V->W)->bool) SUBSET B` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:V->W) IN B` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:(V->W)->bool) SUBSET B` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `h:V->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_mul (M:V group)`)) (concl th) &&
        (let c = snd(strip_forall(concl th)) in
         is_imp c && is_exists(rand c)))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f1:num->V->W`
      (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
      [`{i:num | i < n}`; `f1:num->V->W`; `f2:num->V->W`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_comb(concl th) && is_comb(rator(concl th)) &&
      (try fst(dest_const(rator(rator(concl th)))) = "SUBSET" &&
           lhand(concl th) = `B:(V->W)->bool`
       with Failure _ -> false))) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The dual, the trace ideal and the Frobenius property.                     *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_DUAL_CONVOLUTION = prove
 (`!r w (u:A->W) (M:V group) m B a f.
        field w /\ ring_homomorphism(r,w) u /\ FINITE(group_carrier M) /\
        hopf_order (r,w) u M m B /\
        (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
        (!g. g IN B
             ==> ring_sum w (group_carrier M) (\x. ring_mul w (a x) (g x)) IN
                 IMAGE u (ring_carrier r)) /\
        f IN B
        ==> RESTRICTION (group_carrier M)
              (\y. ring_sum w (group_carrier M)
                     (\z. ring_mul w (a z) (f(group_mul M z (group_inv M y)))))
            IN B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order]) THEN
  UNDISCH_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\
          (!f. f IN B ==> (f:V->W) x = f y) ==> x = y` (K ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_mul (M:V group)`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_exists(rand c)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `p:num->V->W`
    (X_CHOOSE_THEN `q:num->V->W` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!k. k < n ==> ?c. c IN ring_carrier r /\
                      ring_sum w (group_carrier M)
                        (\x. ring_mul w ((a:V->W) x) ((p:num->V->W) k x)) =
                      (u:A->W) c`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(p:num->V->W) k` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
          (concl th) &&
      can (find_term ((=) `a:V->W`)) (concl th))) THEN
    ASM_SIMP_TAC[IN_IMAGE] THEN MESON_TAC[];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c"))] THEN
  MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`; `n:num`;
    `\k. RESTRICTION (group_carrier M)
           (\y:V. (q:num->V->W) k (group_inv M y))`;
    `c:num->A`] THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)` THEN
  REWRITE_TAC[hopf_order] THEN
  DISCH_THEN(MATCH_MP_TAC o last o butlast o CONJUNCTS) THEN
  ASM_SIMP_TAC[ETA_AX];
    USE_THEN "c" (fun th -> SIMP_TAC[th]);
    X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (group_carrier M)
     (\z. ring_sum w {k | k < n}
       (\k. ring_mul w (ring_mul w ((a:V->W) z) ((p:num->V->W) k z))
                       ((q:num->V->W) k (group_inv M y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN
      ASM_MESON_TAC[HOPF_ORDER_IN_CARRIER; GROUP_INV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_MESON_TAC[HOPF_ORDER_IN_CARRIER; GROUP_INV];
    ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_MESON_TAC[HOPF_ORDER_IN_CARRIER; GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HOPF_ORDER_IN_CARRIER; GROUP_INV];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_MESON_TAC[HOPF_ORDER_IN_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "c" (fun th -> ASM_SIMP_TAC[th])]);;

let HOPF_ORDER_TRACE_IDEAL = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B
        ==> ?t. t IN ring_carrier r /\ ~(t = ring_0 r) /\
                (?f. f IN B /\ ring_sum w (group_carrier M) f = u t) /\
                (!f. f IN B
                     ==> ?c. c IN ring_carrier r /\
                             ring_sum w (group_carrier M) f =
                             u(ring_mul r t c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `J = {c | c IN ring_carrier r /\
             ?f. f IN (B:(V->W)->bool) /\
                 ring_sum w (group_carrier(M:V group)) f = (u:A->W) c}` THEN
  SUBGOAL_THEN
   `!c. c IN J <=>
        c IN ring_carrier r /\
        ?f. f IN (B:(V->W)->bool) /\
            ring_sum w (group_carrier(M:V group)) f = (u:A->W) c`
  (LABEL_TAC "Jmem") THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN (B:(V->W)->bool)
        ==> ring_sum w (group_carrier(M:V group)) f IN
            IMAGE (u:A->W) (ring_carrier r)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_SUM_IN_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`M:V group`; `m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN (B:(V->W)->bool) /\ x IN group_carrier(M:V group)
          ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (J:A->bool)` ASSUME_TAC THENL
   [USE_THEN "Jmem" (fun th -> REWRITE_TAC[ring_ideal; SUBSET; th]) THEN
    SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_0];
      EXISTS_TAC `ring_0(product_ring (group_carrier M)
                         (\x:V. (w:W ring)))` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
    `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
  TRANS_TAC EQ_TRANS
    `ring_sum (w:W ring) (group_carrier(M:V group)) (\i:V. ring_0 w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[PRODUCT_RING; RESTRICTION];
    REWRITE_TAC[RING_SUM_0]];
      X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
             (X_CHOOSE_THEN `f:V->W` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  EXISTS_TAC `ring_neg
              (product_ring (group_carrier M) (\x:V. (w:W ring))) f` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
    `ring_sum (w:W ring) (group_carrier(M:V group))
     (\i. ring_neg w ((f:V->W) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[PRODUCT_RING; RESTRICTION];
    ASM_SIMP_TAC[RING_SUM_NEG; MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
      `ring_homomorphism(r:A ring,w:W ring) u`)]];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:V->W` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g:V->W` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  EXISTS_TAC `ring_add
              (product_ring (group_carrier M) (\x:V. (w:W ring))) f g` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (w:W ring) (group_carrier(M:V group))
    (\i. ring_add w ((f:V->W) i) (g i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[PRODUCT_RING; RESTRICTION];
    ASM_SIMP_TAC[RING_SUM_ADD; MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
      `ring_homomorphism(r:A ring,w:W ring) u`)]];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:V->W` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN `(u:A->W) x IN ring_carrier w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `x:A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul (product_ring (group_carrier M) (\x:V. (w:W ring)))
                (RESTRICTION (group_carrier M) (\z:V. (u:A->W) x)) f` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (w:W ring) (group_carrier(M:V group))
      (\i. ring_mul w ((u:A->W) x) ((f:V->W) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[PRODUCT_RING; RESTRICTION];
    ASM_SIMP_TAC[RING_SUM_LMUL; MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
      `ring_homomorphism(r:A ring,w:W ring) u`)]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = J`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `PID(r:A ring)` THEN REWRITE_TAC[PID; principal_ideal] THEN
    DISCH_THEN(MP_TAC o SPEC `J:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN J` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "Jmem" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f0:V->W` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!f. f IN B
        ==> ?c. c IN ring_carrier r /\
                ring_sum (w:W ring) (group_carrier(M:V group)) f =
                (u:A->W)(ring_mul r t c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:V->W` o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
          (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(c:A) IN J` MP_TAC THENL
     [USE_THEN "Jmem" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `g:V->W` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if concl th = `ideal_generated r {t:A} = J`
                          then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[MATCH_MP IDEAL_GENERATED_SING
                (ASSUME `(t:A) IN ring_carrier r`)] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check
                  (fun th -> concl th = `t:A = ring_0 r`)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `RESTRICTION (group_carrier M) (\x:V. (u:A->W)(ring_1 r))` o
      check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `ring_mul (r:A ring) (ring_0 r)`))
               (concl th))) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_1]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `ring_sum (w:W ring) (group_carrier(M:V group))
         (RESTRICTION (group_carrier M) (\x:V. (u:A->W)(ring_1 r))) =
         u(ring_mul r (ring_0 r) c)` THEN
    SIMP_TAC[ASSUME `(c:A) IN ring_carrier r`; RING_MUL_LZERO;
             MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
               `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
    SUBGOAL_THEN
     `ring_sum (w:W ring) (group_carrier(M:V group))
         (RESTRICTION (group_carrier M) (\x:V. (u:A->W)(ring_1 r))) =
      ring_of_num w (CARD(group_carrier M))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum (w:W ring) (group_carrier(M:V group)) (\x. ring_1 w)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN
        SIMP_TAC[RESTRICTION; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
          `ring_homomorphism(r:A ring,w:W ring) u`)];
        SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM;
                 ASSUME `FINITE(group_carrier(M:V group))`]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `w:W ring` RING_CHAR_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[CARD_EQ_0; ASSUME `FINITE(group_carrier(M:V group))`] THEN
    MESON_TAC[GROUP_ID; NOT_IN_EMPTY];
    EXISTS_TAC `f0:V->W` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ = prove
 (`!w (b:num->X->W) n N c d.
        (!i x. i < n /\ x IN N ==> b i x IN ring_carrier w) /\
        (!a. (!i. i < n ==> a i IN ring_carrier w) /\
             (!x. x IN N
                  ==> ring_sum w {i | i < n} (\i. ring_mul w (a i) (b i x)) =
                      ring_0 w)
             ==> !i. i < n ==> a i = ring_0 w) /\
        (!i. i < n ==> c i IN ring_carrier w /\ d i IN ring_carrier w) /\
        (!x. x IN N
             ==> ring_sum w {i | i < n} (\i. ring_mul w (c i) (b i x)) =
                 ring_sum w {i | i < n} (\i. ring_mul w (d i) (b i x)))
        ==> !i. i < n ==> c i = d i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC `\i. ring_sub w ((c:num->W) i) (d i)`) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {i | i < n}
      (\i. ring_sub w (ring_mul w ((c:num->W) i) ((b:num->X->W) i x))
                      (ring_mul w (d i) (b i x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM]);;

let HOPF_ORDER_DUAL_BASIS = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B
        ==> ?n b (C:V->num->W).
              (!i. i < n ==> b i IN B) /\
              (!x i. x IN group_carrier M /\ i < n
                     ==> C x i IN ring_carrier w) /\
              (!x y. x IN group_carrier M /\ y IN group_carrier M
                     ==> ring_sum w {i | i < n}
                           (\i. ring_mul w (C x i) (b i y)) =
                         if x = y then ring_1 w else ring_0 w) /\
              (!i f. i < n /\ f IN B
                     ==> ring_sum w (group_carrier M)
                           (\x. ring_mul w (C x i) (f x)) IN
                         IMAGE u (ring_carrier r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->V->W` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k y. k < CARD(group_carrier M) /\ y IN group_carrier M
          ==> (b:num->V->W) k y IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?C:V->num->W.
      !x. (!i. i < CARD(group_carrier M) ==> C x i IN ring_carrier w) /\
          !y. y IN group_carrier M
              ==> ring_sum w {i | i < CARD(group_carrier M)}
                    (\i. ring_mul w (C x i) ((b:num->V->W) i y)) =
                  if x = y then ring_1 w else ring_0 w`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:V` THEN
    FIRST_ASSUM(MP_TAC o
      SPEC `\y:V. if x = y then ring_1 w else ring_0 (w:W ring)` o
      check (fun th -> is_forall(concl th) &&
             let c = snd(dest_forall(concl th)) in
             is_imp c && is_forall(lhand c))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      DISCH_THEN(X_CHOOSE_THEN `c:num->W` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `c:num->W` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f y. (!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w) /\
          y IN group_carrier M
          ==> ring_sum w {k | k < CARD(group_carrier M)}
                (\k. ring_mul w (ring_sum w (group_carrier M)
                                   (\x. ring_mul w ((C:V->num->W) x k) (f x)))
                                ((b:num->V->W) k y)) = f y`
  (LABEL_TAC "E") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {k | k < CARD(group_carrier M)}
        (\k. ring_sum w (group_carrier M)
               (\x. ring_mul w (ring_mul w ((C:V->num->W) x k) ((f:V->W) x))
                               ((b:num->V->W) k y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier M)
        (\x. ring_mul w ((f:V->W) x)
               (ring_sum w {k | k < CARD(group_carrier M)}
                  (\k. ring_mul w ((C:V->num->W) x k)
                   ((b:num->V->W) k y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      BETA_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (w:W ring) (ring_mul w a b) c =
        ring_mul w b (ring_mul w a c)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier M)
        (\x. if x = y then (f:V->W) y else ring_0 w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(group_carrier M:V->bool)`; `b:num->V->W`; `C:V->num->W`] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `f:V->W`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
    is_forall(concl th) &&
    let c = snd(dest_forall(concl th)) in
    is_imp c && is_exists(rand c) &&
    (try rand(lhand c) = `B:(V->W)->bool` with Failure _ -> false))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span"))) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(c:num->A) i` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`w:W ring`; `b:num->V->W`; `CARD(group_carrier M:V->bool)`;
    `group_carrier M:V->bool`;
    `\k. ring_sum w (group_carrier M)
           (\x. ring_mul w ((C:V->num->W) x k) ((f:V->W) x))`;
    `\k. (u:A->W)((c:num->A) k)`] FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[RING_SUM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(f:V->W) y` THEN CONJ_TAC THENL
       [USE_THEN "E" MATCH_MP_TAC THEN
        ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER];
        USE_THEN "span" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

let GROUP_FUNCTION_DELTA_EXPANSION = prove
 (`!w (M:V group) n (b:num->V->W) (C:V->num->W) a x y.
        FINITE(group_carrier M) /\
        (!i v. i < n /\ v IN group_carrier M ==> b i v IN ring_carrier w) /\
        (!x i. x IN group_carrier M /\ i < n ==> C x i IN ring_carrier w) /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M
               ==> ring_sum w {i | i < n} (\i. ring_mul w (C x i) (b i y)) =
                   if x = y then ring_1 w else ring_0 w) /\
        (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
        x IN group_carrier M /\ y IN group_carrier M
        ==> ring_sum w {i | i < n}
              (\i. ring_mul w (C x i)
                     (ring_sum w (group_carrier M)
                        (\z. ring_mul w (a z)
                               (b i (group_mul M z (group_inv M y)))))) =
            a(group_mul M x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_inv M (y:V) IN group_carrier M` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {i | i < n}
      (\i. ring_sum w (group_carrier M)
             (\z. ring_mul w ((C:V->num->W) x i)
                    (ring_mul w ((a:V->W) z)
                       ((b:num->V->W) i
                        (group_mul M z (group_inv M y))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (group_carrier M)
      (\z. ring_mul w ((a:V->W) z)
             (ring_sum w {i | i < n}
                (\i. ring_mul w ((C:V->num->W) x i)
                       ((b:num->V->W) i
                        (group_mul M z (group_inv M y))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    BETA_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[GROUP_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(GEN_ALL(RING_RULE
     `ring_mul (w:W ring) c (ring_mul w a b) =
      ring_mul w a (ring_mul w c b)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (group_carrier M)
      (\z. if z = group_mul M x y then (a:V->W)(group_mul M x y)
           else ring_0 w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL [`M:V group`; `x:V`; `y:V`; `z:V`] (GROUP_RULE
     `!G x y z:V. x IN group_carrier G /\ y IN group_carrier G /\
                  z IN group_carrier G
                  ==> (x = group_mul G z (group_inv G y) <=>
                       z = group_mul G x y)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; GROUP_MUL];
    ASM_SIMP_TAC[RING_SUM_DELTA; GROUP_MUL]]);;

let HOPF_ORDER_FROBENIUS_LEMMA = prove
 (`!r w (u:A->W) (M:V group) m B n (b:num->V->W) (C:V->num->W) a f0.
        field w /\ ring_homomorphism(r,w) u /\ FINITE(group_carrier M) /\
        hopf_order (r,w) u M m B /\
        (!i. i < n ==> b i IN B) /\
        (!x i. x IN group_carrier M /\ i < n ==> C x i IN ring_carrier w) /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M
               ==> ring_sum w {i | i < n} (\i. ring_mul w (C x i) (b i y)) =
                   if x = y then ring_1 w else ring_0 w) /\
        (!i f. i < n /\ f IN B
               ==> ring_sum w (group_carrier M)
                     (\x. ring_mul w (C x i) (f x)) IN
                   IMAGE u (ring_carrier r)) /\
        (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
        (!g. g IN B
             ==> ring_sum w (group_carrier M) (\x. ring_mul w (a x) (g x)) IN
                 IMAGE u (ring_carrier r)) /\
        f0 IN B
        ==> ring_mul w (a(group_id M)) (ring_sum w (group_carrier M) f0) IN
            IMAGE u (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i v. i < n /\ v IN group_carrier M
          ==> (b:num->V->W) i v IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M ==> (f0:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> RESTRICTION (group_carrier M)
             (\y. ring_sum w (group_carrier M)
                    (\z. ring_mul w ((a:V->W) z)
                           ((b:num->V->W) i (group_mul M z (group_inv M y)))))
            IN B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_DUAL_CONVOLUTION THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `m:(W->W)->V->V`] THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul (product_ring (group_carrier M) (\x:V. w))
              (RESTRICTION (group_carrier M)
                (\x. RESTRICTION (group_carrier M)
                      (\y. ring_sum w (group_carrier M)
                         (\z. ring_mul w ((a:V->W) z)
                            ((b:num->V->W) i
                               (group_mul M z (group_inv M y)))))
                      (group_inv M x)))
              (f0:V->W) IN B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)` THEN
    REWRITE_TAC[hopf_order] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `group_inv (M:V group)`)) (concl th))) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul w ((a:V->W)(group_id M)) (ring_sum w (group_carrier M) (f0:V->W)) =
    ring_sum w {i | i < n}
      (\i. ring_sum w (group_carrier M)
             (\x. ring_mul w ((C:V->num->W) x i)
                    (ring_mul (product_ring (group_carrier M) (\x:V. w))
                       (RESTRICTION (group_carrier M)
                         (\x. RESTRICTION (group_carrier M)
                               (\y. ring_sum w (group_carrier M)
                                  (\z. ring_mul w (a z)
                                     ((b:num->V->W) i
                                        (group_mul M z (group_inv M y)))))
                               (group_inv M x)))
                       f0 x)))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IN_SUBRING_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C:V->num->W`)) (concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
            (concl th))) THEN
      ASM_SIMP_TAC[ETA_AX]]] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `group_inv M (x:V) IN group_carrier M` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {i | i < n}
      (\i. ring_mul w (ring_mul w ((C:V->num->W) x i)
             (ring_sum w (group_carrier M)
                (\z. ring_mul w ((a:V->W) z)
                       ((b:num->V->W) i
                          (group_mul M z (group_inv M (group_inv M x)))))))
           ((f0:V->W) x))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUM];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `M:V group`; `n:num`; `b:num->V->W`;
                   `C:V->num->W`; `a:V->W`; `x:V`; `group_inv M (x:V)`]
      GROUP_FUNCTION_DELTA_EXPANSION) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION; GROUP_INV] THEN
    MATCH_MP_TAC(GEN_ALL(RING_RULE
     `ring_mul (w:W ring) (ring_mul w c h) f =
      ring_mul w c (ring_mul w h f)`)) THEN
    ASM_SIMP_TAC[RING_SUM]]);;

let HOPF_ORDER_FROBENIUS = prove
 (`!r w (u:A->W) (M:V group) m B a f0.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B /\
        (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
        (!g. g IN B
             ==> ring_sum w (group_carrier M) (\x. ring_mul w (a x) (g x)) IN
                 IMAGE u (ring_carrier r)) /\
        f0 IN B
        ==> RESTRICTION (group_carrier M)
              (\x. ring_mul w (ring_sum w (group_carrier M) f0) (a x)) IN B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->V->W`
    (X_CHOOSE_THEN `C:V->num->W` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!i v. i < n /\ v IN group_carrier M
          ==> (b:num->V->W) i v IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul w ((C:V->num->W) (group_id M) i)
                       (ring_sum w (group_carrier M) (f0:V->W)) IN
            IMAGE (u:A->W) (ring_carrier r)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`; `n:num`;
                   `b:num->V->W`; `C:V->num->W`; `\x:V. (C:V->num->W) x i`;
                   `f0:V->W`] HOPF_ORDER_FROBENIUS_LEMMA) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`)) THEN
  UNDISCH_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\
          (!f. f IN B ==> (f:V->W) x = f y) ==> x = y` (K ALL_TAC) THEN
  MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`; `n:num`;
    `\i. RESTRICTION (group_carrier M)
           (\y. ring_sum w (group_carrier M)
                  (\z. ring_mul w ((a:V->W) z)
                         ((b:num->V->W) i (group_mul M z (group_inv M y)))))`;
    `c:num->A`] THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOPF_ORDER_DUAL_CONVOLUTION THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `m:(W->W)->V->V`] THEN
    ASM_SIMP_TAC[ETA_AX];
    USE_THEN "c" (fun th -> SIMP_TAC[th]);
    X_GEN_TAC `y:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {i | i < n}
        (\i. ring_mul w
               (ring_mul w ((C:V->num->W) (group_id M) i)
                           (ring_sum w (group_carrier M) (f0:V->W)))
               (ring_sum w (group_carrier M)
                  (\z. ring_mul w ((a:V->W) z)
                         ((b:num->V->W) i
                          (group_mul M z (group_inv M y))))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`w:W ring`; `M:V group`; `n:num`; `b:num->V->W`;
                     `C:V->num->W`; `a:V->W`; `group_id M:V`; `y:V`]
        GROUP_FUNCTION_DELTA_EXPANSION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP GROUP_MUL_LID
                  (ASSUME `(y:V) IN group_carrier M`)] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_SUM; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[RING_SUM; GROUP_ID];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (w:W ring) s (ring_mul w c h) =
        ring_mul w (ring_mul w c s) h`)) THEN
      ASM_SIMP_TAC[RING_SUM; GROUP_ID];
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "c" (fun th -> ASM_SIMP_TAC[th])]]);;

let HOPF_ORDER_DELTA_DUAL = prove
 (`!r w (u:A->W) (M:V group) m B f.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> m g (group_id M) = group_id M) /\
        hopf_order (r,w) u M m B /\ f IN B
        ==> ring_sum w (group_carrier M)
              (\x. ring_mul w (if x = group_id M then ring_1 w else ring_0 w)
                              (f x)) IN
            IMAGE u (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w (group_carrier M)
      (\x. ring_mul w (if x = group_id M then ring_1 w else ring_0 w)
                      ((f:V->W) x)) = f(group_id M)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier M)
        (\x. if x = group_id M then (f:V->W)(group_id M) else ring_0 w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; GROUP_ID];
      ASM_SIMP_TAC[RING_SUM_DELTA; GROUP_ID]];
    MATCH_MP_TAC HOPF_ORDER_COUNIT THEN
    MAP_EVERY EXISTS_TAC [`w:W ring`; `m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let HOPF_ORDER_INTEGRAL = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M /\
                 m g (group_id M) = group_id M) /\
        hopf_order (r,w) u M m B
        ==> ?t. t IN ring_carrier r /\ ~(t = ring_0 r) /\
                RESTRICTION (group_carrier M)
                  (\x. if x = group_id M then u t else ring_0 w) IN B /\
                (!f. f IN B
                     ==> ?c. c IN ring_carrier r /\
                             ring_sum w (group_carrier M) f =
                             u(ring_mul r t c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`]
                   HOPF_ORDER_TRACE_IDEAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f0:V->W` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
  EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`;
                 `\x:V. if x = group_id M then ring_1 w else ring_0 (w:W ring)`;
                 `f0:V->W`] HOPF_ORDER_FROBENIUS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_DELTA_DUAL THEN
      MAP_EVERY EXISTS_TAC [`m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC(MESON[] `(x:V->W) = y ==> x IN B ==> y IN B`) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->W) t IN ring_carrier w` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* Averaging over a subgroup, and the five lemma.                            *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_AVERAGE = prove
 (`!r w (u:A->W) (M:V group) m B N t g.
        field w /\ ring_homomorphism(r,w) u /\ FINITE(group_carrier M) /\
        hopf_order (r,w) u M m B /\ N subgroup_of M /\
        t IN ring_carrier r /\ ~(u t = ring_0 w) /\
        (!f. f IN B
             ==> ?d. d IN ring_carrier r /\
                     ring_sum w N f = u(ring_mul r t d)) /\
        g IN B
        ==> ?c. c IN B /\
                (!z y. z IN group_carrier M /\ y IN N
                       ==> c(group_mul M z y) = c z) /\
                (!z. z IN group_carrier M
                     ==> ring_sum w N (\y. g(group_mul M z y)) =
                         ring_mul w (u t) (c z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`)) THEN
  UNDISCH_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\
          (!f. f IN B ==> (f:V->W) x = f y) ==> x = y` (K ALL_TAC) THEN
  SUBGOAL_THEN `N SUBSET group_carrier(M:V group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(N:V->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN B /\ x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:V->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_mul (M:V group)`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_exists(rand c)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `p:num->V->W`
    (X_CHOOSE_THEN `q:num->V->W` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!j. j < k ==> ?d. d IN ring_carrier r /\
                      ring_sum w N ((q:num->V->W) j) =
                      (u:A->W)(ring_mul r t d)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_mul (r:A ring) t`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->A` (LABEL_TAC "d") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier M
        ==> ring_sum w N (\y. (g:V->W)(group_mul M z y)) =
            ring_mul w ((u:A->W) t)
              (ring_sum w {j | j < k}
                 (\j. ring_mul w (u((d:num->A) j)) ((p:num->V->W) j z)))`
  (LABEL_TAC "avg") THENL
   [X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->W) t IN ring_carrier w` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. j < k ==> (u:A->W)((d:num->A) j) IN ring_carrier w`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w N
        (\y. ring_sum w {j | j < k}
               (\j. ring_mul w ((p:num->V->W) j z) ((q:num->V->W) j y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN
    USE_THEN "d" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
      `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
    MATCH_MP_TAC(GEN_ALL(RING_RULE
     `ring_mul (w:W ring) a (ring_mul w b c) =
      ring_mul w b (ring_mul w c a)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier M)
      (\z. ring_sum w {j | j < k}
             (\j. ring_mul w ((u:A->W)((d:num->A) j))
              ((p:num->V->W) j z)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`; `k:num`;
      `p:num->V->W`; `d:num->A`] THEN
    ASM_SIMP_TAC[RESTRICTION; RESTRICTION_IN_EXTENSIONAL];
    MAP_EVERY X_GEN_TAC [`z:V`; `y:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:V) IN group_carrier M /\ group_mul M z y IN group_carrier M`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`w:W ring`; `(u:A->W) t`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUM] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    USE_THEN "avg" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(z:V) IN group_carrier M`));
                  GSYM(MATCH_MP th (ASSUME
                    `group_mul M (z:V) y IN group_carrier M`))]) THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\x:V. group_mul M y x` THEN
    EXISTS_TAC `\x:V. group_mul M (group_inv M y) x` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(x:V) IN group_carrier M` ASSUME_TAC THENL
      [ASM SET_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    ASM_MESON_TAC[subgroup_of];
    ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Invariants of a subgroup, and the quotient Hopf order.                    *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_INVARIANTS_SUBALGEBRA = prove
 (`!r w (u:A->W) (M:V group) m B N.
        PID r /\ ring_homomorphism(r,w) u /\ hopf_order (r,w) u M m B /\
        N subgroup_of M
        ==> {f | f IN B /\
                 !x y. x IN group_carrier M /\ y IN N
                       ==> f(group_mul M x y) = f x}
            subring_of product_ring (group_carrier M) (\x. w) /\
            (!a. a IN ring_carrier r
                 ==> RESTRICTION (group_carrier M) (\x. u a) IN
                     {f | f IN B /\
                          !x y. x IN group_carrier M /\ y IN N
                                ==> f(group_mul M x y) = f x}) /\
            finite_algebra
             (r,subring_generated (product_ring (group_carrier M) (\x. w))
                  {f | f IN B /\
                       !x y. x IN group_carrier M /\ y IN N
                             ==> f(group_mul M x y) = f x})
             (\a. RESTRICTION (group_carrier M) (\x. u a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`)) THEN
  SUBGOAL_THEN `N SUBSET group_carrier(M:V group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN N
          ==> group_mul M x y IN group_carrier(M:V group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; GROUP_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `IV = {f | f IN B /\
              !x y. x IN group_carrier M /\ y IN N
                    ==> (f:V->W)(group_mul M x y) = f x}` THEN
  SUBGOAL_THEN
   `!f. f IN IV <=>
        f IN B /\
        !x y. x IN group_carrier M /\ y IN N
              ==> (f:V->W)(group_mul M x y) = f x`
  (LABEL_TAC "IV") THENL
   [EXPAND_TAC "IV" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `IV SUBSET (B:(V->W)->bool)` ASSUME_TAC THENL
   [USE_THEN "IV" (fun th -> REWRITE_TAC[SUBSET; th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IV subring_of product_ring (group_carrier M) (\x:V. (w:W ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[subring_of] THEN
    USE_THEN "IV" (fun th -> REWRITE_TAC[SUBSET; th]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET];
      ASM_SMT_TAC[subring_of];
      ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION];
      ASM_SMT_TAC[subring_of];
      ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION];
      X_GEN_TAC `f:V->W` THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) IN IV`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "IV" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated
      (product_ring (group_carrier M) (\x:V. (w:W ring))) B) = B`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,product_ring (group_carrier M) (\x:V. (w:W ring)))
      (\a:A. RESTRICTION (group_carrier M) (\x. (u:A->W) a))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra] o
      check (fun th -> is_comb(concl th) &&
             can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "finite_algebra")) (concl th))) THEN
    SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. FINITE g /\ g SUBSET (B:(V->W)->bool) /\
        ring_span (r,product_ring (group_carrier M) (\x:V. (w:W ring)))
          (\a:A. RESTRICTION (group_carrier M) (\x. (u:A->W) a)) g = B`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_algebra] o
      check (fun th -> is_comb(concl th) &&
             can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "finite_algebra")) (concl th))) THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP
      FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN (CONJUNCT1 th)) THEN
      MP_TAC(CONJUNCT2 th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(V->W)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SPAN_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_span (r,product_ring (group_carrier M) (\x:V. (w:W ring)))
      (\a:A. RESTRICTION (group_carrier M) (\x. (u:A->W) a)) IV = IV`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC ring_span_INDUCT THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_0 THEN FIRST_ASSUM ACCEPT_TAC;
        SIMP_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
      MATCH_MP_TAC RING_SPAN_SUPERSET THEN
      UNDISCH_TAC
       `(IV:(V->W)->bool) subring_of product_ring (group_carrier M)
        (\x:V. w)` THEN
      SIMP_TAC[subring_of]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `product_ring (group_carrier M) (\x:V. (w:W ring))`;
                 `\a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)`;
                 `g:(V->W)->bool`] NOETHERIAN_MODULE_SUBMODULE_FG) THEN
  ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN
  ANTS_TAC THENL
   [TRANS_TAC SUBSET_TRANS `B:(V->W)->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(B:(V->W)->bool) subring_of product_ring (group_carrier M) (\x:V. w)` THEN
    SIMP_TAC[subring_of];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `IV:(V->W)->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:(V->W)->bool) SUBSET IV` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) <> `IV:(V->W)->bool` &&
         can (find_term ((=) `c:(V->W)->bool`)) (concl th)
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finite_algebra] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated
      (product_ring (group_carrier M) (\x:V. (w:W ring))) IV) = IV`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (r,subring_generated
          (product_ring (group_carrier M) (\x:V. (w:W ring))) IV)
     (\a:A. RESTRICTION (group_carrier M) (\x. (u:A->W) a))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN] THEN
  EXISTS_TAC `c:(V->W)->bool` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_span (r,product_ring (group_carrier M) (\x:V. (w:W ring)))
      (\a:A. RESTRICTION (group_carrier M) (\x. (u:A->W) a)) c` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SPAN_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let HOPF_ORDER_INVARIANTS_COMULTIPLICATION = prove
 (`!r w (u:A->W) (M:V group) m B N f.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B /\ N subgroup_of M /\
        f IN {h | h IN B /\
                  !x y. x IN group_carrier M /\ y IN N
                        ==> h(group_mul M x y) = h x}
        ==> ?n f1 f2.
              (!i. i < n
                   ==> f1 i IN {h | h IN B /\
                                    !x y. x IN group_carrier M /\ y IN N
                                          ==> h(group_mul M x y) = h x} /\
                       f2 i IN {h | h IN B /\
                                    !x y. x IN group_carrier M /\ y IN N
                                          ==> h(group_mul M x y) = h x}) /\
              !x y. x IN group_carrier M /\ y IN group_carrier M
                    ==> f(group_mul M x y) =
                        ring_sum w {i:num | i < n}
                          (\i. ring_mul w (f1 i x) (f2 i y))`,
  let RING_SUM_COEFFICIENTS_TRANSFER = prove
   (`!w (e:num->V->W) (G:num->V->W) (g:num->num->W) c n p x.
          (!m. m < n ==> e m x IN ring_carrier w) /\
          (!l m. l < p /\ m < n ==> g l m IN ring_carrier w) /\
          (!l. l < p ==> c l IN ring_carrier w) /\
          (!l. l < p
               ==> G l x =
                   ring_sum w {m | m < n} (\m. ring_mul w (g l m) (e m x)))
          ==> ring_sum w {l | l < p} (\l. ring_mul w (c l) (G l x)) =
              ring_sum w {m | m < n}
                (\m. ring_mul w
                       (ring_sum w {l | l < p} (\l. ring_mul w (c l) (g l m)))
                       (e m x))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {l | l < p}
        (\l. ring_mul w ((c:num->W) l)
               (ring_sum w {m | m < n}
                  (\m. ring_mul w ((g:num->num->W) l m)
                                  ((e:num->V->W) m x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      MP_TAC(ISPECL [`w:W ring`; `c:num->W`; `g:num->num->W`;
                     `\m. (e:num->V->W) m x`; `p:num`; `n:num`]
        RING_SUM_REEXPAND) THEN
      ASM_SIMP_TAC[]]) in
  let is_indep tm =
    try let c,body = dest_forall tm in
        let i,b2 = dest_forall(rand body) in
        let eq = rand b2 in
        is_eq eq && fst(strip_comb(lhs eq)) = c
    with Failure _ -> false in
  let HIDE_INDEP_TAC =
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o EQT_INTRO o check (is_indep o concl))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`; `N:V->bool`]
    HOPF_ORDER_INVARIANTS_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `IV = {f | f IN B /\
              !x y. x IN group_carrier M /\ y IN N
                    ==> (f:V->W)(group_mul M x y) = f x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN IV <=>
        f IN B /\
        !x y. x IN group_carrier M /\ y IN N
              ==> (f:V->W)(group_mul M x y) = f x`
  (LABEL_TAC "IV") THENL
   [EXPAND_TAC "IV" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `N SUBSET group_carrier(M:V group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->V->W` STRIP_ASSUME_TAC) THEN
  HIDE_INDEP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`;
                 `IV:(V->W)->bool`] FUNCTION_ALGEBRA_FREE_BASIS_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `v:num->V->W`
    STRIP_ASSUME_TAC)) THEN
  HIDE_INDEP_TAC THEN
  SUBGOAL_THEN
   `!i x. i < k /\ x IN group_carrier M
          ==> (v:num->V->W) i x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `B:(V->W)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < CARD(group_carrier(M:V group)) /\ x IN group_carrier M
          ==> (e:num->V->W) i x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `B:(V->W)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!i. i < k ==> c i IN ring_carrier w) /\
        (!x. x IN group_carrier M
             ==> ring_sum w {i:num | i < k}
                   (\i. ring_mul w (c i) ((v:num->V->W) i x)) = ring_0 w)
        ==> !i. i < k ==> c i = ring_0 w`
  (ASSUME_TAC o EQT_INTRO) THENL
   [MP_TAC(ISPECL
         [`r:A ring`; `w:W ring`; `u:A->W`;
          `group_carrier(galois_group(r,w) (u:A->W))`; `m:(W->W)->V->V`;
          `group_carrier M:V->bool`; `v:num->V->W`; `{i:num | i < k}`]
         EQUIVARIANT_FUNCTIONS_INDEPENDENT) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT] THEN
      CONJ_TAC THENL
       [MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_EQUIVARIANT THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                              `B:(V->W)->bool`] THEN
        ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:V->W) IN B /\
    (!x y. x IN group_carrier M /\ y IN N ==> f(group_mul M x y) = f x)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "IV" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(CONJ (CONJUNCT1 th)
                  (CONJ (CONJUNCT1(CONJUNCT2 th))
                        (CONJUNCT1(funpow 4 CONJUNCT2 th))))) o
    GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_mul (M:V group)`)) (concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_exists(rand c)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (X_CHOOSE_THEN `f1:num->V->W`
    (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!i. i < n0
        ==> ?c. (!j. j < CARD(group_carrier(M:V group))
                     ==> c j IN ring_carrier r) /\
                !y. y IN group_carrier M
                    ==> (f2:num->V->W) i y =
                        ring_sum w {j | j < CARD(group_carrier(M:V group))}
                          (\j. ring_mul w ((u:A->W)(c j)) ((e:num->V->W) j y))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = snd(dest_forall(concl th)) in
       is_imp c && is_exists(rand c) &&
       can (find_term ((=) `e:num->V->W`)) c &&
       can (find_term ((=) `u:A->W`)) c))) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->A` (LABEL_TAC "c") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!i x. i < n0 /\ x IN group_carrier M
          ==> (f1:num->V->W) i x IN ring_carrier w /\
              (f2:num->V->W) i x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `B:(V->W)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n0 /\ j < CARD(group_carrier(M:V group))
          ==> (u:A->W)((c:num->num->A) i j) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> (f:V->W)(group_mul M x y) =
              ring_sum w {j | j < CARD(group_carrier(M:V group))}
                (\j. ring_mul w
                       (RESTRICTION (group_carrier M)
                          (\z. ring_sum w {i | i < n0}
                                 (\i. ring_mul w ((f1:num->V->W) i z)
                                        ((u:A->W)((c:num->num->A) i j))))
                          x)
                       ((e:num->V->W) j y))`
  (LABEL_TAC "A") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
        MP_TAC(ISPECL
         [`w:W ring`; `e:num->V->W`; `f2:num->V->W`;
          `\i j. (u:A->W)((c:num->num->A) i j)`;
          `\i. (f1:num->V->W) i x`; `CARD(group_carrier(M:V group))`;
          `n0:num`; `y:V`] RING_SUM_COEFFICIENTS_TRANSFER) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "c" (MP_TAC o SPEC `l:num`) THEN ASM_SIMP_TAC[];
          DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < CARD(group_carrier(M:V group))
        ==> RESTRICTION (group_carrier M)
              (\z. ring_sum w {i | i < n0}
                     (\i. ring_mul w ((f1:num->V->W) i z)
                            ((u:A->W)((c:num->num->A) i j)))) IN B`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`; `n0:num`;
          `f1:num->V->W`; `\i. (c:num->num->A) i j`] THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN N
          ==> !j. j < CARD(group_carrier(M:V group))
                  ==> RESTRICTION (group_carrier M)
                        (\z. ring_sum w {i | i < n0}
                               (\i. ring_mul w ((f1:num->V->W) i z)
                                      ((u:A->W)((c:num->num->A) i j))))
                        (group_mul M x y) =
                      RESTRICTION (group_carrier M)
                        (\z. ring_sum w {i | i < n0}
                               (\i. ring_mul w (f1 i z) (u(c i j))))
                        x`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:V) IN group_carrier M /\ group_mul M x y IN
                  group_carrier M`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; GROUP_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:V`,`:X`]
                 FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
    MAP_EVERY EXISTS_TAC
      [`w:W ring`; `e:num->V->W`; `group_carrier M:V->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                            `m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    USE_THEN "A" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th
                       (CONJ (ASSUME `group_mul M (x:V) y IN group_carrier M`)
                                         (ASSUME `(z:V) IN group_carrier M`)));
                  GSYM(MATCH_MP th (CONJ (ASSUME `(x:V) IN group_carrier M`)
                                         (ASSUME `(z:V) IN group_carrier
                                                  M`)))]) THEN
    SUBGOAL_THEN
     `group_mul M (group_mul M x y) z = group_mul M (group_mul M x z) (y:V)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[abelian_group];
      ASM_SMT_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < CARD(group_carrier(M:V group))
        ==> ?d. (!l. l < k ==> d l IN ring_carrier r) /\
                !x. x IN group_carrier M
                    ==> RESTRICTION (group_carrier M)
                          (\z. ring_sum w {i | i < n0}
                                 (\i. ring_mul w ((f1:num->V->W) i z)
                                        ((u:A->W)((c:num->num->A) i j))))
                          x =
                        ring_sum w {l | l < k}
                          (\l. ring_mul w (u(d l)) ((v:num->V->W) l x))`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = snd(dest_forall(concl th)) in
       is_imp c && is_exists(rand c) &&
       can (find_term ((=) `v:num->V->W`)) c &&
       can (find_term ((=) `u:A->W`)) c))) THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->num->A` (LABEL_TAC "d") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> (f:V->W)(group_mul M x y) =
              ring_sum w {l | l < k}
                (\l. ring_mul w
                       (RESTRICTION (group_carrier M)
                          (\y. ring_sum w {j | j <
                                           CARD(group_carrier(M:V group))}
                                 (\j. ring_mul w ((e:num->V->W) j y)
                                        ((u:A->W)((d:num->num->A) j l))))
                          y)
                       ((v:num->V->W) l x))`
  (LABEL_TAC "D") THENL
   [MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    USE_THEN "A" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(x:V) IN group_carrier M`)
            (ASSUME `(y:V) IN group_carrier M`))]) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `!j. j < CARD(group_carrier(M:V group))
          ==> ring_sum w {i | i < n0}
                (\i. ring_mul w ((f1:num->V->W) i x)
                       ((u:A->W)((c:num->num->A) i j))) IN ring_carrier w`
    ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {j | j < CARD(group_carrier(M:V group))}
        (\j. ring_mul w ((e:num->V->W) j y)
               (ring_sum w {i | i < n0}
                  (\i. ring_mul w ((f1:num->V->W) i x)
                         ((u:A->W)((c:num->num->A) i j)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`w:W ring`; `v:num->V->W`;
      `\j. RESTRICTION (group_carrier M)
             (\z. ring_sum w {i | i < n0}
                    (\i. ring_mul w ((f1:num->V->W) i z)
                           ((u:A->W)((c:num->num->A) i j))))`;
      `\j l. (u:A->W)((d:num->num->A) j l)`;
      `\j. (e:num->V->W) j y`; `k:num`;
      `CARD(group_carrier(M:V group))`; `x:V`]
        RING_SUM_COEFFICIENTS_TRANSFER) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "d" (MP_TAC o SPEC `l:num`) THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l < k
        ==> RESTRICTION (group_carrier M)
              (\y. ring_sum w {j | j < CARD(group_carrier(M:V group))}
                     (\j. ring_mul w ((e:num->V->W) j y)
                            ((u:A->W)((d:num->num->A) j l)))) IN B`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`;
      `CARD(group_carrier(M:V group))`;
      `e:num->V->W`; `\j. (d:num->num->A) j l`] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    X_GEN_TAC `y:V` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "d" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y n. y IN group_carrier M /\ n IN N
          ==> !l. l < k
                  ==> RESTRICTION (group_carrier M)
                        (\y. ring_sum w {j | j < CARD(group_carrier(M:V group))}
                               (\j. ring_mul w ((e:num->V->W) j y)
                                      ((u:A->W)((d:num->num->A) j l))))
                        (group_mul M y n) =
                      RESTRICTION (group_carrier M)
                        (\y. ring_sum w {j | j < CARD(group_carrier(M:V group))}
                               (\j. ring_mul w (e j y) (u(d j l))))
                        y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:V`; `n:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n:V) IN group_carrier M /\ group_mul M y n IN
                  group_carrier M`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; GROUP_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:V`,`:X`]
                 FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
    MAP_EVERY EXISTS_TAC
      [`w:W ring`; `v:num->V->W`; `group_carrier M:V->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                            `m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    USE_THEN "D" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (CONJ (ASSUME `(x:V) IN group_carrier M`)
                                         (ASSUME `group_mul M (y:V) n IN
                                                  group_carrier M`)));
                  GSYM(MATCH_MP th (CONJ (ASSUME `(x:V) IN group_carrier M`)
                                         (ASSUME `(y:V) IN group_carrier
                                                  M`)))]) THEN
    SUBGOAL_THEN
     `group_mul M x (group_mul M y n) = group_mul M (group_mul M x y) (n:V)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `f:V->W`)) (concl th) &&
      can (find_term ((=) `N:V->bool`)) (concl th) &&
      not(can (find_term
               (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
              (concl th)))) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`k:num`; `v:num->V->W`;
    `\l. RESTRICTION (group_carrier M)
           (\y. ring_sum w {j | j < CARD(group_carrier(M:V group))}
                  (\j. ring_mul w ((e:num->V->W) j y)
                         ((u:A->W)((d:num->num->A) j l))))`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
  USE_THEN "D" (fun th -> REWRITE_TAC[MATCH_MP th
    (CONJ (ASSUME `(x:V) IN group_carrier M`)
          (ASSUME `(y:V) IN group_carrier M`))]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                        `m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
  ASM_SIMP_TAC[]);;

let HOPF_ORDER_INVARIANTS_SEPARATING = prove
 (`!r w (u:A->W) (M:V group) m B N x y.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M /\
                 IMAGE (m g) N = N /\ m g (group_id M) = group_id M) /\
        hopf_order (r,w) u M m B /\ N subgroup_of M /\
        x IN group_carrier M /\ y IN group_carrier M /\
        (!f. f IN B /\
             (!z n. z IN group_carrier M /\ n IN N
                    ==> f(group_mul M z n) = f z)
             ==> f x = f y)
        ==> ?n. n IN N /\ y = group_mul M x n`,
  let is_indep tm =
    try let c,body = dest_forall tm in
        let i,b2 = dest_forall(rand body) in
        let eq = rand b2 in
        is_eq eq && fst(strip_comb(lhs eq)) = c
    with Failure _ -> false in
  let HIDE_INDEP_TAC =
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o EQT_INTRO o check (is_indep o concl))) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `N SUBSET group_carrier(M:V group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(N:V->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`; `N:V->bool`]
    HOPF_ORDER_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`g:W->W`; `z:V`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
          (concl th) &&
      can (find_term ((=) `N:V->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`;
                 `subgroup_generated (M:V group) N`;
                 `m:(W->W)->V->V`; `IMAGE (RESTRICTION N) (B:(V->W)->bool)`]
    HOPF_ORDER_INTEGRAL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "tr"))))) THEN
  SUBGOAL_THEN
   `!g. g IN B
        ==> ?d. d IN ring_carrier r /\
                ring_sum w N (g:V->W) = (u:A->W)(ring_mul r t d)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC `RESTRICTION N (g:V->W)`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `(a:W) = b ==> a = c ==> b = c`) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((u:A->W) t = ring_0 w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_FREE_BASIS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->V->W` STRIP_ASSUME_TAC) THEN
  HIDE_INDEP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k z. k < CARD(group_carrier(M:V group)) /\ z IN group_carrier M
          ==> (e:num->V->W) k z IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `B:(V->W)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `\z:V. if ?n. n IN N /\ z = group_mul M x n then ring_1 w
                else ring_0 (w:W ring)` o
    check (fun th -> is_forall(concl th) &&
           let c = snd(dest_forall(concl th)) in
           is_imp c && is_forall(lhand c))) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    DISCH_THEN(X_CHOOSE_THEN `a:num->W` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "F")))] THEN
  SUBGOAL_THEN
   `!k. k < CARD(group_carrier(M:V group))
        ==> ?c. c IN B /\
                (!z n. z IN group_carrier M /\ n IN N
                       ==> c(group_mul M z n) = c z) /\
                (!z. z IN group_carrier M
                     ==> ring_sum w N (\n. (e:num->V->W) k (group_mul M z n)) =
                         ring_mul w ((u:A->W) t) (c z))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_AVERAGE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `m:(W->W)->V->V`] THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->V->W` (LABEL_TAC "c") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `(u:A->W) t IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k z. k < CARD(group_carrier(M:V group)) /\ z IN group_carrier M
          ==> (c:num->V->W) k z IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
                          `B:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "c" (MP_TAC o SPEC `k:num`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier M
        ==> ring_sum w N
              (\n. if ?n'. n' IN N /\ group_mul M z n = group_mul M x n'
                   then ring_1 w else ring_0 w) =
            ring_mul w ((u:A->W) t)
              (ring_sum w {k | k < CARD(group_carrier(M:V group))}
                 (\k. ring_mul w ((a:num->W) k) ((c:num->V->W) k z)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w N
        (\n. ring_sum w {k | k < CARD(group_carrier(M:V group))}
               (\k. ring_mul w ((a:num->W) k)
                      ((e:num->V->W) k (group_mul M z n))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `group_mul M z n IN group_carrier(M:V group)` ASSUME_TAC
      THENL [ASM_SMT_TAC[SUBSET; GROUP_MUL]; ALL_TAC] THEN
      USE_THEN "F" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `group_mul M z (n:V) IN group_carrier M`)]);
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET; GROUP_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `n:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET; GROUP_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "c" (fun th -> SUBST1_TAC(MATCH_MP (last(CONJUNCTS(MATCH_MP th
      (ASSUME `k < CARD(group_carrier(M:V group))`))))
      (ASSUME `(z:V) IN group_carrier M`))) THEN
    MATCH_MP_TAC(GEN_ALL(RING_RULE
     `ring_mul (w:W ring) a (ring_mul w t c) =
      ring_mul w t (ring_mul w a c)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < CARD(group_carrier(M:V group))
        ==> (c:num->V->W) k x = c k y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_eq(rand c) &&
       rand(lhs(rand c)) = `x:V` && rand(rhs(rand c)) = `y:V`))) THEN
    USE_THEN "c" (MP_TAC o SPEC `k:num`) THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w N
      (\n:V. if ?n'. n' IN N /\ group_mul (M:V group) x n = group_mul M x n'
           then ring_1 w else ring_0 w) =
    ring_sum w N
      (\n:V. if ?n'. n' IN N /\ group_mul (M:V group) y n = group_mul M x n'
           then ring_1 w else ring_0 (w:W ring))`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `a:num->W`)) (concl th) &&
         can (find_term ((=) `c:num->V->W`)) (concl th)
      then REWRITE_TAC[MATCH_MP th (ASSUME `(x:V) IN group_carrier M`);
                       MATCH_MP th (ASSUME `(y:V) IN group_carrier M`)]
      else NO_TAC) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w N
      (\n:V. if ?n'. n' IN N /\ group_mul (M:V group) x n = group_mul M x n'
           then ring_1 w else ring_0 w) =
    ring_sum w N (\n:V. ring_1 (w:W ring))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w N
      (\n:V. if ?n'. n' IN N /\ group_mul (M:V group) y n = group_mul M x n'
           then ring_1 w else ring_0 w) =
    ring_sum w N (\n:V. ring_0 (w:W ring))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n':V` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_exists(rand(concl th)))) THEN
    MATCH_MP_TAC(TAUT `q ==> ~q ==> p`) THEN
    EXISTS_TAC `group_mul M (n':V) (group_inv M n)` THEN
    SUBGOAL_THEN `(n:V) IN group_carrier M /\ (n':V) IN group_carrier M`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of];
      TRANS_TAC EQ_TRANS
        `group_mul M (group_mul M y n) (group_inv M (n:V))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM;
               RING_SUM_0] THEN
  MP_TAC(ISPEC `w:W ring` RING_CHAR_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CARD_EQ_0] THEN
  ASM_SMT_TAC[subgroup_of; NOT_IN_EMPTY]);;

let HOPF_ORDER_INVARIANTS = prove
 (`!r w (u:A->W) (M:V group) m B N.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M /\
                 IMAGE (m g) N = N) /\
        hopf_order (r,w) u M m B /\ N subgroup_of M
        ==> hopf_order (r,w) u (quotient_group M N) (\g C. IMAGE (m g) C)
              (IMAGE (\f. RESTRICTION (group_carrier(quotient_group M N))
                                      (\C. f(@x. x IN C)))
                     {f | f IN B /\
                          !x y. x IN group_carrier M /\ y IN N
                                ==> f(group_mul M x y) = f x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `N SUBSET group_carrier(M:V group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `N normal_subgroup_of (M:V group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
        ==> (m:(W->W)->V->V) g (group_id M) = group_id M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`; `N:V->bool`]
    HOPF_ORDER_INVARIANTS_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `IV = {f | f IN B /\
              !x y. x IN group_carrier M /\ y IN N
                    ==> (f:V->W)(group_mul M x y) = f x}` THEN
  FIRST_ASSUM(LABEL_TAC "IVdef" o check (fun th ->
    is_eq(concl th) && rand(concl th) = `IV:(V->W)->bool`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cst") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f. f IN IV <=>
        f IN B /\
        !x y. x IN group_carrier M /\ y IN N
              ==> (f:V->W)(group_mul M x y) = f x`
  (LABEL_TAC "IV") THENL
   [EXPAND_TAC "IV" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!C. C IN group_carrier(quotient_group M N) <=>
        ?x:V. x IN group_carrier M /\ C = right_coset M N x`
  (LABEL_TAC "Q") THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; IN_GROUP_COSETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier M /\ z IN right_coset M N x
          ==> ?n. n IN N /\ z = group_mul M x (n:V)`
  (LABEL_TAC "inC") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n:V` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `n:V` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[abelian_group; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN group_carrier M /\ n IN N
          ==> group_mul M x (n:V) IN right_coset M N x`
  (LABEL_TAC "Cin") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `n:V` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[abelian_group; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN IV /\ x IN group_carrier M
          ==> (f:V->W)(@z. z IN right_coset M N x) = f x`
  (LABEL_TAC "sel") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(@z. z IN right_coset M N x) IN right_coset M N (x:V)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:V` THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "inC" (MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(x:V) IN group_carrier M`) th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:V` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "IV" (fun th -> FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [th] o
      check (fun th -> concl th = `(f:V->W) IN IV`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          x IN group_carrier M
          ==> IMAGE ((m:(W->W)->V->V) g) (right_coset M N x) =
              right_coset M N (m g x)`
  (LABEL_TAC "img") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RIGHT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `IMAGE ((m:(W->W)->V->V) g) (IMAGE (\y. group_mul M y x) N) =
      IMAGE (\y. group_mul M y (m g x)) (IMAGE (m g) N)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC IMAGE_EQ THEN
      X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o CONJUNCT1) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN group_carrier M /\ n IN N
          ==> right_coset M N (group_mul M x n) = right_coset M N (x:V)`
  (LABEL_TAC "rc") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(n:V) IN group_carrier M` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `group_mul M x n = group_mul M n (x:V)` SUBST1_TAC THENL
     [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:V group`; `n:V`; `x:V`] (GROUP_RULE
     `!G n x:V. n IN group_carrier G /\ x IN group_carrier G
                ==> group_div G (group_mul G n x) x = n`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!C. C IN group_carrier(quotient_group M N)
        ==> (@x:V. x IN C) IN group_carrier M /\
            C = right_coset M N (@x:V. x IN C)`
  (LABEL_TAC "pt") THENL
   [GEN_TAC THEN USE_THEN "Q" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:V`
               (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(@x:V. x IN right_coset M N x0) IN right_coset M N x0`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x0:V` THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    USE_THEN "inC" (fun th -> MP_TAC(MATCH_MP th (CONJ
      (ASSUME `(x0:V) IN group_carrier M`)
      (ASSUME `(@x:V. x IN right_coset M N x0) IN right_coset M N x0`)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:V` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "rc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "Q" (LABEL_TAC "Qd" o GEN_ALL o fst o EQ_IMP_RULE o SPEC_ALL) THEN
  SUBGOAL_THEN
   `!x:V. x IN group_carrier M
          ==> right_coset M N x IN group_carrier(quotient_group M N)`
  (LABEL_TAC "rcQ") THENL
   [USE_THEN "Q" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "Q" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!f. f IN IV ==> (f:V->W) IN B) /\
    (!f x y. f IN IV /\ x IN group_carrier M /\ y IN N
             ==> (f:V->W)(group_mul M x y) = f x) /\
    (!f. f IN B /\
         (!x y. x IN group_carrier M /\ y IN N
                ==> (f:V->W)(group_mul M x y) = f x)
         ==> f IN IV)`
  (CONJUNCTS_THEN2 (LABEL_TAC "IVB")
    (CONJUNCTS_THEN2 (LABEL_TAC "IVinv") (LABEL_TAC "IVin"))) THENL
   [USE_THEN "IV" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "IV" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!y:V. y IN N ==> y IN group_carrier M) /\
    (!y:V. y IN N ==> group_inv M y IN N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "NM") (LABEL_TAC "Ninv")) THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M`
  (LABEL_TAC "Mg") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN IV /\ x IN group_carrier M
          ==> RESTRICTION (group_carrier(quotient_group M N))
                (\C. (f:V->W)(@x. x IN C)) (right_coset M N x) = f x`
  (LABEL_TAC "rho") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. RESTRICTION (group_carrier(quotient_group M N))
          (\C. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) (@x. x IN C)) =
        RESTRICTION (group_carrier(quotient_group M N)) (\C. u a)`
  (LABEL_TAC "rcst") THENL
   [GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `C:V->bool` THEN DISCH_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `C:V->bool`) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (product_ring (group_carrier M) (\x:V. (w:W ring)),
       product_ring (group_carrier(quotient_group M N)) (\C:V->bool. w))
      (\f:V->W. RESTRICTION (group_carrier(quotient_group M N))
                            (\C. f(@x. x IN C)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `C:V->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `\f:V->W. f(@x:V. x IN C)` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`\x:V. (w:W ring)`; `group_carrier M:V->bool`;
                   `@x:V. x IN C`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ANTS_TAC THENL
     [USE_THEN "pt" (MP_TAC o SPEC `C:V->bool`) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f:V->W. RESTRICTION (group_carrier(quotient_group M N))
                                (\C. f(@x. x IN C))) IV
    subring_of product_ring (group_carrier(quotient_group M N)) (\C. w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `product_ring (group_carrier M) (\x:V. (w:W ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hopf_order] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:V->W`,`:B`] FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated (product_ring (group_carrier M) (\x:V. (w:W ring)))
                         IV`;
      `\a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)`;
      `\f:V->W. RESTRICTION (group_carrier(quotient_group M N))
                            (\C. f(@x:V. x IN C))`] THEN
    ASM_SIMP_TAC[algebra_homomorphism; ring_epimorphism;
                 RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    X_GEN_TAC `C:V->bool` THEN
    DISCH_THEN(fun th -> USE_THEN "Qd" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:V` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(m:(W->W)->V->V) g x IN group_carrier M` ASSUME_TAC THENL
     [USE_THEN "Mg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`; `f:V->W`; `g:W->W`;
                   `x:V`] HOPF_ORDER_EQUIVARIANT) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`; `N:V->bool`; `f:V->W`]
      HOPF_ORDER_INVARIANTS_COMULTIPLICATION) THEN
    USE_THEN "IVdef" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f1:num->V->W`
      (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\i. RESTRICTION (group_carrier(quotient_group M N))
             (\C. (f1:num->V->W) i (@x:V. x IN C))`;
      `\i. RESTRICTION (group_carrier(quotient_group M N))
             (\C. (f2:num->V->W) i (@x:V. x IN C))`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `(f1:num->V->W) i`; EXISTS_TAC `(f2:num->V->W) i`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`C:V->bool`; `D:V->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN
               (fun th -> USE_THEN "Qd" (MP_TAC o C MATCH_MP th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:V` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:V` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; GROUP_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier M) (\x:V. (f:V->W)(group_inv M x)) IN IV`
    ASSUME_TAC THENL
     [USE_THEN "IVin" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hopf_order] o
          check (fun th -> concl th =
            `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`)) THEN
        DISCH_THEN(fun th -> MATCH_MP_TAC(el 5 (CONJUNCTS th))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      SUBGOAL_THEN
       `group_inv M (group_mul M x y) =
        group_mul M (group_inv M x) (group_inv M (y:V))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_MUL] THEN
        FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group] o
          check (fun th -> concl th = `abelian_group(M:V group)`)) THEN
        ASM_SIMP_TAC[GROUP_INV];
        ALL_TAC] THEN
      USE_THEN "IVinv" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier M)
                (\x:V. (f:V->W)(group_inv M x))` THEN
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `C:V->bool` THEN
    ASM_CASES_TAC `(C:V->bool) IN group_carrier(quotient_group M N)` THENL
     [ALL_TAC; ASM_REWRITE_TAC[RESTRICTION]] THEN
    FIRST_ASSUM(fun th -> USE_THEN "Qd" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:V`
               (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[RESTRICTION; QUOTIENT_GROUP_INV; GROUP_INV];
    MAP_EVERY X_GEN_TAC [`C:V->bool`; `D:V->bool`] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (fun th -> USE_THEN "Qd" (MP_TAC o C MATCH_MP th))
      (CONJUNCTS_THEN2 (fun th -> USE_THEN "Qd" (MP_TAC o C MATCH_MP th))
                       (LABEL_TAC "sepQ"))) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:V`
               (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:V`
               (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`; `N:V->bool`;
                   `x:V`; `y:V`] HOPF_ORDER_INVARIANTS_SEPARATING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `f:V->W` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(f:V->W) IN IV` ASSUME_TAC THENL
       [USE_THEN "IVin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "sepQ" (MP_TAC o SPEC `f:V->W`) THEN ASM_SIMP_TAC[ETA_AX];
      DISCH_THEN(X_CHOOSE_THEN `n:V` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Greatest Hopf orders, and equivariant automorphisms.                      *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_BOUND = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B
        ==> ?t. t IN ring_carrier r /\ ~(t = ring_0 r) /\
                !B' f. hopf_order (r,w) u M m B' /\ f IN B'
                       ==> RESTRICTION (group_carrier M)
                             (\x. ring_mul w (u t) (f x)) IN B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `B subring_of product_ring (group_carrier M) (\x:V. (w:W ring)) /\
    (!a. a IN ring_carrier r
         ==> RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) IN B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)` THEN
    SIMP_TAC[hopf_order];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`]
                   HOPF_ORDER_TRACE_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f0:V->W` STRIP_ASSUME_TAC)
                       (K ALL_TAC))))) THEN
  EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A->W) t IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->V->W`
    (X_CHOOSE_THEN `C:V->num->W` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> RESTRICTION (group_carrier M)
              (\x. ring_mul w ((u:A->W) t) ((C:V->num->W) x i)) IN B`
  (LABEL_TAC "tC") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`;
                   `\x:V. (C:V->num->W) x i`; `f0:V->W`]
      HOPF_ORDER_FROBENIUS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`B':(V->W)->bool`; `f:V->W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?c. c IN ring_carrier r /\
                (u:A->W) c =
                ring_sum w (group_carrier M)
                  (\x. ring_mul w (ring_mul w (u t) ((C:V->num->W) x i))
                                  ((f:V->W) x))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SMT[IN_IMAGE]
     `(y:W) IN IMAGE (u:A->W) s ==> ?c. c IN s /\ u c = y`) THEN
    MATCH_MP_TAC RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE THEN
    EXISTS_TAC `m:(W->W)->V->V` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                       `m:(W->W)->V->V`; `B:(V->W)->bool`;
                       `RESTRICTION (group_carrier M)
                          (\x:V. ring_mul w ((u:A->W) t) ((C:V->num->W) x i))`;
                       `x:V`] HOPF_ORDER_VALUES_INTEGRAL) THEN
        ASM_SIMP_TAC[RESTRICTION];
        MATCH_MP_TAC HOPF_ORDER_VALUES_INTEGRAL THEN
        MAP_EVERY EXISTS_TAC
         [`M:V group`; `m:(W->W)->V->V`; `B':(V->W)->bool`] THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`g:W->W`; `x:V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(m:(W->W)->V->V) g x IN group_carrier M` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
        MP_TAC THENL
         [ASM_SIMP_TAC[];
          UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                     `m:(W->W)->V->V`; `B:(V->W)->bool`;
                     `RESTRICTION (group_carrier M)
                        (\x:V. ring_mul w ((u:A->W) t) ((C:V->num->W) x i))`;
                     `g:W->W`; `x:V`] HOPF_ORDER_EQUIVARIANT) THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                     `m:(W->W)->V->V`; `B':(V->W)->bool`; `f:V->W`;
                     `g:W->W`; `x:V`] HOPF_ORDER_EQUIVARIANT) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
        check (fun th -> concl th =
          `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`)) THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL;
                   MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(w:W ring,w) g`)]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c")) THEN
  SUBGOAL_THEN `!i. i < n ==> (c:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [USE_THEN "c" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i. x IN group_carrier M /\ i < n
          ==> (b:num->V->W) i x IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`; `n:num`;
    `b:num->V->W`; `c:num->A`] THEN
  ASM_SIMP_TAC[RESTRICTION; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {i | i < n}
      (\i. ring_mul w
             (ring_sum w (group_carrier M)
               (\x. ring_mul w (ring_mul w ((u:A->W) t) ((C:V->num->W) x i))
                               ((f:V->W) x)))
             ((b:num->V->W) i y))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "c" (fun th -> ASM_SIMP_TAC[th])] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (group_carrier M)
      (\x. ring_mul w (ring_mul w ((u:A->W) t) ((f:V->W) x))
             (ring_sum w {i | i < n}
                (\i. ring_mul w ((C:V->num->W) x i) ((b:num->V->W) i y))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier M)
        (\x:V. if x = y then ring_mul w ((u:A->W) t) ((f:V->W) y)
               else ring_0 w)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_MUL]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (group_carrier M)
      (\x. ring_sum w {i | i < n}
             (\i. ring_mul w
                    (ring_mul w (ring_mul w ((u:A->W) t) ((C:V->num->W) x i))
                                ((f:V->W) x))
                    ((b:num->V->W) i y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    BETA_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC(GEN_ALL(RING_RULE
     `ring_mul (w:W ring) (ring_mul w a f) (ring_mul w c b) =
      ring_mul w (ring_mul w (ring_mul w a c) f) b`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]]);;

let HOPF_ORDER_GREATEST = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B
        ==> ?D. hopf_order (r,w) u M m D /\
                !B'. hopf_order (r,w) u M m B' ==> B' SUBSET D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_BOUND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))) THEN
  SUBGOAL_THEN `(u:A->W) t IN ring_carrier w /\ ~(u t = ring_0 w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `ring_monomorphism(r:A ring,w:W ring) u` THEN
    REWRITE_TAC[RING_MONOMORPHISM; ring_kernel; EXTENSION; IN_ELIM_THM;
                IN_SING] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!B'. hopf_order (r,w) (u:A->W) M m B'
         ==> submodule r
               (algebra_module
                 (r,subring_generated (product_ring (group_carrier M)
                                        (\x:V. w)) B)
                 (\a. RESTRICTION (group_carrier M) (\x. u a)))
               (IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                                  (\x. ring_mul w (u t) (f x))) B')`
  (LABEL_TAC "sub") THENL
   [X_GEN_TAC `B':(V->W)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `B subring_of product_ring (group_carrier M) (\x:V. (w:W ring)) /\
      (!a. a IN ring_carrier r
           ==> RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) IN B') /\
      ring_0 (product_ring (group_carrier M) (\x:V. w)) IN B' /\
      (!f. f IN B'
           ==> ring_neg (product_ring (group_carrier M) (\x:V. w)) f IN B') /\
      (!f g. f IN B' /\ g IN B'
             ==> ring_add (product_ring (group_carrier M) (\x:V. w)) f g
                 IN B') /\
      (!f g. f IN B' /\ g IN B'
             ==> ring_mul (product_ring (group_carrier M) (\x:V. w)) f g
                 IN B')`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`;
        `hopf_order (r,w) (u:A->W) (M:V group) m (B':(V->W)->bool)`] THEN
      SIMP_TAC[hopf_order; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f x. f IN B' /\ x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
        `B':(V->W)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[submodule; algebra_module; subgroup_of; RING_ADDITIVE_GROUP;
                CONJUNCT2 SUBRING_GENERATED] THEN
    FIRST_ASSUM((fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) o
      check (fun th -> concl th =
        `B subring_of product_ring (group_carrier M) (\x:V. (w:W ring))`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "bd" MATCH_MP_TAC THEN
      EXISTS_TAC `B':(V->W)->bool` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_0(product_ring (group_carrier M)
                         (\x:V. (w:W ring)))` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; RING_MUL_RZERO;
               ASSUME `(u:A->W) t IN ring_carrier w`];
      X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_neg(product_ring (group_carrier M) (\x:V. (w:W ring))) f` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL_RNEG];
      X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_add(product_ring (group_carrier M) (\x:V. (w:W ring))) f g` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION; RING_ADD_LDISTRIB];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_mul(product_ring (group_carrier M) (\x:V. (w:W ring)))
          (RESTRICTION (group_carrier M) (\x. (u:A->W) a)) f` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      SUBGOAL_THEN `(u:A->W) a IN ring_carrier w` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (w:W ring) a (ring_mul w t f) =
        ring_mul w t (ring_mul w a f)`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_algebra
      (r,subring_generated (product_ring (group_carrier M) (\x:V. w)) B)
      (\a. RESTRICTION (group_carrier M) (\x. (u:A->W) a))`
  MP_TAC THENL
   [UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)` THEN
    SIMP_TAC[hopf_order];
    REWRITE_TAC[finite_algebra] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module
      (r,subring_generated (product_ring (group_carrier M) (\x:V. w)) B)
      (\a. RESTRICTION (group_carrier M) (\x. (u:A->W) a))`]
   NOETHERIAN_MODULE_EQ_MAXIMAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module
      (r,subring_generated (product_ring (group_carrier M) (\x:V. w)) B)
      (\a. RESTRICTION (group_carrier M) (\x. (u:A->W) a))`]
   NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                       (\x. ring_mul w ((u:A->W) t) (f x))) B' |
     B' | hopf_order (r,w) u M m B'}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC
       `IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                          (\x. ring_mul w ((u:A->W) t) (f x))) B` THEN
      EXISTS_TAC `B:(V->W)->bool` THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `B':(V->W)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(V->W)->bool` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `B0:(V->W)->bool` STRIP_ASSUME_TAC)
    (LABEL_TAC "max"))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `k:(V->W)->bool`)) THEN
  EXISTS_TAC `B0:(V->W)->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `B':(V->W)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B0:(V->W)->bool`; `B':(V->W)->bool`]
    HOPF_ORDER_SUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "max" (MP_TAC o SPEC
   `IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                      (\x. ring_mul w ((u:A->W) t) (f x))) D`) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `D:(V->W)->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PSUBSET; IMAGE_SUBSET] THEN
  DISCH_TAC THEN
  TRANS_TAC SUBSET_TRANS `D:(V->W)->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier M) (\x. ring_mul w ((u:A->W) t) ((f:V->W) x))
    IN IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                         (\x. ring_mul w (u t) (f x))) B0`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `f:V->W` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':V->W` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(f':V->W) IN D` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
  SUBGOAL_THEN `f:V->W = f'` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:V` THEN
  ASM_CASES_TAC `(x:V) IN group_carrier M` THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`w:W ring`; `(u:A->W) t`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONJ_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `u:A->W`; `M:V group`; `m:(W->W)->V->V`;
      `D:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `D:(V->W)->bool`]
      HOPF_ORDER_EXTENSIONAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      MP_TAC(SPEC `f:V->W` th) THEN MP_TAC(SPEC `f':V->W` th)) THEN
    ASM_REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let HOPF_ORDER_AUTOMORPHISM = prove
 (`!r w (u:A->W) (M:V group) m B s.
        hopf_order (r,w) u M m B /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        group_automorphism M s /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> s(m g x) = m g (s x))
        ==> hopf_order (r,w) u M m
              (IMAGE (\f. RESTRICTION (group_carrier M) (f o s)) B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
    check (fun th -> concl th =
      `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s':V->V` MP_TAC o
    REWRITE_RULE[group_automorphism; group_isomorphism] o
    check (fun th -> concl th = `group_automorphism (M:V group) s`)) THEN
  REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier M ==> (s:V->V) x IN group_carrier M) /\
    (!x y. x IN group_carrier M /\ y IN group_carrier M
           ==> s(group_mul M x y) = group_mul M (s x) (s y)) /\
    (!x. x IN group_carrier M ==> s(group_inv M x) = group_inv M (s x)) /\
    (!x y. x IN group_carrier M /\ y IN group_carrier M /\ s x = s y
           ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_IMAGE];
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL];
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_INV];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (product_ring (group_carrier M) (\x:V. (w:W ring)),
       product_ring (group_carrier M) (\x:V. w))
      (\f:V->W. RESTRICTION (group_carrier M) (f o (s:V->V)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `\f:V->W. f((s:V->V) x)` THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    MP_TAC(ISPECL [`\x:V. (w:W ring)`; `group_carrier M:V->bool`;
                   `(s:V->V) x`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f:V->W. RESTRICTION (group_carrier M) (f o (s:V->V))) B
    subring_of product_ring (group_carrier M) (\x:V. w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `product_ring (group_carrier M) (\x:V. (w:W ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. RESTRICTION (group_carrier M)
          (RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) o (s:V->V)) =
        RESTRICTION (group_carrier M) (\x. u a)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[o_THM; RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[hopf_order] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:V->W`,`:B`] FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated (product_ring (group_carrier M) (\x:V. (w:W ring)))
                         (B:(V->W)->bool)`;
      `\a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)`;
      `\f:V->W. RESTRICTION (group_carrier M) (f o (s:V->V))`] THEN
    ASM_SIMP_TAC[algebra_homomorphism; ring_epimorphism;
                 RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_mul (M:V group)`)) (concl th) &&
        (let c = snd(strip_forall(concl th)) in
         is_imp c && is_exists(rand c)))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f1:num->V->W`
      (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\i. RESTRICTION (group_carrier M) ((f1:num->V->W) i o (s:V->V))`;
      `\i. RESTRICTION (group_carrier M) ((f2:num->V->W) i o (s:V->V))`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `(f1:num->V->W) i`; EXISTS_TAC `(f2:num->V->W) i`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; GROUP_MUL];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier M)
                (\x:V. (f:V->W)(group_inv M x))` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; GROUP_INV];
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:V->V) x = s y` MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        let c = snd(strip_forall(concl th)) in
        is_imp c && is_eq(rand c) && is_var(lhs(rand c)) &&
        can (find_term ((=) `B:(V->W)->bool`)) c)) THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `h:V->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `(o):(V->W)->(V->V)->V->W`)) (concl th))) THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM];
      ASM_SMT_TAC[]]]);;

let HOPF_ORDER_GREATEST_AUTOMORPHISM = prove
 (`!r w (u:A->W) (M:V group) m D s.
        hopf_order (r,w) u M m D /\
        (!B. hopf_order (r,w) u M m B ==> B SUBSET D) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        group_automorphism M s /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> s(m g x) = m g (s x))
        ==> IMAGE (\f. RESTRICTION (group_carrier M) (f o s)) D = D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HOPF_ORDER_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s':V->V` MP_TAC o
    REWRITE_RULE[group_automorphism; group_isomorphism] o
    check (fun th -> concl th = `group_automorphism (M:V group) s`)) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier M ==> (s:V->V) x IN group_carrier M) /\
    (!x. x IN group_carrier M ==> (s':V->V) x IN group_carrier M)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`group_homomorphism (M,M) (s:V->V)`;
      `group_homomorphism (M,M) (s':V->V)`] THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f. RESTRICTION (group_carrier M) (f o (s':V->V))) D SUBSET
    (D:(V->W)->bool)`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HOPF_ORDER_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[group_automorphism; group_isomorphism] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `s:V->V` THEN ASM_REWRITE_TAC[group_isomorphisms];
      MAP_EVERY X_GEN_TAC [`g:W->W`; `x:V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(m:(W->W)->V->V) g x = (s:V->V)(m g ((s':V->V) x))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th =
        `!x. x IN group_carrier M ==> (s':V->V)((s:V->V) x) = x`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `RESTRICTION (group_carrier M) ((f:V->W) o (s':V->V))` THEN
  CONJ_TAC THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `D:(V->W)->bool`; `f:V->W`]
    HOPF_ORDER_EXTENSIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; EXTENSIONAL; IN_ELIM_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `x:V` THEN
  ASM_CASES_TAC `(x:V) IN group_carrier M` THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Duality of Hopf orders, and the least one.                                *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_DUAL_BASIS_EQUIVARIANT = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        hopf_order (r,w) u M m B
        ==> ?b (C:V->num->W).
              (!i. i < CARD(group_carrier M) ==> b i IN B) /\
              (!x i. x IN group_carrier M /\ i < CARD(group_carrier M)
                     ==> C x i IN ring_carrier w) /\
              (!x y. x IN group_carrier M /\ y IN group_carrier M
                     ==> ring_sum w {i | i < CARD(group_carrier M)}
                           (\i. ring_mul w (C x i) (b i y)) =
                         if x = y then ring_1 w else ring_0 w) /\
              (!i j. i < CARD(group_carrier M) /\ j < CARD(group_carrier M)
                     ==> ring_sum w (group_carrier M)
                           (\x. ring_mul w (C x i) (b j x)) =
                         if i = j then ring_1 w else ring_0 w) /\
              (!g x i. g IN group_carrier(galois_group(r,w) u) /\
                       x IN group_carrier M /\ i < CARD(group_carrier M)
                       ==> C (m g x) i = g(C x i)) /\
              (!i f. i < CARD(group_carrier M) /\ f IN B
                     ==> ring_sum w (group_carrier M)
                           (\x. ring_mul w (C x i) (f x)) IN
                         IMAGE u (ring_carrier r)) /\
              (!f y. (!x. x IN group_carrier M ==> f x IN ring_carrier w) /\
                     y IN group_carrier M
                     ==> ring_sum w {k | k < CARD(group_carrier M)}
                           (\k. ring_mul w
                                  (ring_sum w (group_carrier M)
                                     (\x. ring_mul w (C x k) (f x)))
                                  (b k y)) = f y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`] HOPF_ORDER_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->V->W` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k y. k < CARD(group_carrier M) /\ y IN group_carrier M
          ==> (b:num->V->W) k y IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?C:V->num->W.
      !x. (!i. i < CARD(group_carrier M) ==> C x i IN ring_carrier w) /\
          !y. y IN group_carrier M
              ==> ring_sum w {i | i < CARD(group_carrier M)}
                    (\i. ring_mul w (C x i) ((b:num->V->W) i y)) =
                  if x = y then ring_1 w else ring_0 w`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:V` THEN
    FIRST_ASSUM(MP_TAC o
      SPEC `\y:V. if x = y then ring_1 w else ring_0 (w:W ring)` o
      check (fun th -> is_forall(concl th) &&
             let c = snd(dest_forall(concl th)) in
             is_imp c && is_forall(lhand c))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      DISCH_THEN(X_CHOOSE_THEN `c:num->W` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `c:num->W` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f y. (!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w) /\
          y IN group_carrier M
          ==> ring_sum w {k | k < CARD(group_carrier M)}
                (\k. ring_mul w (ring_sum w (group_carrier M)
                                   (\x. ring_mul w ((C:V->num->W) x k) (f x)))
                                ((b:num->V->W) k y)) = f y`
  (LABEL_TAC "E") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {k | k < CARD(group_carrier M)}
        (\k. ring_sum w (group_carrier M)
               (\x. ring_mul w (ring_mul w ((C:V->num->W) x k) ((f:V->W) x))
                               ((b:num->V->W) k y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier M)
        (\x. ring_mul w ((f:V->W) x)
               (ring_sum w {k | k < CARD(group_carrier M)}
                  (\k. ring_mul w ((C:V->num->W) x k)
                   ((b:num->V->W) k y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      BETA_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (w:W ring) (ring_mul w a b) c =
        ring_mul w b (ring_mul w a c)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier M)
        (\x. if x = y then (f:V->W) y else ring_0 w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k j. k < CARD(group_carrier M) /\ j < CARD(group_carrier M)
          ==> ring_sum w (group_carrier M)
                (\x. ring_mul w ((C:V->num->W) x k) ((b:num->V->W) j x)) =
              if k = j then ring_1 w else ring_0 w`
  (LABEL_TAC "bi") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`w:W ring`; `b:num->V->W`; `CARD(group_carrier M:V->bool)`;
      `group_carrier M:V->bool`;
      `\k. ring_sum w (group_carrier M)
             (\x. ring_mul w ((C:V->num->W) x k) ((b:num->V->W) j x))`;
      `\k:num. if k = j then ring_1 w else ring_0 (w:W ring)`]
      FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[RING_SUM] THEN COND_CASES_TAC THEN
        REWRITE_TAC[RING_0; RING_1];
        X_GEN_TAC `y:V` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS `(b:num->V->W) j y` THEN CONJ_TAC THENL
         [USE_THEN "E" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          TRANS_TAC EQ_TRANS
           `ring_sum w {i | i < CARD(group_carrier(M:V group))}
              (\i. if i = j then (b:num->V->W) j y else ring_0 w)` THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM];
            MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
            COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO]]]];
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x k. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
            x IN group_carrier M /\ k < CARD(group_carrier M)
            ==> (C:V->num->W) ((m:(W->W)->V->V) g x) k = g(C x k)`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
      check (fun th -> concl th =
        `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`)) THEN
    SUBGOAL_THEN
     `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y. y IN group_carrier M
           ==> (m:(W->W)->V->V) g y IN group_carrier M) /\
      (!z. z IN group_carrier M
           ==> ?y. y IN group_carrier M /\ (m:(W->W)->V->V) g y = z) /\
      (!y y'. y IN group_carrier M /\ y' IN group_carrier M /\
              (m:(W->W)->V->V) g y = m g y' ==> y = y')`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`group_carrier M:V->bool`; `(m:(W->W)->V->V) g`]
        SURJECTIVE_IFF_INJECTIVE) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      UNDISCH_TAC
       `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`w:W ring`; `b:num->V->W`; `CARD(group_carrier M:V->bool)`;
      `group_carrier M:V->bool`;
      `\k. (C:V->num->W) ((m:(W->W)->V->V) g x) k`;
      `\k. (g:W->W)((C:V->num->W) x k)`]
      FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `w:W ring` THEN ASM_SIMP_TAC[]];
        X_GEN_TAC `z:V` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:V` o check (fun th ->
          is_forall(concl th) &&
          is_exists(rand(snd(dest_forall(concl th)))))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `y:V` (CONJUNCTS_THEN2 ASSUME_TAC
          (SUBST1_TAC o SYM))) THEN
        ASM_SIMP_TAC[] THEN
        TRANS_TAC EQ_TRANS
         `(g:W->W)(ring_sum w {i | i < CARD(group_carrier(M:V group))}
                     (\i. ring_mul w ((C:V->num->W) x i)
                                     ((b:num->V->W) i y)))` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[] THEN
          SUBGOAL_THEN `((m:(W->W)->V->V) g x = m g y) <=> (x:V) = y`
          SUBST1_TAC THENL
           [EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
            DISCH_TAC THEN
            FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
              is_forall(concl th) &&
              can (find_term ((=) `(m:(W->W)->V->V) g`)) (concl th) &&
              (let c = snd(strip_forall(concl th)) in
               is_imp c && is_eq(rand c)))) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          COND_CASES_TAC THEN
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
                        (ASSUME `ring_homomorphism(w:W ring,w) g`);
                      MATCH_MP RING_HOMOMORPHISM_1
                        (ASSUME `ring_homomorphism(w:W ring,w) g`)];
          ALL_TAC] THEN
        W(MP_TAC o PART_MATCH (lhand o rand)
           (MATCH_MP RING_HOMOMORPHISM_SUM
             (ASSUME `ring_homomorphism(w:W ring,w) g`)) o lhand o snd) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(w:W ring,w) g`)] THEN
        AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC HOPF_ORDER_EQUIVARIANT THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`; `B:(V->W)->bool`] THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:num->V->W`; `C:V->num->W`] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `f:V->W`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
    is_forall(concl th) &&
    let c = snd(dest_forall(concl th)) in
    is_imp c && is_exists(rand c) &&
    (try rand(lhand c) = `B:(V->W)->bool` with Failure _ -> false))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span"))) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(c:num->A) i` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`w:W ring`; `b:num->V->W`; `CARD(group_carrier M:V->bool)`;
    `group_carrier M:V->bool`;
    `\k. ring_sum w (group_carrier M)
           (\x. ring_mul w ((C:V->num->W) x k) ((f:V->W) x))`;
    `\k. (u:A->W)((c:num->A) k)`] FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[RING_SUM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(f:V->W) y` THEN CONJ_TAC THENL
       [USE_THEN "E" MATCH_MP_TAC THEN
        ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER];
        USE_THEN "span" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

let RING_SUM_CONVOLUTION_CHARACTER = prove
 (`!w (M:V group) (chi:V->W) (a:V->W) b.
        FINITE(group_carrier M) /\
        (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
        (!x. x IN group_carrier M ==> b x IN ring_carrier w) /\
        (!x. x IN group_carrier M ==> chi x IN ring_carrier w) /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M
               ==> chi(group_mul M x y) = ring_mul w (chi x) (chi y))
        ==> ring_sum w (group_carrier M)
              (\z. ring_mul w
                     (ring_sum w (group_carrier M)
                        (\x. ring_mul w (a x)
                               (b(group_mul M (group_inv M x) z))))
                     (chi z)) =
            ring_mul w (ring_sum w (group_carrier M)
                          (\x. ring_mul w (a x) (chi x)))
                       (ring_sum w (group_carrier M)
                          (\y. ring_mul w (b y) (chi y)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (w:W ring) (group_carrier(M:V group))
      (\z. ring_sum w (group_carrier M)
             (\x. ring_mul w (ring_mul w ((a:V->W) x)
                                         ((b:V->W)(group_mul M
                                                   (group_inv M x) z)))
                             ((chi:V->W) z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  BETA_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\z:V. group_mul M (group_inv M x) z` THEN
  EXISTS_TAC `\y:V. group_mul M x y` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
           GROUP_MUL_RINV; GROUP_MUL_LID;
           ASSUME `(x:V) IN group_carrier M`;
           ASSUME `(y:V) IN group_carrier M`] THEN
  SUBGOAL_THEN
   `(chi:V->W) y = ring_mul w (chi x) (chi(group_mul M (group_inv M x) y))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `y = group_mul M x (group_mul M (group_inv M x) (y:V))`
    (fun th -> GEN_REWRITE_TAC LAND_CONV [AP_TERM `chi:V->W` th]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC(GEN_ALL(RING_RULE
   `ring_mul (w:W ring) (ring_mul w a b) (ring_mul w c d) =
    ring_mul w (ring_mul w a c) (ring_mul w b d)`)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let RING_SUM_CONVOLUTION_REINDEX = prove
 (`!w (M:V group) (a:V->W) (b:V->W) f.
        FINITE(group_carrier M) /\
        (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
        (!x. x IN group_carrier M ==> b x IN ring_carrier w) /\
        (!x. x IN group_carrier M ==> f x IN ring_carrier w)
        ==> ring_sum w (group_carrier M)
              (\z. ring_mul w
                     (ring_sum w (group_carrier M)
                        (\x. ring_mul w (a x)
                               (b(group_mul M (group_inv M x) z))))
                     (f z)) =
            ring_sum w (group_carrier M)
              (\y. ring_mul w (b y)
                     (ring_sum w (group_carrier M)
                        (\x. ring_mul w (a x) (f(group_mul M x y)))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (w:W ring) (group_carrier(M:V group))
      (\z. ring_sum w (group_carrier M)
             (\x. ring_mul w (ring_mul w ((a:V->W) x)
                                (b(group_mul M (group_inv M x) z)))
                             ((f:V->W) z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (w:W ring) (group_carrier(M:V group))
      (\x. ring_sum w (group_carrier M)
             (\y. ring_mul w (ring_mul w ((a:V->W) x) ((b:V->W) y))
                             ((f:V->W)(group_mul M x y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\z:V. group_mul M (group_inv M x) z` THEN
    EXISTS_TAC `\y:V. group_mul M x y` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
    SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
             GROUP_MUL_RINV; GROUP_MUL_LID;
             ASSUME `(x:V) IN group_carrier M`;
             ASSUME `(y:V) IN group_carrier M`];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(GEN_ALL(RING_RULE
   `ring_mul (w:W ring) (ring_mul w a b) c =
    ring_mul w b (ring_mul w a c)`)) THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let HOPF_ORDER_DUAL_CONVOLUTION_CLOSED = prove
 (`!r w (u:A->W) (M:V group) m B (a:V->W) b f.
        field w /\ ring_homomorphism(r,w) u /\ FINITE(group_carrier M) /\
        hopf_order (r,w) u M m B /\
        (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
        (!g. g IN B
             ==> ring_sum w (group_carrier M) (\x. ring_mul w (a x) (g x)) IN
                 IMAGE u (ring_carrier r)) /\
        (!x. x IN group_carrier M ==> b x IN ring_carrier w) /\
        (!g. g IN B
             ==> ring_sum w (group_carrier M) (\x. ring_mul w (b x) (g x)) IN
                 IMAGE u (ring_carrier r)) /\
        f IN B
        ==> ring_sum w (group_carrier M)
              (\z. ring_mul w
                     (ring_sum w (group_carrier M)
                        (\x. ring_mul w (a x)
                               (b(group_mul M (group_inv M x) z))))
                     (f z)) IN
            IMAGE u (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CONVOLUTION_REINDEX] THEN
  ABBREV_TAC
   `G = RESTRICTION (group_carrier M)
          (\y. ring_sum w (group_carrier M)
                 (\z. ring_mul w ((a:V->W) z)
                        ((f:V->W)(group_mul M z (group_inv M y)))))` THEN
  SUBGOAL_THEN `(G:V->W) IN B` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC HOPF_ORDER_DUAL_CONVOLUTION THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `m:(W->W)->V->V`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier M) (\y. (G:V->W)(group_inv M y)) IN B`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)` THEN
    REWRITE_TAC[hopf_order] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (group_carrier M) (\y. (G:V->W)(group_inv M y))` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `b:V->W`)) (concl th) &&
      can (find_term ((=) `IMAGE (u:A->W) (ring_carrier r)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  EXPAND_TAC "G" THEN ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_INV_INV]);;

let HOPF_ORDER_DUAL = prove
 (`!r w (u:A->W) (M:V group) m B (N:X group) m' bp.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M /\
                 m g (group_id M) = group_id M) /\
        (!g n. g IN group_carrier(galois_group(r,w) u) /\
               n IN group_carrier N
               ==> m' g n IN group_carrier N) /\
        (!n x. n IN group_carrier N /\ x IN group_carrier M
               ==> bp n x IN ring_carrier w) /\
        (!n x y. n IN group_carrier N /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> bp n (group_mul M x y) = ring_mul w (bp n x) (bp n y)) /\
        (!n n' x. n IN group_carrier N /\ n' IN group_carrier N /\
                  x IN group_carrier M
                  ==> bp (group_mul N n n') x = ring_mul w (bp n x)
                    (bp n' x)) /\
        (!n. n IN group_carrier N ==> bp n (group_id M) = ring_1 w) /\
        (!x. x IN group_carrier M ==> bp (group_id N) x = ring_1 w) /\
        (!n n'. n IN group_carrier N /\ n' IN group_carrier N /\
                (!x. x IN group_carrier M ==> bp n x = bp n' x)
                ==> n = n') /\
        (!g n x. g IN group_carrier(galois_group(r,w) u) /\
                 n IN group_carrier N /\ x IN group_carrier M
                 ==> bp (m' g n) (m g x) = g(bp n x)) /\
        hopf_order (r,w) u M m B
        ==> hopf_order (r,w) u N m'
              (IMAGE (\a. RESTRICTION (group_carrier N)
                            (\n. ring_sum w (group_carrier M)
                                   (\x. ring_mul w (a x) (bp n x))))
                     {a | a IN EXTENSIONAL (group_carrier M) /\
                          (!x. x IN group_carrier M ==> a x IN
                           ring_carrier w) /\
                          !f. f IN B
                              ==> ring_sum w (group_carrier M)
                                    (\x. ring_mul w (a x) (f x)) IN
                                  IMAGE u (ring_carrier r)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `B subring_of product_ring (group_carrier M) (\x:V. (w:W ring)) /\
    (!a. a IN ring_carrier r
         ==> RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) IN B) /\
    (!f. f IN B
         ==> RESTRICTION (group_carrier M) (\x. (f:V->W)(group_inv M x)) IN
             B) /\
    (!f x. f IN B /\ x IN group_carrier M ==> (f:V->W) x IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALL_TAC; ALL_TAC; ALL_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ORDER_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                            `m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
      ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)` THEN
    SIMP_TAC[hopf_order];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`]
    HOPF_ORDER_DUAL_BASIS_EQUIVARIANT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->V->W` (X_CHOOSE_THEN `C:V->num->W`
    (CONJUNCTS_THEN2 (LABEL_TAC "bB") (CONJUNCTS_THEN2 (LABEL_TAC "Cw")
     (CONJUNCTS_THEN2 (LABEL_TAC "dual") (CONJUNCTS_THEN2 (LABEL_TAC "bi")
      (CONJUNCTS_THEN2 (LABEL_TAC "Ceq") (CONJUNCTS_THEN2 (LABEL_TAC "Cd")
        (LABEL_TAC "E"))))))))) THEN
  ABBREV_TAC
   `Bd = {a | a IN EXTENSIONAL (group_carrier M) /\
              (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
              !f. f IN B
                  ==> ring_sum w (group_carrier M)
                        (\x. ring_mul w ((a:V->W) x) (f x)) IN
                      IMAGE (u:A->W) (ring_carrier r)}` THEN
  SUBGOAL_THEN
   `!a. a IN Bd <=>
        a IN EXTENSIONAL (group_carrier M) /\
        (!x. x IN group_carrier M ==> (a:V->W) x IN ring_carrier w) /\
        !f. f IN B
            ==> ring_sum w (group_carrier M) (\x. ring_mul w (a x) (f x)) IN
                IMAGE (u:A->W) (ring_carrier r)`
  (LABEL_TAC "Bd") THENL
   [EXPAND_TAC "Bd" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `tf = \a:V->W. RESTRICTION (group_carrier N)
                   (\n:X. ring_sum w (group_carrier M)
                            (\x. ring_mul w (a x) ((bp:X->V->W) n x)))` THEN
  SUBGOAL_THEN
   `(!a n. n IN group_carrier N
           ==> (tf:(V->W)->X->W) a n =
               ring_sum w (group_carrier M)
                 (\x. ring_mul w (a x) ((bp:X->V->W) n x))) /\
    (!a. tf a IN EXTENSIONAL (group_carrier N))`
  (CONJUNCTS_THEN2 (LABEL_TAC "Fev") (LABEL_TAC "Fext")) THENL
   [EXPAND_TAC "tf" THEN SIMP_TAC[RESTRICTION; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < CARD(group_carrier M)
        ==> RESTRICTION (group_carrier M) (\x:V. (C:V->num->W) x i) IN Bd`
  (LABEL_TAC "beta") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "Bd" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    USE_THEN "Cd" (MP_TAC o SPECL [`i:num`; `f:V->W`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN Bd
        ==> ?c. (!i. i < CARD(group_carrier M) ==> c i IN ring_carrier r) /\
                !x. x IN group_carrier M
                    ==> (a:V->W) x =
                        ring_sum w {i | i < CARD(group_carrier M)}
                          (\i. ring_mul w ((u:A->W)(c i))
                                 ((C:V->num->W) x i))`
  (LABEL_TAC "exp") THENL
   [X_GEN_TAC `a:V->W` THEN USE_THEN "Bd" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i < CARD(group_carrier M)
          ==> ?c. c IN ring_carrier r /\
                  (u:A->W) c =
                  ring_sum w (group_carrier M)
                    (\x. ring_mul w ((a:V->W) x) ((b:num->V->W) i x))`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(SMT[IN_IMAGE]
       `(y:W) IN IMAGE (u:A->W) s ==> ?c. c IN s /\ u c = y`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      USE_THEN "bB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    EXISTS_TAC `c:num->A` THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (w:W ring) {i | i < CARD(group_carrier(M:V group))}
        (\i. ring_mul w
               (ring_sum w (group_carrier M)
                  (\y. ring_mul w ((a:V->W) y) ((b:num->V->W) i y)))
               ((C:V->num->W) x i))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (w:W ring) (group_carrier(M:V group))
        (\y. ring_mul w ((a:V->W) y)
               (ring_sum w {i | i < CARD(group_carrier M)}
                  (\i. ring_mul w ((C:V->num->W) x i)
                   ((b:num->V->W) i y))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum (w:W ring) (group_carrier(M:V group))
          (\y. if y = x then (a:V->W) x else ring_0 w)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "dual" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_CASES_TAC `(y:V) = x` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (w:W ring) (group_carrier(M:V group))
        (\y. ring_sum w {i | i < CARD(group_carrier M)}
               (\i. ring_mul w
                      (ring_mul w ((a:V->W) y) ((b:num->V->W) i y))
                      ((C:V->num->W) x i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (w:W ring) a (ring_mul w c b) =
        ring_mul w (ring_mul w a b) c`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a g x. a IN Bd /\ g IN group_carrier(galois_group(r,w) (u:A->W)) /\
            x IN group_carrier M
            ==> (a:V->W)((m:(W->W)->V->V) g x) = g(a x)`
  (LABEL_TAC "eqv") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "exp" (MP_TAC o SPEC `a:V->W`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
      check (fun th -> concl th =
        `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`)) THEN
    SUBGOAL_THEN `(m:(W->W)->V->V) g x IN group_carrier M` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
      MP_TAC THENL
       [ASM_SIMP_TAC[]; UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(w:W ring,w) g`)) o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
        USE_THEN "Cw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->W)((c:num->A) i) IN ring_carrier w` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(w:W ring,w) g`)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:V->W) (f:V->W).
      ring_sum w (group_carrier M)
        (\x. ring_mul w (RESTRICTION (group_carrier M) g x) (f x)) =
      ring_sum w (group_carrier M) (\x. ring_mul w (g x) (f x))`
  (LABEL_TAC "rsum") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p q. p IN ring_carrier r /\ q IN ring_carrier r
           ==> ring_add w ((u:A->W) p) (u q) = u(ring_add r p q)) /\
    (!p. p IN ring_carrier r ==> ring_neg w ((u:A->W) p) = u(ring_neg r p)) /\
    (!p q. p IN ring_carrier r /\ q IN ring_carrier r
           ==> ring_mul w ((u:A->W) p) (u q) = u(ring_mul r p q)) /\
    (!p. p IN ring_carrier r ==> (u:A->W) p IN ring_carrier w) /\
    (u:A->W)(ring_0 r) = ring_0 w`
  STRIP_ASSUME_TAC THENL
   [(let hth = ASSUME `ring_homomorphism(r:A ring,w:W ring) u` in
     SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD hth;
              MATCH_MP RING_HOMOMORPHISM_NEG hth;
              MATCH_MP RING_HOMOMORPHISM_MUL hth;
              MATCH_MP RING_HOMOMORPHISM_0 hth] THEN
     MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; hth]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier M) (\x:V. ring_0 w) IN Bd /\
    (!a b. a IN Bd /\ b IN Bd
           ==> RESTRICTION (group_carrier M)
                 (\x. ring_add w ((a:V->W) x) (b x)) IN Bd) /\
    (!a. a IN Bd
         ==> RESTRICTION (group_carrier M) (\x. ring_neg w ((a:V->W) x))
             IN Bd)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "Bd" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[RESTRICTION; RING_0; RING_ADD; RING_NEG] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sum w (group_carrier M)
        (\x:V. ring_mul w (ring_0 w) ((f:V->W) x)) =
        ring_0 w`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum (w:W ring) (group_carrier(M:V group)) (\x:V. ring_0 w)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_LZERO];
          REWRITE_TAC[RING_SUM_0]];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 r:A` THEN
      ASM_REWRITE_TAC[RING_0];
      MAP_EVERY X_GEN_TAC [`a:V->W`; `b:V->W`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sum w (group_carrier M)
          (\x. ring_mul w (ring_add w ((a:V->W) x) (b x)) ((f:V->W) x)) =
        ring_add w (ring_sum w (group_carrier M) (\x. ring_mul w (a x) (f x)))
                   (ring_sum w (group_carrier M) (\x. ring_mul w (b x) (f x)))`
      SUBST1_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_ADD_RDISTRIB];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sum w (group_carrier M) (\x. ring_mul w ((a:V->W) x) ((f:V->W) x))
        IN IMAGE (u:A->W) (ring_carrier r) /\
        ring_sum w (group_carrier M) (\x. ring_mul w ((b:V->W) x) (f x))
        IN IMAGE (u:A->W) (ring_carrier r)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ring_add r p q:A` THEN ASM_SIMP_TAC[RING_ADD];
      X_GEN_TAC `a:V->W` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sum w (group_carrier M)
          (\x. ring_mul w (ring_neg w ((a:V->W) x)) ((f:V->W) x)) =
        ring_neg w (ring_sum w (group_carrier M) (\x. ring_mul w (a x) (f x)))`
      SUBST1_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_LNEG];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sum w (group_carrier M) (\x. ring_mul w ((a:V->W) x) ((f:V->W) x))
        IN IMAGE (u:A->W) (ring_carrier r)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_neg r p:A` THEN ASM_SIMP_TAC[RING_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r
         ==> RESTRICTION (group_carrier M)
               (\x:V. if x = group_id M then (u:A->W) c else ring_0 w)
             IN Bd) /\
    (!a b. a IN Bd /\ b IN Bd
           ==> RESTRICTION (group_carrier M)
                 (\z. ring_sum w (group_carrier M)
                        (\x. ring_mul w ((a:V->W) x)
                               (b(group_mul M (group_inv M x) z)))) IN Bd) /\
    (!a. a IN Bd
         ==> RESTRICTION (group_carrier M) (\x. (a:V->W)(group_inv M x))
             IN Bd)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      USE_THEN "Bd" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[RESTRICTION] THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0];
        ALL_TAC] THEN
      X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                     `m:(W->W)->V->V`; `B:(V->W)->bool`; `f:V->W`]
        HOPF_ORDER_COUNIT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul r c p:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
      SUBGOAL_THEN
       `(u:A->W)(ring_mul r c p) = ring_mul w (u c) (u p)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `(f:V->W)(group_id M)`)) THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (w:W ring) (group_carrier(M:V group))
          (\x. if x = group_id M
               then ring_mul w ((u:A->W) c) ((f:V->W)(group_id M))
               else ring_0 w)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA; GROUP_ID; RING_MUL]];
      MAP_EVERY X_GEN_TAC [`a:V->W`; `b:V->W`] THEN
        USE_THEN "Bd" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
        SIMP_TAC[RESTRICTION; RING_SUM] THEN X_GEN_TAC `f:V->W` THEN
        DISCH_TAC THEN
        MATCH_MP_TAC HOPF_ORDER_DUAL_CONVOLUTION_CLOSED THEN
        MAP_EVERY EXISTS_TAC [`m:(W->W)->V->V`; `B:(V->W)->bool`] THEN
        ASM_REWRITE_TAC[];
      X_GEN_TAC `a:V->W` THEN
        USE_THEN "Bd" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN X_GEN_TAC `f:V->W` THEN
        DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_sum w (group_carrier M)
            (\x. ring_mul w ((a:V->W)(group_inv M x)) ((f:V->W) x)) =
          ring_sum w (group_carrier M)
            (\x. ring_mul w (a x)
                   (RESTRICTION (group_carrier M) (\x. f(group_inv M x)) x))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
          EXISTS_TAC `group_inv (M:V group)` THEN
          EXISTS_TAC `group_inv (M:V group)` THEN
          SIMP_TAC[GROUP_INV; GROUP_INV_INV; RESTRICTION];
          FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
          ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. (!x. x IN group_carrier M ==> (a:V->W) x IN ring_carrier w)
         ==> (tf:(V->W)->X->W) a IN
             ring_carrier(product_ring (group_carrier N) (\n. w))) /\
    (!c. c IN ring_carrier r
         ==> tf(RESTRICTION (group_carrier M)
                 (\x:V. if x = group_id M then (u:A->W) c else ring_0 w)) =
             RESTRICTION (group_carrier N) (\n. u c)) /\
    (!a b. (!x. x IN group_carrier M ==> (a:V->W) x IN ring_carrier w) /\
           (!x. x IN group_carrier M ==> (b:V->W) x IN ring_carrier w)
           ==> ring_add (product_ring (group_carrier N) (\n. w)) (tf a) (tf b) =
               tf(RESTRICTION (group_carrier M)
                  (\x. ring_add w (a x) (b x)))) /\
    (!a. (!x. x IN group_carrier M ==> (a:V->W) x IN ring_carrier w)
         ==> ring_neg (product_ring (group_carrier N) (\n. w)) (tf a) =
             tf(RESTRICTION (group_carrier M) (\x. ring_neg w (a x)))) /\
    (!a b. (!x. x IN group_carrier M ==> (a:V->W) x IN ring_carrier w) /\
           (!x. x IN group_carrier M ==> (b:V->W) x IN ring_carrier w)
           ==> ring_mul (product_ring (group_carrier N) (\n. w)) (tf a) (tf b) =
               tf(RESTRICTION (group_carrier M)
                    (\z. ring_sum w (group_carrier M)
                           (\x. ring_mul w (a x)
                                  (b(group_mul M (group_inv M x) z))))))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tf" THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION; IN_CARTESIAN_PRODUCT;
                RESTRICTION_IN_EXTENSIONAL] THEN
    USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THENL
       [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ASM_SIMP_TAC[RESTRICTION; RING_SUM]];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `n:X` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (w:W ring) (group_carrier(M:V group))
          (\x. if x = group_id M then (u:A->W) c else ring_0 w)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RID; GROUP_ID];
        ASM_SIMP_TAC[RING_SUM_DELTA; GROUP_ID]];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_ADD_RDISTRIB];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_LNEG];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_CONVOLUTION_CHARACTER THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN Bd ==> !x. x IN group_carrier M ==> (a:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [USE_THEN "Bd" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (tf:(V->W)->X->W) Bd subring_of
    product_ring (group_carrier N) (\x:X. (w:W ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `a:V->W` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `RESTRICTION (group_carrier M)
        (\x:V. if x = group_id M then (u:A->W)(ring_0 r) else ring_0 w)` THEN
      ASM_SIMP_TAC[RING_0] THEN REWRITE_TAC[PRODUCT_RING];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `RESTRICTION (group_carrier M)
        (\x:V. if x = group_id M then (u:A->W)(ring_1 r) else ring_0 w)` THEN
      ASM_SIMP_TAC[RING_1] THEN
      REWRITE_TAC[PRODUCT_RING; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)];
      X_GEN_TAC `a:V->W` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier M) (\x. ring_neg w ((a:V->W) x))` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `a:V->W` THEN DISCH_TAC THEN
      X_GEN_TAC `b:V->W` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `RESTRICTION (group_carrier M)
                    (\x. ring_add w ((a:V->W) x) (b x))` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `a:V->W` THEN DISCH_TAC THEN
      X_GEN_TAC `b:V->W` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier M)
          (\z. ring_sum w (group_carrier M)
                 (\x. ring_mul w ((a:V->W) x)
                        (b(group_mul M (group_inv M x) z))))` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> RESTRICTION (group_carrier N) (\x:X. (u:A->W) c) IN
            IMAGE (tf:(V->W)->X->W) Bd`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier M)
      (\x:V. if x = group_id M then (u:A->W) c else ring_0 w)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hopf_order] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
       `ring_homomorphism(r:A ring,product_ring (group_carrier N)
                          (\x:X. (w:W ring)))
          (\a:A. RESTRICTION (group_carrier N) (\x:X. (u:A->W) a))`
      ASSUME_TAC THENL
       [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `n:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; ETA_AX];
        ALL_TAC] THEN
      ABBREV_TAC
       `bs = IMAGE (\i. (tf:(V->W)->X->W)
                          (RESTRICTION (group_carrier M)
                           (\x:V. (C:V->num->W) x i)))
                   {i | i < CARD(group_carrier(M:V group))}` THEN
      SUBGOAL_THEN
       `ring_span (r,product_ring (group_carrier N) (\x:X. (w:W ring)))
          (\a:A. RESTRICTION (group_carrier N) (\x. (u:A->W) a)) bs =
        IMAGE (tf:(V->W)->X->W) Bd`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC ring_span_INDUCT THEN
    REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC IN_SUBRING_0 THEN FIRST_ASSUM ACCEPT_TAC;
            EXPAND_TAC "bs" THEN
            REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
              REPEAT STRIP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
              USE_THEN "beta" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
            ASM_REWRITE_TAC[];
            REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
            ASM_SIMP_TAC[]];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:V->W` THEN
            DISCH_TAC THEN
            USE_THEN "exp" (MP_TAC o SPEC `a:V->W`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
            SUBGOAL_THEN
             `(tf:(V->W)->X->W) a =
              ring_sum (product_ring (group_carrier N) (\x:X. (w:W ring)))
                {i | i < CARD(group_carrier(M:V group))}
                (\i. ring_mul (product_ring (group_carrier N) (\x:X. w))
                       (RESTRICTION (group_carrier N)
                        (\x. (u:A->W)((c:num->A) i)))
                       (tf(RESTRICTION (group_carrier M)
                           (\x. (C:V->num->W) x i))))`
            SUBST1_TAC THENL
           [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o
              rand o snd) THEN
              ANTS_TAC THENL
               [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
                X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
                 [MP_TAC(ISPECL [`r:A ring`;
                                 `product_ring (group_carrier N)
                                  (\x:X. (w:W ring))`;
                                 `\a:A. RESTRICTION (group_carrier N)
                                  (\x:X. (u:A->W) a)`;
                                 `(c:num->A) i`]
                                   RING_HOMOMORPHISM_IN_CARRIER) THEN
                  ASM_SIMP_TAC[];
                  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
                DISCH_THEN SUBST1_TAC] THEN
              EXPAND_TAC "tf" THEN
              REWRITE_TAC[RESTRICTION_EXTENSION; PRODUCT_RING] THEN
              X_GEN_TAC `n:X` THEN DISCH_TAC THEN
              USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
              ASM_SIMP_TAC[RESTRICTION] THEN
            TRANS_TAC EQ_TRANS
               `ring_sum (w:W ring) (group_carrier(M:V group))
                  (\x. ring_sum w {i | i < CARD(group_carrier M)}
                         (\i. ring_mul w
                                (ring_mul w ((u:A->W)((c:num->A) i))
                                 ((C:V->num->W) x i))
                                ((bp:X->V->W) n x)))` THEN
              CONJ_TAC THENL
               [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN
                DISCH_TAC THEN
                REWRITE_TAC[] THEN
                FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
                  [MATCH_MP th (ASSUME `(x:V) IN group_carrier M`)]) o
                  check (fun th -> is_forall(concl th) &&
                    can (find_term ((=) `a:V->W`)) (concl th) &&
                    can (find_term ((=) `C:V->num->W`)) (concl th))) THEN
                CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
                ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT
                  STRIP_TAC THEN
                MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
                MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
                EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
                ALL_TAC] THEN
            W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o
              lhand o snd) THEN
              ANTS_TAC THENL
               [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT
                STRIP_TAC THEN
                REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
                DISCH_THEN SUBST1_TAC] THEN
              MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
              X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
              W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o
                rand o snd) THEN
              ANTS_TAC THENL
               [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
                MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
                DISCH_THEN(SUBST1_TAC o SYM)] THEN
              MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
              REWRITE_TAC[] THEN
              MATCH_MP_TAC(GEN_ALL(RING_RULE
               `ring_mul (w:W ring) (ring_mul w a c) b =
                ring_mul w a (ring_mul w c b)`)) THEN
              ASM_SIMP_TAC[];
            MATCH_MP_TAC RING_SPAN_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
              X_GEN_TAC `i:num` THEN DISCH_TAC THEN
              MP_TAC(ISPECL
               [`\a:A. RESTRICTION (group_carrier N)
                 (\x:X. (u:A->W) a)`; `r:A ring`;
                `product_ring (group_carrier N) (\x:X. (w:W ring))`;
                `bs:(X->W)->bool`;
                `(c:num->A) i`;
                `(tf:(V->W)->X->W)(RESTRICTION (group_carrier M)
                                   (\x. (C:V->num->W) x i))`]
               RING_SPAN_MUL) THEN
              REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
              ASM_SIMP_TAC[] THEN
              CONJ_TAC THENL
               [MP_TAC(ISPECL [`r:A ring`;
                               `product_ring (group_carrier N)
                                (\x:X. (w:W ring))`;
                               `\a:A. RESTRICTION (group_carrier N)
                                (\x:X. (u:A->W) a)`;
                               `(c:num->A) i`]
                                 RING_HOMOMORPHISM_IN_CARRIER) THEN
                ASM_SIMP_TAC[];
                MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
                 [EXPAND_TAC "bs" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
                  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
                  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RESTRICTION]]]]];
        ALL_TAC] THEN
      REWRITE_TAC[finite_algebra] THEN
      SUBGOAL_THEN
       `ring_carrier(subring_generated
          (product_ring (group_carrier N) (\x:X. (w:W ring)))
          (IMAGE (tf:(V->W)->X->W) Bd)) = IMAGE tf Bd`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_homomorphism
         (r,subring_generated
              (product_ring (group_carrier N) (\x:X. (w:W ring)))
              (IMAGE (tf:(V->W)->X->W) Bd))
         (\a:A. RESTRICTION (group_carrier N) (\x. (u:A->W) a))`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN] THEN
      EXISTS_TAC `bs:(X->W)->bool` THEN
      SUBGOAL_THEN `(bs:(X->W)->bool) SUBSET IMAGE (tf:(V->W)->X->W) Bd`
      ASSUME_TAC THENL
       [EXPAND_TAC "bs" THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        USE_THEN "beta" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "bs" THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_span (r,product_ring (group_carrier N) (\x:X. (w:W ring)))
          (\a:A. RESTRICTION (group_carrier N) (\x. (u:A->W) a)) bs` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_SUBRING_GENERATED THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        FIRST_ASSUM ACCEPT_TAC] THEN
      REWRITE_TAC[GSYM SUBSET] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:V->W` THEN DISCH_TAC THEN
      X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN X_GEN_TAC `n:X` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
        check (fun th -> concl th =
          `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`)) THEN
      SUBGOAL_THEN `(m':(W->W)->X->X) g n IN group_carrier N` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(!y. y IN group_carrier M
             ==> (m:(W->W)->V->V) g y IN group_carrier M) /\
        (!y y'. y IN group_carrier M /\ y' IN group_carrier M /\
                (m:(W->W)->V->V) g y = m g y' ==> y = y')`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`group_carrier M:V->bool`; `(m:(W->W)->V->V) g`]
          SURJECTIVE_IFF_INJECTIVE) THEN
        ASM_REWRITE_TAC[SUBSET_REFL] THEN
        UNDISCH_TAC
         `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M` THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
        ALL_TAC] THEN
      USE_THEN "Fev" (fun th -> ASM_SIMP_TAC[th]) THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
         (MATCH_MP RING_HOMOMORPHISM_SUM
           (ASSUME `ring_homomorphism(w:W ring,w) g`)) o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
        [SYM(ASSUME
          `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) =
           group_carrier M`)] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w:W ring,w) g`)];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!k. k < CARD(group_carrier M)
            ==> RESTRICTION (group_carrier M)
                  (\x:V. ring_mul w ((a:V->W) x) ((b:num->V->W) k x)) IN Bd`
      ASSUME_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        UNDISCH_TAC `(a:V->W) IN Bd` THEN
        USE_THEN "Bd" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[RESTRICTION; RING_MUL] THEN
        X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC
         `ring_mul (product_ring (group_carrier M) (\x:V. (w:W ring)))
            ((b:num->V->W) k) (f:V->W)`) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION] THEN
        MATCH_MP_TAC(GEN_ALL(RING_RULE
         `ring_mul (w:W ring) a (ring_mul w b c) =
          ring_mul w (ring_mul w a b) c`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`CARD(group_carrier(M:V group))`;
        `\k. (tf:(V->W)->X->W)
               (RESTRICTION (group_carrier M) (\x:V. (C:V->num->W) x k))`;
        `\k. (tf:(V->W)->X->W)
               (RESTRICTION (group_carrier M)
                  (\x:V. ring_mul w ((a:V->W) x) ((b:num->V->W) k x)))`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`n:X`; `n':X`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_mul N n n' IN group_carrier(N:X group)`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      USE_THEN "Fev" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `(!x. x IN group_carrier M ==> (bp:X->V->W) n x IN ring_carrier w) /\
        (!x. x IN group_carrier M ==> (bp:X->V->W) n' x IN ring_carrier w) /\
        (!x. x IN group_carrier M ==> (a:V->W) x IN ring_carrier w)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier M
            ==> ring_sum w {k | k < CARD(group_carrier M)}
                  (\k. ring_mul w
                         (ring_sum w (group_carrier M)
                            (\z. ring_mul w ((C:V->num->W) z k)
                             ((bp:X->V->W) n z)))
                         ((b:num->V->W) k x)) = bp n x`
      (LABEL_TAC "Ebp") THENL
       [REPEAT STRIP_TAC THEN USE_THEN "E" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (w:W ring) (group_carrier(M:V group))
          (\x. ring_sum w {k | k < CARD(group_carrier M)}
                 (\k. ring_mul w
                        (ring_sum w (group_carrier M)
                           (\z. ring_mul w ((C:V->num->W) z k)
                            ((bp:X->V->W) n z)))
                        (ring_mul w (ring_mul w ((a:V->W) x)
                                     ((b:num->V->W) k x))
                                    (bp n' x))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS
         `ring_mul (w:W ring)
            (ring_sum w {k | k < CARD(group_carrier(M:V group))}
               (\k. ring_mul w
                      (ring_sum w (group_carrier M)
                         (\z. ring_mul w ((C:V->num->W) z k)
                          ((bp:X->V->W) n z)))
                      ((b:num->V->W) k x)))
            (ring_mul w ((a:V->W) x) (bp n' x))` THEN
        CONJ_TAC THENL
         [USE_THEN "Ebp" (fun th -> ASM_SIMP_TAC[th]) THEN
          MATCH_MP_TAC(GEN_ALL(RING_RULE
           `ring_mul (w:W ring) a (ring_mul w b c) =
            ring_mul w b (ring_mul w a c)`)) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
          REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
          ASM_SIMP_TAC[RING_SUM];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(GEN_ALL(RING_RULE
         `ring_mul (w:W ring) (ring_mul w t bk) (ring_mul w a q) =
          ring_mul w t (ring_mul w (ring_mul w a bk) q)`)) THEN
        ASM_SIMP_TAC[RING_SUM];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[RING_SUM];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_SUM] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
       `!n x. n IN group_carrier N /\ x IN group_carrier M
              ==> (bp:X->V->W) (group_inv N n) x = bp n (group_inv M x)`
      (LABEL_TAC "bpinv") THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_mul w ((bp:X->V->W) (group_inv N n) x) (bp n x) = ring_1 w`
        ASSUME_TAC THENL
         [TRANS_TAC EQ_TRANS
           `(bp:X->V->W) (group_mul N (group_inv N n) n) x` THEN
          CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_INV];
            REWRITE_TAC[MATCH_MP GROUP_MUL_LINV
              (ASSUME `(n:X) IN group_carrier N`)] THEN
            ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul w ((bp:X->V->W) n (group_inv M x)) (bp n x) = ring_1 w`
        ASSUME_TAC THENL
         [TRANS_TAC EQ_TRANS
           `(bp:X->V->W) n (group_mul M (group_inv M x) x)` THEN
          CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_INV];
            REWRITE_TAC[MATCH_MP GROUP_MUL_LINV
              (ASSUME `(x:V) IN group_carrier M`)] THEN
            ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`w:W ring`; `(bp:X->V->W) n x`] THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; GROUP_INV] THEN CONJ_TAC THENL
         [DISCH_TAC THEN
          UNDISCH_TAC
           `ring_mul w ((bp:X->V->W) (group_inv N n) x) (bp n x) =
            ring_1 w` THEN
          ASM_SIMP_TAC[RING_MUL_RZERO; GROUP_INV] THEN
          MP_TAC(ISPEC `w:W ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
          MESON_TAC[];
          MP_TAC(ISPECL [`w:W ring`; `(bp:X->V->W) n x`;
                         `(bp:X->V->W) (group_inv N n) x`] RING_MUL_SYM) THEN
          MP_TAC(ISPECL [`w:W ring`; `(bp:X->V->W) n x`;
                         `(bp:X->V->W) n (group_inv M x)`] RING_MUL_SYM) THEN
          ASM_SIMP_TAC[GROUP_INV]];
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:V->W` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `RESTRICTION (group_carrier M)
                  (\x. (a:V->W)(group_inv M x))` THEN
      ASM_SIMP_TAC[] THEN
      EXPAND_TAC "tf" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `n:X` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
      USE_THEN "rsum" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
      EXISTS_TAC `group_inv (M:V group)` THEN
      EXISTS_TAC `group_inv (M:V group)` THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
    MAP_EVERY X_GEN_TAC [`n:X`; `n':X`] THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        let c = snd(strip_forall(concl th)) in
        is_imp c && is_eq(rand c) && type_of(lhs(rand c)) = `:X`)) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(!z. z IN group_carrier M ==> (bp:X->V->W) n z IN ring_carrier w) /\
        (!z. z IN group_carrier M ==> (bp:X->V->W) n' z IN ring_carrier w)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "E" (MP_TAC o SPECL [`(bp:X->V->W) n`; `x:V`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "E" (MP_TAC o SPECL [`(bp:X->V->W) n'`; `x:V`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `RESTRICTION (group_carrier M) (\x:V. (C:V->num->W) x k)` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `tf:(V->W)->X->W`)) (concl th) &&
          can (find_term ((=) `n':X`)) (concl th))) THEN
      ANTS_TAC THENL [USE_THEN "beta" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
      USE_THEN "Fev" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "rsum" (fun th -> REWRITE_TAC[th])]);;

let HOPF_ORDER_PREDUAL = prove
 (`!r w (u:A->W) (M:V group) m B (N:X group) (bp:X->V->W) dv.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\ FINITE(group_carrier N) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        (!n x. n IN group_carrier N /\ x IN group_carrier M
               ==> bp n x IN ring_carrier w) /\
        (!n. n IN group_carrier N ==> dv n IN ring_carrier w) /\
        hopf_order (r,w) u M m B /\
        (!a. a IN EXTENSIONAL (group_carrier M) /\
             (!x. x IN group_carrier M ==> a x IN ring_carrier w) /\
             (!f. f IN B
                  ==> ring_sum w (group_carrier M)
                        (\x. ring_mul w (a x) (f x)) IN
                      IMAGE u (ring_carrier r))
             ==> ring_sum w (group_carrier N)
                   (\n. ring_mul w (dv n)
                          (ring_sum w (group_carrier M)
                             (\x. ring_mul w (a x) (bp n x)))) IN
                 IMAGE u (ring_carrier r))
        ==> RESTRICTION (group_carrier M)
              (\x. ring_sum w (group_carrier N)
                     (\n. ring_mul w (dv n) (bp n x))) IN B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `B subring_of product_ring (group_carrier M) (\x:V. (w:W ring)) /\
    (!a. a IN ring_carrier r
         ==> RESTRICTION (group_carrier M) (\x:V. (u:A->W) a) IN B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_order (r,w) (u:A->W) (M:V group) m (B:(V->W)->bool)` THEN
    SIMP_TAC[hopf_order];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`]
    HOPF_ORDER_DUAL_BASIS_EQUIVARIANT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->V->W` (X_CHOOSE_THEN `C:V->num->W`
    (CONJUNCTS_THEN2 (LABEL_TAC "bB") (CONJUNCTS_THEN2 (LABEL_TAC "Cw")
     (CONJUNCTS_THEN2 (LABEL_TAC "dual") (CONJUNCTS_THEN2 (LABEL_TAC "bi")
      (CONJUNCTS_THEN2 (LABEL_TAC "Ceq") (CONJUNCTS_THEN2 (LABEL_TAC "Cd")
        (LABEL_TAC "E"))))))))) THEN
  ABBREV_TAC
   `f = \x:V. ring_sum w (group_carrier N)
                (\n:X. ring_mul w ((dv:X->W) n) ((bp:X->V->W) n x))` THEN
  SUBGOAL_THEN `!x. x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < CARD(group_carrier M)
        ==> ?c. c IN ring_carrier r /\
                (u:A->W) c =
                ring_sum w (group_carrier M)
                  (\x. ring_mul w ((C:V->num->W) x i) ((f:V->W) x))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SMT[IN_IMAGE]
     `(y:W) IN IMAGE (u:A->W) s ==> ?c. c IN s /\ u c = y`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `RESTRICTION (group_carrier M) (\x:V. (C:V->num->W) x i)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `dv:X->W`)) (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN
      USE_THEN "Cd" (MP_TAC o SPECL [`i:num`; `g:V->W`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "f" THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (w:W ring) (group_carrier(N:X group))
        (\n. ring_mul w ((dv:X->W) n)
               (ring_sum w (group_carrier(M:V group))
                  (\x. ring_mul w ((C:V->num->W) x i)
                   ((bp:X->V->W) n x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (w:W ring) (group_carrier(N:X group))
        (\n. ring_sum w (group_carrier(M:V group))
               (\x. ring_mul w ((C:V->num->W) x i)
                      (ring_mul w ((dv:X->W) n) ((bp:X->V->W) n x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (w:W ring) p (ring_mul w c b) =
        ring_mul w c (ring_mul w p b)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c")) THEN
  MATCH_MP_TAC FUNCTION_SPAN_IN_SUBRING THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier M:V->bool`;
    `CARD(group_carrier(M:V group))`; `b:num->V->W`; `c:num->A`] THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `y:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  USE_THEN "E" (MP_TAC o SPECL [`f:V->W`; `y:V`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "c" (fun th -> ASM_SIMP_TAC[th]));;

let HOPF_ORDER_LEAST = prove
 (`!r w (u:A->W) (M:V group) m B (N:X group) m' bp.
        PID r /\ field w /\ ring_char w = 0 /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        abelian_group N /\ FINITE(group_carrier N) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (N,N) (m' g) /\
                 IMAGE (m' g) (group_carrier N) = group_carrier N) /\
        (!n x. n IN group_carrier N /\ x IN group_carrier M
               ==> bp n x IN ring_carrier w) /\
        (!n x y. n IN group_carrier N /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> bp n (group_mul M x y) = ring_mul w (bp n x) (bp n y)) /\
        (!n n' x. n IN group_carrier N /\ n' IN group_carrier N /\
                  x IN group_carrier M
                  ==> bp (group_mul N n n') x = ring_mul w (bp n x)
                    (bp n' x)) /\
        (!n. n IN group_carrier N ==> bp n (group_id M) = ring_1 w) /\
        (!x. x IN group_carrier M ==> bp (group_id N) x = ring_1 w) /\
        (!n n'. n IN group_carrier N /\ n' IN group_carrier N /\
                (!x. x IN group_carrier M ==> bp n x = bp n' x)
                ==> n = n') /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M /\
               (!n. n IN group_carrier N ==> bp n x = bp n y)
               ==> x = y) /\
        (!g n x. g IN group_carrier(galois_group(r,w) u) /\
                 n IN group_carrier N /\ x IN group_carrier M
                 ==> bp (m' g n) (m g x) = g(bp n x)) /\
        hopf_order (r,w) u M m B
        ==> ?D. hopf_order (r,w) u M m D /\
                !B'. hopf_order (r,w) u M m B' ==> D SUBSET B'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier(galois_group(r,w) (u:A->W))
         ==> IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M /\
             m g (group_id M) = group_id M) /\
    (!g. g IN group_carrier(galois_group(r,w) (u:A->W))
         ==> IMAGE ((m':(W->W)->X->X) g) (group_carrier N) = group_carrier N /\
             m' g (group_id N) = group_id N) /\
    (!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
           x IN group_carrier M
           ==> (m:(W->W)->V->V) g x IN group_carrier M) /\
    (!g n. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
           n IN group_carrier N
           ==> (m':(W->W)->X->X) g n IN group_carrier N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        can (find_term ((=) `group_homomorphism (M:V group,M)`)) (concl th)));
      FIRST_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        can (find_term ((=) `group_homomorphism (N:X group,N)`)) (concl th)));
      FIRST_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        can (find_term ((=) `group_homomorphism (M:V group,M)`)) (concl th)));
      FIRST_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        can (find_term ((=) `group_homomorphism (N:X group,N)`))
          (concl th)))] THEN
    ANTS_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`; `N:X group`;
                 `m':(W->W)->X->X`; `bp:X->V->W`] HOPF_ORDER_DUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `?S. hopf_order (r,w) (u:A->W) (N:X group) m' S /\
        !Q. hopf_order (r,w) u N m' Q ==> Q SUBSET S`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_ORDER_GREATEST THEN
    FIRST_ASSUM(fun th ->
      if can (term_match [] `hopf_order (r,w) (u:A->W) (N:X group) m' Q`)
             (concl th)
      then EXISTS_TAC(rand(concl th)) else NO_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `N:X group`;
                 `m':(W->W)->X->X`; `S:(X->W)->bool`; `M:V group`;
                 `m:(W->W)->V->V`; `\(x:V) (n:X). (bp:X->V->W) n x`]
    HOPF_ORDER_DUAL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `hopf_order (r,w) (u:A->W) (M:V group) m Q`)
           (concl th)
    then EXISTS_TAC(rand(concl th)) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `B':(V->W)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `dv:X->W` THEN STRIP_TAC THEN
  MATCH_MP_TAC HOPF_ORDER_PREDUAL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `m:(W->W)->V->V`] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `a:V->W` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B':(V->W)->bool`; `N:X group`;
                 `m':(W->W)->X->X`; `bp:X->V->W`] HOPF_ORDER_DUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (group_carrier N)
      (\n:X. ring_sum w (group_carrier M)
               (\x:V. ring_mul w ((a:V->W) x) ((bp:X->V->W) n x)))` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `dv:X->W`)) (concl th))) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o MATCH_MP
      (ASSUME `!Q. hopf_order (r,w) (u:A->W) (N:X group) m' Q
                   ==> Q SUBSET S`)) THEN
    ONCE_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `a:V->W` THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION]]);;

let HOPF_ORDER_LEAST_AUTOMORPHISM = prove
 (`!r w (u:A->W) (M:V group) m D s.
        hopf_order (r,w) u M m D /\
        (!B. hopf_order (r,w) u M m B ==> D SUBSET B) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (m g) (group_carrier M) = group_carrier M) /\
        group_automorphism M s /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> s(m g x) = m g (s x))
        ==> IMAGE (\f. RESTRICTION (group_carrier M) (f o s)) D = D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s':V->V` MP_TAC o
    REWRITE_RULE[group_automorphism; group_isomorphism] o
    check (fun th -> concl th = `group_automorphism (M:V group) s`)) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier M ==> (s:V->V) x IN group_carrier M) /\
    (!x. x IN group_carrier M ==> (s':V->V) x IN group_carrier M)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`group_homomorphism (M,M) (s:V->V)`;
      `group_homomorphism (M,M) (s':V->V)`] THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:(V->W)->bool) SUBSET
    IMAGE (\f. RESTRICTION (group_carrier M) (f o (s':V->V))) D`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HOPF_ORDER_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[group_automorphism; group_isomorphism] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `s:V->V` THEN ASM_REWRITE_TAC[group_isomorphisms];
      MAP_EVERY X_GEN_TAC [`g:W->W`; `x:V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(m:(W->W)->V->V) g x = (s:V->V)(m g ((s':V->V) x))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th =
        `!x. x IN group_carrier M ==> (s':V->V)((s:V->V) x) = x`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HOPF_ORDER_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:V->W` o REWRITE_RULE[SUBSET] o
    check (fun th -> can (find_term ((=) `s':V->V`)) (concl th) &&
                     is_comb(concl th) &&
                     fst(strip_comb(concl th)) =
                       `(SUBSET):((V->W)->bool)->((V->W)->bool)->bool`)) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:V->W`
             (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `D:(V->W)->bool`; `h:V->W`]
    HOPF_ORDER_EXTENSIONAL) THEN
  ASM_REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier M)
      (RESTRICTION (group_carrier M) ((h:V->W) o (s':V->V)) o (s:V->V)) = h`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:V` THEN
  ASM_CASES_TAC `(x:V) IN group_carrier M` THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM]);;
