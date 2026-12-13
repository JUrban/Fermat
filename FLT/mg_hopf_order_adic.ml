(* ========================================================================= *)
(* Orders of functions on a finite Galois set: the closure lemma, and the    *)
(* generation criterion for Hopf orders with congruences in the place of     *)
(* identities.                                                               *)
(*                                                                           *)
(* Setting, as in hopforders.ml: r a PID, w a field, u : r -> w a            *)
(* monomorphism with Galois descent to r (an element of w fixed by the       *)
(* Galois group of (r,w) u is a fraction of r). An ORDER on a finite set N   *)
(* with an action act of that group is a subring L of the ring of functions  *)
(* N -> w that holds the constants u(a), is finite over r, is equivariant    *)
(* (f(act sg x) = sg(f x)) and separates the points of N: the clauses of     *)
(* hopf_order that do not name the group law.                                *)
(*                                                                           *)
(* - Structure of an order (the first two are the theorems of hopforders.ml  *)
(*   without the group, which are their instances N = group_carrier M):      *)
(*   an r-basis of CARD N functions that is a w-basis of all functions       *)
(*   (FUNCTION_ORDER_FREE_BASIS, the general form of HOPF_ORDER_FREE_BASIS)  *)
(*   and its equivariant dual functions cf, with                             *)
(*   f = sum_k (sum_x cf x k * f x) b_k for every f : N -> w                 *)
(*   (FUNCTION_ORDER_DUAL_BASIS_EQUIVARIANT, the general form of             *)
(*   HOPF_ORDER_DUAL_BASIS_EQUIVARIANT).                                     *)
(* - The conductor: some d != 0 of r carries every equivariant function with *)
(*   integral values into L (FUNCTION_ORDER_CONDUCTOR). This is Cramer's     *)
(*   rule for the form sum_x f x * g x, written with the dual basis: a       *)
(*   multiple u(d) cf of the dual functions lies in L, and the coefficients  *)
(*   sum_x (u(d) cf x k) * z x of u(d) z are equivariant sums of integral    *)
(*   elements, so they lie in u(r). No determinant, no completion.           *)
(* - The closure lemma: an equivariant function that is, for every c != 0    *)
(*   of r, congruent modulo u(c) to an element of L with an integral error   *)
(*   lies in L (FUNCTION_ORDER_CLOSED); in two variables, for two orders:    *)
(*   a function on N x N2 that is congruent modulo every c to finite sums    *)
(*   of products g1 t x * g2 t y is itself such a sum                        *)
(*   (FUNCTION_ORDER_TENSOR_CLOSED).                                         *)
(* - Orders from generators (FUNCTION_ORDER_GENERATORS), and the criterion:  *)
(*   HOPF_ORDER_GENERATORS with its last two antecedents, the inverse and    *)
(*   the product of the generators as identities in the generated ring,      *)
(*   replaced by congruences modulo every c != 0 with integral errors        *)
(*   (HOPF_ORDER_GENERATORS_ADIC). It serves groups whose law is given by    *)
(*   power series that converge on the points: the truncations give the      *)
(*   congruences.                                                            *)
(* - Congruences between the values of the elements of a generated ring are  *)
(*   inherited from the generators (FUNCTION_ALGEBRA_GENERATORS_CONGRUENT,   *)
(*   HOPF_ORDER_GENERATORS_CONGRUENT), and the counit clause for generators  *)
(*   with values in an ideal (HOPF_ORDER_GENERATORS_COUNIT).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

let mg_hopf_order_adic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/hopforders.ml";;

let mg_hopf_order_adic_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An order on a finite Galois set has an r-basis of CARD N functions that   *)
(* is a w-basis of all functions N -> w. This is HOPF_ORDER_FREE_BASIS       *)
(* without the group: that theorem is the instance                           *)
(* N = group_carrier M, and the proof is the same.                           *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_ORDER_FREE_BASIS = prove
 (`!r w (u:A->W) (act:(W->W)->X->X) N L.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!sg. sg IN group_carrier(galois_group(r,w) u) ==> sg y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE N /\
        (!sg. sg IN group_carrier(galois_group(r,w) u)
              ==> IMAGE (act sg) N = N) /\
        L subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN L) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) L)
                       (\a. RESTRICTION N (\x. u a)) /\
        (!f sg x. f IN L /\ sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N
                  ==> f(act sg x) = sg(f x)) /\
        (!x y. x IN N /\ y IN N /\ (!f. f IN L ==> f x = f y) ==> x = y)
        ==> ?b. (!i. i < CARD N ==> b i IN L) /\
                (!f. f IN L
                     ==> ?c. (!i. i < CARD N ==> c i IN ring_carrier r) /\
                             !x. x IN N
                                 ==> f x =
                                     ring_sum w {i | i < CARD N}
                                      (\i. ring_mul w (u(c i)) (b i x))) /\
                (!c. (!i. i < CARD N ==> c i IN ring_carrier w) /\
                     (!x. x IN N
                          ==> ring_sum w {i | i < CARD N}
                                (\i. ring_mul w (c i) (b i x)) = ring_0 w)
                     ==> !i. i < CARD N ==> c i = ring_0 w) /\
                (!f. (!x. x IN N ==> f x IN ring_carrier w)
                     ==> ?c. (!i. i < CARD N ==> c i IN ring_carrier w) /\
                             !x. x IN N
                                 ==> f x =
                                     ring_sum w {i | i < CARD N}
                                      (\i. ring_mul w (c i) (b i x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `N:X->bool`;
                 `L:(X->W)->bool`] FUNCTION_ALGEBRA_FREE_BASIS_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->X->W`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f x. f IN L /\ x IN N ==> (f:X->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `L subring_of product_ring N (\x:X. (w:W ring))` THEN
    REWRITE_TAC[subring_of; SUBSET; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < n /\ x IN N ==> (b:num->X->W) i x IN ring_carrier w`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> c i IN ring_carrier w) /\
        (!x. x IN N
             ==> ring_sum w {i:num | i < n}
                   (\i. ring_mul w (c i) ((b:num->X->W) i x)) = ring_0 w)
        ==> !i. i < n ==> c i = ring_0 w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`;
      `group_carrier(galois_group(r,w) (u:A->W))`; `act:(W->W)->X->X`;
      `N:X->bool`; `b:num->X->W`; `{i:num | i < n}`]
     EQUIVARIANT_FUNCTIONS_INDEPENDENT) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT] THEN
    MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `n <= CARD(N:X->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:W ring`; `b:num->X->W`; `{i:num | i < n}`;
                   `N:X->bool`]
      FUNCTIONS_INDEPENDENT_CARD_LE) THEN
    ASM_REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (b:num->X->W) i = b j ==> i = j`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:W ring`; `b:num->X->W`; `{i:num | i < n}`;
                   `N:X->bool`]
      FUNCTIONS_INDEPENDENT_FREE_MODULE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated
      (product_ring N (\x:X. w)) L) = (L:(X->W)->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [finite_algebra] th))) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subring_generated (product_ring N (\x:X. w)) (L:(X->W)->bool)`;
    `w:W ring`;
    `\a:A. RESTRICTION N (\x:X. (u:A->W) a)`; `u:A->W`;
    `IMAGE (b:num->X->W) {i:num | i < n}`] HOPF_POINTS_CARD_LE) THEN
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
  SUBGOAL_THEN `CARD(N:X->bool) <= n` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS
     `CARD(hopf_points
        (r,subring_generated (product_ring N (\x:X. w))
                             (L:(X->W)->bool),w)
        ((\a:A. RESTRICTION N (\x:X. (u:A->W) a)),u))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      TRANS_TAC LE_TRANS `CARD(IMAGE (b:num->X->W) {i:num | i < n})` THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[CARD_IMAGE_LE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]] THEN
    TRANS_TAC LE_TRANS
     `CARD(IMAGE (\x:X. RESTRICTION (L:(X->W)->bool) (\f:X->W. f x))
                 N)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `f:X->W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `f:X->W`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_HOPF_POINTS] THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; algebra_homomorphism] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
        EXISTS_TAC `\f:X->W. f x` THEN ASM_SIMP_TAC[RESTRICTION] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        MP_TAC(ISPECL [`\x:X. (w:W ring)`; `N:X->bool`; `x:X`]
          RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `n = CARD(N:X->bool)` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `b:num->X->W` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FUNCTIONS_INDEPENDENT_SPAN THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dual functions of that basis. cf x i is the i-th coefficient of the   *)
(* indicator of x, so that every f : N -> w is                               *)
(* sum_k (sum_x cf x k * f x) b_k; the cf are equivariant and biorthogonal   *)
(* to the b_k, and the coefficients of an element of L lie in u(r). This is  *)
(* HOPF_ORDER_DUAL_BASIS_EQUIVARIANT without the group (the instance N =     *)
(* group_carrier M), with the same proof.                                    *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_ORDER_DUAL_BASIS_EQUIVARIANT = prove
 (`!r w (u:A->W) (act:(W->W)->X->X) N L.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!sg. sg IN group_carrier(galois_group(r,w) u) ==> sg y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE N /\
        (!sg. sg IN group_carrier(galois_group(r,w) u)
              ==> IMAGE (act sg) N = N) /\
        L subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN L) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) L)
                       (\a. RESTRICTION N (\x. u a)) /\
        (!f sg x. f IN L /\ sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N
                  ==> f(act sg x) = sg(f x)) /\
        (!x y. x IN N /\ y IN N /\ (!f. f IN L ==> f x = f y) ==> x = y)
        ==> ?b (cf:X->num->W).
              (!i. i < CARD N ==> b i IN L) /\
              (!x i. x IN N /\ i < CARD N ==> cf x i IN ring_carrier w) /\
              (!x y. x IN N /\ y IN N
                     ==> ring_sum w {i | i < CARD N}
                           (\i. ring_mul w (cf x i) (b i y)) =
                         if x = y then ring_1 w else ring_0 w) /\
              (!i j. i < CARD N /\ j < CARD N
                     ==> ring_sum w N (\x. ring_mul w (cf x i) (b j x)) =
                         if i = j then ring_1 w else ring_0 w) /\
              (!sg x i. sg IN group_carrier(galois_group(r,w) u) /\
                        x IN N /\ i < CARD N
                        ==> cf (act sg x) i = sg(cf x i)) /\
              (!i f. i < CARD N /\ f IN L
                     ==> ring_sum w N (\x. ring_mul w (cf x i) (f x)) IN
                         IMAGE u (ring_carrier r)) /\
              (!f y. (!x. x IN N ==> f x IN ring_carrier w) /\ y IN N
                     ==> ring_sum w {k | k < CARD N}
                           (\k. ring_mul w
                                  (ring_sum w N
                                     (\x. ring_mul w (cf x k) (f x)))
                                  (b k y)) = f y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP FUNCTION_ORDER_FREE_BASIS th) THEN
    STRIP_ASSUME_TAC th) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let c = snd(strip_forall(concl th)) in
     is_imp c && is_eq(rand c) && is_var(lhs(rand c))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->X->W` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!f x. f IN L /\ x IN N ==> (f:X->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `L subring_of product_ring N (\x:X. (w:W ring))` THEN
    REWRITE_TAC[subring_of; SUBSET; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k y. k < CARD N /\ y IN N ==> (b:num->X->W) k y IN ring_carrier w`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k sg y. k < CARD N /\
             sg IN group_carrier(galois_group(r,w) (u:A->W)) /\ y IN N
             ==> (b:num->X->W) k ((act:(W->W)->X->X) sg y) = sg(b k y)`
  (LABEL_TAC "beq") THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cf:X->num->W.
      !x. (!i. i < CARD N ==> cf x i IN ring_carrier w) /\
          !y. y IN N
              ==> ring_sum w {i | i < CARD N}
                    (\i. ring_mul w (cf x i) ((b:num->X->W) i y)) =
                  if x = y then ring_1 w else ring_0 w`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:X` THEN
    FIRST_ASSUM(MP_TAC o
      SPEC `\y:X. if x = y then ring_1 w else ring_0 (w:W ring)` o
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
   `!f y. (!x. x IN N ==> (f:X->W) x IN ring_carrier w) /\ y IN N
          ==> ring_sum w {k | k < CARD N}
                (\k. ring_mul w (ring_sum w N
                                   (\x. ring_mul w ((cf:X->num->W) x k) (f x)))
                                ((b:num->X->W) k y)) = f y`
  (LABEL_TAC "E") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {k | k < CARD N}
        (\k. ring_sum w N
               (\x. ring_mul w (ring_mul w ((cf:X->num->W) x k) ((f:X->W) x))
                               ((b:num->X->W) k y)))` THEN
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
     `ring_sum w N
        (\x. ring_mul w ((f:X->W) x)
               (ring_sum w {k | k < CARD N}
                  (\k. ring_mul w ((cf:X->num->W) x k)
                   ((b:num->X->W) k y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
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
     `ring_sum w N
        (\x. if x = y then (f:X->W) y else ring_0 w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k j. k < CARD N /\ j < CARD N
          ==> ring_sum w N
                (\x. ring_mul w ((cf:X->num->W) x k) ((b:num->X->W) j x)) =
              if k = j then ring_1 w else ring_0 w`
  (LABEL_TAC "bi") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`w:W ring`; `b:num->X->W`; `CARD(N:X->bool)`; `N:X->bool`;
      `\k. ring_sum w N
             (\x. ring_mul w ((cf:X->num->W) x k) ((b:num->X->W) j x))`;
      `\k:num. if k = j then ring_1 w else ring_0 (w:W ring)`]
      FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[RING_SUM] THEN COND_CASES_TAC THEN
        REWRITE_TAC[RING_0; RING_1];
        X_GEN_TAC `y:X` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS `(b:num->X->W) j y` THEN CONJ_TAC THENL
         [USE_THEN "E" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          TRANS_TAC EQ_TRANS
           `ring_sum w {i | i < CARD(N:X->bool)}
              (\i. if i = j then (b:num->X->W) j y else ring_0 w)` THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM];
            MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
            COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO]]]];
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg x k. sg IN group_carrier(galois_group(r,w) (u:A->W)) /\
             x IN N /\ k < CARD N
             ==> (cf:X->num->W) ((act:(W->W)->X->X) sg x) k = sg(cf x k)`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
      check (fun th -> concl th =
        `(sg:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`)) THEN
    SUBGOAL_THEN `IMAGE ((act:(W->W)->X->X) sg) N = N` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y. y IN N ==> (act:(W->W)->X->X) sg y IN N) /\
      (!z. z IN N ==> ?y. y IN N /\ (act:(W->W)->X->X) sg y = z) /\
      (!y y'. y IN N /\ y' IN N /\
              (act:(W->W)->X->X) sg y = act sg y' ==> y = y')`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`N:X->bool`; `(act:(W->W)->X->X) sg`]
        SURJECTIVE_IFF_INJECTIVE) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      UNDISCH_TAC `IMAGE ((act:(W->W)->X->X) sg) N = N` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`w:W ring`; `b:num->X->W`; `CARD(N:X->bool)`; `N:X->bool`;
      `\k. (cf:X->num->W) ((act:(W->W)->X->X) sg x) k`;
      `\k. (sg:W->W)((cf:X->num->W) x k)`]
      FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `w:W ring` THEN ASM_SIMP_TAC[]];
        ALL_TAC];
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `z:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:X` o check (fun th ->
      is_forall(concl th) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:X` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(sg:W->W)(ring_sum w {i | i < CARD(N:X->bool)}
                 (\i. ring_mul w ((cf:X->num->W) x i)
                                 ((b:num->X->W) i y)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `((act:(W->W)->X->X) sg x = act sg y) <=> (x:X) = y`
      SUBST1_TAC THENL
       [EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
        DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `(act:(W->W)->X->X) sg`)) (concl th) &&
          (let c = snd(strip_forall(concl th)) in
           is_imp c && is_eq(rand c)))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
                    (ASSUME `ring_homomorphism(w:W ring,w) sg`);
                  MATCH_MP RING_HOMOMORPHISM_1
                    (ASSUME `ring_homomorphism(w:W ring,w) sg`)];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(w:W ring,w) sg`)) o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(w:W ring,w) sg`)] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "beq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:num->X->W`; `cf:X->num->W`] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `f:X->W`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:X->W` o check (fun th ->
    is_forall(concl th) &&
    let c = snd(dest_forall(concl th)) in
    is_imp c && is_exists(rand c) &&
    (try rand(lhand c) = `L:(X->W)->bool` with Failure _ -> false))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span"))) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(c:num->A) i` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`w:W ring`; `b:num->X->W`; `CARD(N:X->bool)`; `N:X->bool`;
    `\k. ring_sum w N
           (\x. ring_mul w ((cf:X->num->W) x k) ((f:X->W) x))`;
    `\k. (u:A->W)((c:num->A) k)`] FUNCTIONS_INDEPENDENT_COEFFICIENTS_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[RING_SUM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `y:X` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(f:X->W) y` THEN CONJ_TAC THENL
       [USE_THEN "E" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        USE_THEN "span" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The conductor of an order. Some d != 0 of r has: every equivariant        *)
(* function whose values are all u(d) times an integral element lies in L.   *)
(* (The greatest order, all equivariant functions with integral values, is   *)
(* carried into L by u(d).) Proof: with the dual functions cf of the basis   *)
(* b, f = sum_k (sum_x cf x k * f x) b_k; a multiple u(d) cf(.,k) of each    *)
(* dual function lies in L (EQUIVARIANT_FUNCTIONS_SUBRING_MULTIPLE_FAMILY),  *)
(* so for f = u(d) z the coefficient sum_x (u(d) cf x k) * z x is a sum of   *)
(* integral elements over the Galois set N, equivariant, hence in u(r)       *)
(* (RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE). This is Cramer's rule for the   *)
(* form sum_x f x * g x on L, written with the dual basis: no determinant    *)
(* and no completion.                                                        *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_ORDER_CONDUCTOR = prove
 (`!r w (u:A->W) (act:(W->W)->X->X) N L.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!sg. sg IN group_carrier(galois_group(r,w) u) ==> sg y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE N /\
        (!sg. sg IN group_carrier(galois_group(r,w) u)
              ==> IMAGE (act sg) N = N) /\
        L subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN L) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) L)
                       (\a. RESTRICTION N (\x. u a)) /\
        (!f sg x. f IN L /\ sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N
                  ==> f(act sg x) = sg(f x)) /\
        (!x y. x IN N /\ y IN N /\ (!f. f IN L ==> f x = f y) ==> x = y)
        ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                !f. (!sg x. sg IN group_carrier(galois_group(r,w) u) /\
                            x IN N
                            ==> f(act sg x) = sg(f x)) /\
                    (!x. x IN N
                         ==> ?z. integral_element (r,w) u z /\
                                 f x = ring_mul w (u d) z)
                    ==> RESTRICTION N f IN L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP FUNCTION_ORDER_DUAL_BASIS_EQUIVARIANT th) THEN
    STRIP_ASSUME_TAC th) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->X->W` (X_CHOOSE_THEN `cf:X->num->W`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:W ring`; `u:A->W`; `act:(W->W)->X->X`; `N:X->bool`;
    `L:(X->W)->bool`; `\i x. (cf:X->num->W) x i`; `CARD(N:X->bool)`]
   EQUIVARIANT_FUNCTIONS_SUBRING_MULTIPLE_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let c = snd(strip_forall(concl th)) in
     is_imp c && is_eq(rand c) && is_var(lhs(rand c))))) THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:X->W` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "feq") (LABEL_TAC "fint")) THEN
  SUBGOAL_THEN `(u:A->W) d IN ring_carrier w` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN N ==> (f:X->W) x IN ring_carrier w` ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    USE_THEN "fint" (MP_TAC o SPEC `x:X`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:W`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < CARD N
        ==> ring_sum w N
              (\x. ring_mul w ((cf:X->num->W) x k) ((f:X->W) x)) IN
            IMAGE (u:A->W) (ring_carrier r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE THEN
    EXISTS_TAC `act:(W->W)->X->X` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      USE_THEN "fint" (MP_TAC o SPEC `x:X`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:W`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
      SUBGOAL_THEN
       `ring_mul w ((cf:X->num->W) x k) (ring_mul w ((u:A->W) d) z) =
        ring_mul w (ring_mul w (u d) (cf x k)) z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(GEN_ALL(RING_RULE
         `ring_mul (w:W ring) c (ring_mul w a z) =
          ring_mul w (ring_mul w a c) z`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `w:W ring`; `u:A->W`; `N:X->bool`; `L:(X->W)->bool`;
        `RESTRICTION N
          (\x. ring_mul w ((u:A->W) d) ((cf:X->num->W) x k))`; `x:X`]
       FUNCTION_ALGEBRA_VALUES_INTEGRAL) THEN
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`sg:W->W`; `x:X`] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w:W ring,w) sg`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !k. k < CARD N
            ==> a k IN ring_carrier r /\
                ring_sum w N
                  (\x. ring_mul w ((cf:X->num->W) x k) ((f:X->W) x)) =
                (u:A->W) (a k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:W ring`; `u:A->W`; `N:X->bool`; `L:(X->W)->bool`;
    `CARD(N:X->bool)`; `b:num->X->W`; `RESTRICTION N (f:X->W)`; `a:num->A`]
   FUNCTION_SPAN_IN_SUBRING) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
  X_GEN_TAC `y:X` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {k | k < CARD N}
      (\k. ring_mul w
             (ring_sum w N
                (\x. ring_mul w ((cf:X->num->W) x k) ((f:X->W) x)))
             ((b:num->X->W) k y))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The closure lemma. An equivariant function that is, for every c != 0 of   *)
(* r, congruent modulo u(c) to an element of the order with an integral      *)
(* error lies in the order: an order is closed in the topology of the        *)
(* nonzero ideals of r. (One congruence, modulo the conductor, is used.)     *)
(* The equivariance of f is an antecedent and cannot be dropped: over a      *)
(* FIELD r every integral error is a multiple of every c != 0, and for       *)
(* r = Q, w = Q(i), N one point with the trivial action, L = u(r), the       *)
(* function f = i satisfies the congruences (i = 0 + c (i/c)) and is not in  *)
(* L. In the criterion below the functions are equivariant by the            *)
(* antecedents on the generators.                                            *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_ORDER_CLOSED = prove
 (`!r w (u:A->W) (act:(W->W)->X->X) N L f.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!sg. sg IN group_carrier(galois_group(r,w) u) ==> sg y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE N /\
        (!sg. sg IN group_carrier(galois_group(r,w) u)
              ==> IMAGE (act sg) N = N) /\
        L subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN L) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) L)
                       (\a. RESTRICTION N (\x. u a)) /\
        (!f sg x. f IN L /\ sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N
                  ==> f(act sg x) = sg(f x)) /\
        (!x y. x IN N /\ y IN N /\ (!f. f IN L ==> f x = f y) ==> x = y) /\
        (!x. x IN N ==> f x IN ring_carrier w) /\
        (!sg x. sg IN group_carrier(galois_group(r,w) u) /\ x IN N
                ==> f(act sg x) = sg(f x)) /\
        (!c. c IN ring_carrier r /\ ~(c = ring_0 r)
             ==> ?h. h IN L /\
                     !x. x IN N
                         ==> ?z. integral_element (r,w) u z /\
                                 ring_sub w (f x) (h x) =
                                 ring_mul w (u c) z)
        ==> RESTRICTION N f IN L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:W ring`; `u:A->W`; `act:(W->W)->X->X`; `N:X->bool`;
    `L:(X->W)->bool`] FUNCTION_ORDER_CONDUCTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cond")))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let c = snd(strip_forall(concl th)) in
     is_imp c && is_eq(rand c) && is_var(lhs(rand c))))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:X->W`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "app"))) THEN
  SUBGOAL_THEN `!x. x IN N ==> (h:X->W) x IN ring_carrier w` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:X->W) IN L` THEN
    UNDISCH_TAC `L subring_of product_ring N (\x:X. (w:W ring))` THEN
    REWRITE_TAC[subring_of; SUBSET; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION N (\x. ring_sub w ((f:X->W) x) ((h:X->W) x)) IN L`
  ASSUME_TAC THENL
   [REMOVE_THEN "cond" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "app" ACCEPT_TAC] THEN
    MAP_EVERY X_GEN_TAC [`sg:W->W`; `x:X`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(w:W ring,w) sg`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION N (f:X->W) =
    ring_add (product_ring N (\x:X. (w:W ring))) h
      (RESTRICTION N (\x. ring_sub w (f x) ((h:X->W) x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(GEN_ALL(RING_RULE
     `ring_add (w:W ring) c (ring_sub w a c) = a`)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The closure lemma in two variables. L an order on N, L2 an order on N2,   *)
(* f : N -> N2 -> w equivariant for the two actions: if for every c != 0 of  *)
(* r some finite sum of products g1 t x * g2 t y (g1 t in L, g2 t in L2) is  *)
(* congruent to f x y modulo u(c) with integral errors, then f itself is     *)
(* such a sum, f x y = sum_k b_k x * G_k y, over the basis b of L. (The      *)
(* tensor product of two orders is closed.) Proof: G_k y is the k-th         *)
(* coefficient sum_x cf x k * f x y of f(.,y); it is equivariant in y, and   *)
(* an approximation of f modulo c d (d the multiplier of the dual functions) *)
(* gives one of G_k modulo c: the closure lemma for L2.                      *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_ORDER_TENSOR_CLOSED = prove
 (`!r w (u:A->W) (act:(W->W)->X->X) N L (act2:(W->W)->Y->Y) N2 L2
    (f:X->Y->W).
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!sg. sg IN group_carrier(galois_group(r,w) u) ==> sg y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE N /\
        (!sg. sg IN group_carrier(galois_group(r,w) u)
              ==> IMAGE (act sg) N = N) /\
        L subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN L) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) L)
                       (\a. RESTRICTION N (\x. u a)) /\
        (!h sg x. h IN L /\ sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N
                  ==> h(act sg x) = sg(h x)) /\
        (!x y. x IN N /\ y IN N /\ (!h. h IN L ==> h x = h y) ==> x = y) /\
        FINITE N2 /\
        (!sg. sg IN group_carrier(galois_group(r,w) u)
              ==> IMAGE (act2 sg) N2 = N2) /\
        L2 subring_of product_ring N2 (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N2 (\x. u a) IN L2) /\
        finite_algebra (r,subring_generated (product_ring N2 (\x. w)) L2)
                       (\a. RESTRICTION N2 (\x. u a)) /\
        (!h sg x. h IN L2 /\ sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N2
                  ==> h(act2 sg x) = sg(h x)) /\
        (!x y. x IN N2 /\ y IN N2 /\ (!h. h IN L2 ==> h x = h y)
               ==> x = y) /\
        (!x y. x IN N /\ y IN N2 ==> f x y IN ring_carrier w) /\
        (!sg x y. sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N /\ y IN N2
                  ==> f (act sg x) (act2 sg y) = sg(f x y)) /\
        (!c. c IN ring_carrier r /\ ~(c = ring_0 r)
             ==> ?(ix:J->bool) g1 g2.
                   FINITE ix /\
                   (!t. t IN ix ==> g1 t IN L /\ g2 t IN L2) /\
                   !x y. x IN N /\ y IN N2
                         ==> ?z. integral_element (r,w) u z /\
                                 ring_sub w (f x y)
                                   (ring_sum w ix
                                     (\t. ring_mul w (g1 t x) (g2 t y))) =
                                 ring_mul w (u c) z)
        ==> ?(ix:num->bool) g1 g2.
              FINITE ix /\
              (!t. t IN ix ==> g1 t IN L /\ g2 t IN L2) /\
              !x y. x IN N /\ y IN N2
                    ==> f x y =
                        ring_sum w ix (\t. ring_mul w (g1 t x) (g2 t y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "apx" o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "integral_element")) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!e:Y->W.
        (!y. y IN N2 ==> e y IN ring_carrier w) /\
        (!sg y. sg IN group_carrier(galois_group(r,w) (u:A->W)) /\ y IN N2
                ==> e((act2:(W->W)->Y->Y) sg y) = sg(e y)) /\
        (!c. c IN ring_carrier r /\ ~(c = ring_0 r)
             ==> ?h. h IN L2 /\
                     !y. y IN N2
                         ==> ?z. integral_element (r,w) u z /\
                                 ring_sub w (e y) (h y) =
                                 ring_mul w (u c) z)
        ==> RESTRICTION N2 e IN L2`
  (LABEL_TAC "cl2") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FUNCTION_ORDER_CLOSED THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `w:W ring`; `u:A->W`; `act2:(W->W)->Y->Y`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:W ring`; `u:A->W`; `act:(W->W)->X->X`; `N:X->bool`;
    `L:(X->W)->bool`] FUNCTION_ORDER_DUAL_BASIS_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->X->W` (X_CHOOSE_THEN `cf:X->num->W`
   (fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "bL" (el 0 ths) THEN LABEL_TAC "cfw" (el 1 ths) THEN
      LABEL_TAC "cfeq" (el 4 ths) THEN LABEL_TAC "cfint" (el 5 ths) THEN
      LABEL_TAC "E" (el 6 ths)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:W ring`; `u:A->W`; `act:(W->W)->X->X`; `N:X->bool`;
    `L:(X->W)->bool`; `\i x. (cf:X->num->W) x i`; `CARD(N:X->bool)`]
   EQUIVARIANT_FUNCTIONS_SUBRING_MULTIPLE_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC PID_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let c = snd(strip_forall(concl th)) in
     is_imp c && is_eq(rand c) && is_var(lhs(rand c)))))) THEN
  SUBGOAL_THEN
   `(!h x. h IN L /\ x IN N ==> (h:X->W) x IN ring_carrier w) /\
    (!h y. h IN L2 /\ y IN N2 ==> (h:Y->W) y IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `L subring_of product_ring N (\x:X. (w:W ring))` THEN
    UNDISCH_TAC `L2 subring_of product_ring N2 (\x:Y. (w:W ring))` THEN
    REWRITE_TAC[subring_of; SUBSET; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->W) d IN ring_carrier w` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x k. x IN N /\ k < CARD N
          ==> integral_element (r,w) (u:A->W)
                (ring_mul w (u d) ((cf:X->num->W) x k))`
  (LABEL_TAC "dint") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `w:W ring`; `u:A->W`; `N:X->bool`; `L:(X->W)->bool`;
      `RESTRICTION N (\x. ring_mul w ((u:A->W) d) ((cf:X->num->W) x k))`;
      `x:X`] FUNCTION_ALGEBRA_VALUES_INTEGRAL) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < CARD N
        ==> RESTRICTION N2
             (\y. ring_sum w N
                    (\x. ring_mul w ((cf:X->num->W) x k) ((f:X->Y->W) x y)))
            IN L2`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REMOVE_THEN "cl2" MATCH_MP_TAC THEN REWRITE_TAC[RING_SUM] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`sg:W->W`; `y:Y`] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      SUBGOAL_THEN `IMAGE ((act:(W->W)->X->X) sg) N = N` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN N ==> (act:(W->W)->X->X) sg x IN N`
      ASSUME_TAC THENL
       [UNDISCH_TAC `IMAGE ((act:(W->W)->X->X) sg) N = N` THEN SET_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w (IMAGE ((act:(W->W)->X->X) sg) N)
          (\x. ring_mul w ((cf:X->num->W) x k)
                          ((f:X->Y->W) x ((act2:(W->W)->Y->Y) sg y)))` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`N:X->bool`; `(act:(W->W)->X->X) sg`]
          SURJECTIVE_IFF_INJECTIVE) THEN
        ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `IMAGE ((act:(W->W)->X->X) sg) N = N` THEN SET_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
         (MATCH_MP RING_HOMOMORPHISM_SUM
           (ASSUME `ring_homomorphism(w:W ring,w) sg`)) o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w:W ring,w) sg`)];
      ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:A->W) c IN ring_carrier w` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "apx" (MP_TAC o SPEC `ring_mul r c (d:A)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   PID_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ix:J->bool` (X_CHOOSE_THEN `g1:J->X->W`
     (X_CHOOSE_THEN `g2:J->Y->W` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "err")))))) THEN
    SUBGOAL_THEN
     `(!t x. t IN ix /\ x IN N ==> (g1:J->X->W) t x IN ring_carrier w) /\
      (!t y. t IN ix /\ y IN N2 ==> (g2:J->Y->W) t y IN ring_carrier w)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a. !t. t IN ix
              ==> a t IN ring_carrier r /\
                  ring_sum w N
                    (\x. ring_mul w ((cf:X->num->W) x k)
                                    ((g1:J->X->W) t x)) =
                  (u:A->W) (a t)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `t:J` THEN DISCH_TAC THEN
      USE_THEN "cfint" (MP_TAC o SPECL [`k:num`; `(g1:J->X->W) t`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `RESTRICTION N2
       (\y. ring_sum w ix
             (\t. ring_mul w ((u:A->W) (a t)) ((g2:J->Y->W) t y)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `ix:J->bool` RING_SUM_FINITE_INDEX_NUMSEG) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:num->J`
        STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       [`r:A ring`; `w:W ring`; `u:A->W`; `N2:Y->bool`; `L2:(Y->W)->bool`;
        `n:num`; `\i:num. (g2:J->Y->W) ((e:num->J) i)`;
        `RESTRICTION N2
          (\y. ring_sum w ix
                (\t. ring_mul w ((u:A->W) (a t)) ((g2:J->Y->W) t y)))`;
        `\i:num. (a:J->A) ((e:num->J) i)`] FUNCTION_SPAN_IN_SUBRING) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; o_DEF];
      ALL_TAC] THEN
    X_GEN_TAC `y:Y` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `?zf. !x. x IN N
               ==> integral_element (r,w) (u:A->W) (zf x) /\
                   ring_sub w ((f:X->Y->W) x y)
                     (ring_sum w ix
                       (\t. ring_mul w ((g1:J->X->W) t x)
                                       ((g2:J->Y->W) t y))) =
                   ring_mul w (u (ring_mul r c d)) (zf x)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      USE_THEN "err" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN N ==> (zf:X->W) x IN ring_carrier w`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_sum w N
       (\x. ring_mul w (ring_mul w ((u:A->W) d) ((cf:X->num->W) x k))
                       ((zf:X->W) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_CLOSED THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          REWRITE_TAC[SYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
        MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[RING_0];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_ADD THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum w ix (\t. ring_mul w ((u:A->W) (a t)) ((g2:J->Y->W) t y)) =
      ring_sum w N
        (\x. ring_mul w ((cf:X->num->W) x k)
               (ring_sum w ix
                 (\t. ring_mul w ((g1:J->X->W) t x) (g2 t y))))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w ix
         (\t. ring_sum w N
               (\x. ring_mul w
                     (ring_mul w ((cf:X->num->W) x k) ((g1:J->X->W) t x))
                     ((g2:J->Y->W) t y)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:J` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:J` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (w:W ring) (ring_mul w p q) s =
        ring_mul w p (ring_mul w q s)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_SUM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul w ((cf:X->num->W) x k)
        (ring_sub w ((f:X->Y->W) x y)
           (ring_sum w ix
             (\t. ring_mul w ((g1:J->X->W) t x) ((g2:J->Y->W) t y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_sub (w:W ring) (ring_mul w p a) (ring_mul w p t) =
        ring_mul w p (ring_sub w a t)`)) THEN
      ASM_SIMP_TAC[RING_SUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
    MATCH_MP_TAC(GEN_ALL(RING_RULE
     `ring_mul (w:W ring) p (ring_mul w (ring_mul w q s) e) =
      ring_mul w q (ring_mul w (ring_mul w s p) e)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`{k:num | k < CARD(N:X->bool)}`; `b:num->X->W`;
    `\k. RESTRICTION N2
          (\y. ring_sum w N
                 (\x. ring_mul w ((cf:X->num->W) x k)
                                 ((f:X->Y->W) x y)))`] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:X`; `y:Y`] THEN STRIP_TAC THEN
  USE_THEN "E" (MP_TAC o ISPECL [`\x':X. (f:X->Y->W) x' y`; `x:X`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Orders from generators: finitely many functions on N with integral        *)
(* values, equivariant and separating points, generate with the constants    *)
(* an order (the clauses of HOPF_ORDER_GENERATORS that do not name the       *)
(* group law, with the proof given there).                                   *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_ORDER_GENERATORS = prove
 (`!r w (u:A->W) (act:(W->W)->X->X) N (Sg:(X->W)->bool).
        ring_homomorphism(r,w) u /\ FINITE N /\
        (!sg x. sg IN group_carrier(galois_group(r,w) u) /\ x IN N
                ==> act sg x IN N) /\
        FINITE Sg /\
        Sg SUBSET ring_carrier(product_ring N (\x. w)) /\
        (!h x. h IN Sg /\ x IN N ==> integral_element (r,w) u (h x)) /\
        (!h sg x. h IN Sg /\ sg IN group_carrier(galois_group(r,w) u) /\
                  x IN N
                  ==> h(act sg x) = sg(h x)) /\
        (!x y. x IN N /\ y IN N /\ (!h. h IN Sg ==> h x = h y) ==> x = y)
        ==> ring_carrier(subring_generated (product_ring N (\x. w))
              (Sg UNION IMAGE (\a. RESTRICTION N (\x. u a))
                              (ring_carrier r)))
            subring_of product_ring N (\x. w) /\
            (!a. a IN ring_carrier r
                 ==> RESTRICTION N (\x. u a) IN
                     ring_carrier(subring_generated (product_ring N (\x. w))
                       (Sg UNION IMAGE (\a. RESTRICTION N (\x. u a))
                                       (ring_carrier r)))) /\
            finite_algebra
             (r,subring_generated (product_ring N (\x. w))
                 (ring_carrier(subring_generated (product_ring N (\x. w))
                   (Sg UNION IMAGE (\a. RESTRICTION N (\x. u a))
                                   (ring_carrier r)))))
             (\a. RESTRICTION N (\x. u a)) /\
            (!f sg x.
                f IN ring_carrier(subring_generated (product_ring N (\x. w))
                       (Sg UNION IMAGE (\a. RESTRICTION N (\x. u a))
                                       (ring_carrier r))) /\
                sg IN group_carrier(galois_group(r,w) u) /\ x IN N
                ==> f(act sg x) = sg(f x)) /\
            (!x y. x IN N /\ y IN N /\
                   (!f. f IN ring_carrier(subring_generated
                               (product_ring N (\x. w))
                               (Sg UNION IMAGE (\a. RESTRICTION N (\x. u a))
                                               (ring_carrier r)))
                        ==> f x = f y)
                   ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sep" o
    ONCE_REWRITE_RULE[TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`] o
    check (fun th ->
      is_forall(concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && is_eq(rand c) && is_var(lhs(rand c))))) THEN
  ABBREV_TAC `P = product_ring (N:X->bool) (\x. (w:W ring))` THEN
  ABBREV_TAC `cst = \a:A. RESTRICTION (N:X->bool) (\x. (u:A->W) a)` THEN
  ABBREV_TAC
   `gset = (Sg:(X->W)->bool) UNION IMAGE (cst:A->X->W) (ring_carrier r)` THEN
  ABBREV_TAC `bcar = ring_carrier(subring_generated (P:(X->W) ring) gset)` THEN
  SUBGOAL_THEN
   `(!h x. h IN ring_carrier(P:(X->W) ring) /\ x IN N
           ==> h x IN ring_carrier w) /\
    (!(h:X->W) h' x. x IN N
                     ==> ring_add P h h' x = ring_add w (h x) (h' x)) /\
    (!(h:X->W) h' x. x IN N
                     ==> ring_mul P h h' x = ring_mul w (h x) (h' x)) /\
    (!(h:X->W) x. x IN N ==> ring_neg P h x = ring_neg w (h x)) /\
    (!x:X. x IN N ==> ring_0 P x = ring_0 w) /\
    (!x:X. x IN N ==> ring_1 P x = ring_1 w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[PRODUCT_RING; RESTRICTION; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,P:(X->W) ring) cst` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "cst"] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. RESTRICTION N (\x:X. (u:A->W) a) = cst a`
  ASSUME_TAC THENL [EXPAND_TAC "cst" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x. x IN N ==> (cst:A->X->W) a x = u a) /\
    (!a. a IN ring_carrier r ==> cst a IN ring_carrier(P:(X->W) ring)) /\
    gset SUBSET ring_carrier P`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p1 /\ p2 /\ (p2 ==> p3) ==> p1 /\ p2 /\ p3`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "cst" THEN SIMP_TAC[RESTRICTION];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> concl th =
                         `ring_homomorphism(r:A ring,P:(X->W) ring) cst`)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN EXPAND_TAC "gset" THEN REWRITE_TAC[UNION_SUBSET] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN bcar ==> h IN ring_carrier(P:(X->W) ring)) /\
    (!h. h IN gset ==> h IN bcar)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "bcar" THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
      X_GEN_TAC `h:X->W` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN Sg ==> (h:X->W) IN bcar) /\
    (!a. a IN ring_carrier r ==> (cst:A->X->W) a IN bcar)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "gset" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier(galois_group(r:A ring,w:W ring) u)
         ==> ring_homomorphism(w,w) sg /\
             (!a. a IN ring_carrier r ==> sg((u:A->W) a) = u a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:W->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h sg x. h IN bcar /\
             sg IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
             x IN N
             ==> (h:X->W)((act:(W->W)->X->X) sg x) = sg(h x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN EXPAND_TAC "bcar" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `h:X->W` THEN EXPAND_TAC "gset" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sg:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_homomorphism(w:W ring,w)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      let hom t = MATCH_MP t th in
      ASM_SIMP_TAC[hom RING_HOMOMORPHISM_0; hom RING_HOMOMORPHISM_1;
                   hom RING_HOMOMORPHISM_NEG; hom RING_HOMOMORPHISM_ADD;
                   hom RING_HOMOMORPHISM_MUL]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "bcar" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
    EXPAND_TAC "bcar" THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    EXPAND_TAC "gset" THEN
    MATCH_MP_TAC FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:X->W` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["P"; "cst"] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_PRODUCT_RING_POINTWISE THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    REMOVE_THEN "sep" (MP_TAC o SPECL [`x:X`; `y:X`]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:X->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:X->W` o check (fun th ->
      is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
      can (find_term ((=) `bcar:(X->W)->bool`)) (concl th) &&
      is_eq(rand(snd(strip_forall(concl th)))))) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Congruences are inherited from generators. v a subring of w, j an ideal   *)
(* of v, H a set of points of N: if every generator has its values on H in v *)
(* and h x - h y in j for x, y in H, the same holds for every element of the *)
(* generated ring of functions (the functions with these two properties form *)
(* a subring).                                                               *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_ALGEBRA_GENERATORS_CONGRUENT = prove
 (`!(w:W ring) v j (N:X->bool) H (Sg:(X->W)->bool).
        v subring_of w /\ ring_ideal (subring_generated w v) j /\
        H SUBSET N /\
        (!h x. h IN Sg /\ x IN H ==> h x IN v) /\
        (!h x y. h IN Sg /\ x IN H /\ y IN H
                 ==> ring_sub w (h x) (h y) IN j)
        ==> !f x y. f IN ring_carrier(subring_generated
                           (product_ring N (\x. w)) Sg) /\
                    x IN H /\ y IN H
                    ==> f x IN v /\ ring_sub w (f x) (f y) IN j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:X. x IN H ==> x IN N` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:X->bool) SUBSET N` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN v ==> a IN ring_carrier w) /\
    ring_0 w IN v /\ ring_1 w IN v /\
    (!a. a IN v ==> ring_neg w a IN v) /\
    (!a b. a IN v /\ b IN v ==> ring_add w a b IN v) /\
    (!a b. a IN v /\ b IN v ==> ring_mul (w:W ring) a b IN v)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:W->bool) subring_of w` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN j ==> a IN v) /\ ring_0 w IN j /\
    (!a. a IN j ==> ring_neg w a IN j) /\
    (!a b. a IN j /\ b IN j ==> ring_add w a b IN j) /\
    (!a b. a IN v /\ b IN j ==> ring_mul (w:W ring) a b IN j)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_ideal (subring_generated w v) (j:W->bool)` THEN
    ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = product_ring (N:X->bool) (\x. (w:W ring))` THEN
  SUBGOAL_THEN
   `(!(h:X->W) h' x. x IN N
                     ==> ring_add P h h' x = ring_add w (h x) (h' x)) /\
    (!(h:X->W) h' x. x IN N
                     ==> ring_mul P h h' x = ring_mul w (h x) (h' x)) /\
    (!(h:X->W) x. x IN N ==> ring_neg P h x = ring_neg w (h x)) /\
    (!x:X. x IN N ==> ring_0 P x = ring_0 w) /\
    (!x:X. x IN N ==> ring_1 P x = ring_1 w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[PRODUCT_RING; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(subring_generated (P:(X->W) ring) Sg)
        ==> (!x. x IN H ==> (f:X->W) x IN v) /\
            (!x y. x IN H /\ y IN H ==> ring_sub w (f x) (f y) IN j)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:X->W` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1];
    X_GEN_TAC `f:X->W` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub w (ring_neg w ((f:X->W) x)) (ring_neg w (f y)) =
      ring_neg w (ring_sub w (f x) (f y))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_sub (w:W ring) (ring_neg w a) (ring_neg w b) =
        ring_neg w (ring_sub w a b)`)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f1:X->W`; `f2:X->W`] THEN STRIP_TAC THEN
  (CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THENL
   [SUBGOAL_THEN
     `ring_sub w (ring_add w ((f1:X->W) x) ((f2:X->W) x))
                 (ring_add w (f1 y) (f2 y)) =
      ring_add w (ring_sub w (f1 x) (f1 y)) (ring_sub w (f2 x) (f2 y))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_sub (w:W ring) (ring_add w a b) (ring_add w c d) =
        ring_add w (ring_sub w a c) (ring_sub w b d)`)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `ring_sub w (ring_mul w ((f1:X->W) x) ((f2:X->W) x))
                 (ring_mul w (f1 y) (f2 y)) =
      ring_add w (ring_mul w (f1 x) (ring_sub w (f2 x) (f2 y)))
                 (ring_mul w (f2 y) (ring_sub w (f1 x) (f1 y)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_sub (w:W ring) (ring_mul w a b) (ring_mul w c d) =
        ring_add w (ring_mul w a (ring_sub w b d))
                   (ring_mul w d (ring_sub w a c))`)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the ring of the criterion (generators Sg and the constants   *)
(* u(a), with u(r) inside v), and the counit clause: if the generators have  *)
(* their values on H in the ideal j, and H holds the unit of M, then         *)
(* f x - f 1 lies in j for every f of the generated ring and every x of H.   *)
(* With v a valuation ring of w, j its maximal ideal and H the kernel of a   *)
(* reduction map this is the clause "a point that reduces to the unit is     *)
(* congruent to the counit" for the order generated by coordinates with      *)
(* values in the maximal ideal. For Z/2 = mu_2 over Z_(2) it tells the two   *)
(* orders apart: x = t - 1 has its values in 2 Z_(2), the indicator of the   *)
(* point 1 has not.                                                          *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_GENERATORS_CONGRUENT = prove
 (`!r (w:W ring) (u:A->W) (M:V group) (Sg:(V->W)->bool) v j H.
        v subring_of w /\ ring_ideal (subring_generated w v) j /\
        IMAGE u (ring_carrier r) SUBSET v /\
        H SUBSET group_carrier M /\
        (!h x. h IN Sg /\ x IN H ==> h x IN v) /\
        (!h x y. h IN Sg /\ x IN H /\ y IN H
                 ==> ring_sub w (h x) (h y) IN j)
        ==> !f x y. f IN ring_carrier(subring_generated
                           (product_ring (group_carrier M) (\x. w))
                           (Sg UNION
                            IMAGE (\a. RESTRICTION (group_carrier M)
                                         (\x. u a))
                                  (ring_carrier r))) /\
                    x IN H /\ y IN H
                    ==> f x IN v /\ ring_sub w (f x) (f y) IN j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:V. x IN H ==> x IN group_carrier M) /\
    (!a:A. a IN ring_carrier r ==> (u:A->W) a IN v) /\
    (!a:W. a IN v ==> a IN ring_carrier w) /\
    ring_0 (w:W ring) IN j`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(H:V->bool) SUBSET group_carrier M` THEN SET_TAC[];
      UNDISCH_TAC `IMAGE (u:A->W) (ring_carrier r) SUBSET v` THEN SET_TAC[];
      UNDISCH_TAC `(v:W->bool) subring_of w` THEN
      REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  MATCH_MP_TAC FUNCTION_ALGEBRA_GENERATORS_CONGRUENT THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RESTRICTION; RING_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_hopf_order_adic_saved_interface;;
type_invention_error := mg_hopf_order_adic_saved_tie;;
