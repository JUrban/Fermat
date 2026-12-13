(* ========================================================================= *)
(* Lifting of points of group schemes killed by a prime p.                   *)
(*                                                                           *)
(* Let r be an integral domain that is complete for the ideal (t), t <> 0,   *)
(* with p = u t^ee for a unit u, and let s be a cocommutative Hopf algebra   *)
(* over r on which multiplication by p is trivial (the p-th convolution      *)
(* power of the identity is the unit point). For (p - 1) n > ee:             *)
(*  - two points s -> r that are congruent modulo t^n are equal              *)
(*    (HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME);                            *)
(*  - a linear functional on s that is multiplicative modulo t^(n + ee) is   *)
(*    congruent modulo t^n to exactly one point                              *)
(*    (HOPF_POINTS_LIFT_KILLED_BY_PRIME).                                    *)
(* This is the lifting lemma behind Fontaine's bound for the ramification of *)
(* finite flat group schemes killed by p (Invent. Math. 81 (1985), at level  *)
(* one), proved without smooth resolutions: the functionals s -> r form a    *)
(* commutative ring under convolution (cartier_ring of Algebra/hopf.ml), in  *)
(* which the points are p-torsion units; a functional that is a point modulo *)
(* t^(n + ee) has p-th power 1 + p z, and dividing it by the p-th root of    *)
(* 1 + p z close to 1 (Algebra/principal_unit_powers.ml) gives a p-th root   *)
(* of unity P close to it. P is multiplicative: in the convolution ring of   *)
(* s (x) s the functionals x (x) y |-> P(x y) and x (x) y |-> P(x) P(y) are  *)
(* p-th roots of unity, the transposes of P along the three Hopf algebra     *)
(* maps s (x) s -> s of the diagonal and the two axes of the product, and    *)
(* p-th roots of unity that are congruent modulo t^n are equal. No           *)
(* finiteness of s is used.                                                  *)
(*                                                                           *)
(* Both statements hold as well for a Hopf algebra s over a base ring r0 and *)
(* an r0-algebra r as above, for the points of s in r and the r0-linear maps *)
(* s -> r (HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME_ALGEBRA,                 *)
(* HOPF_POINTS_LIFT_KILLED_BY_PRIME_ALGEBRA): by base change to s (x) r.     *)
(*                                                                           *)
(* The file begins with general lemmas on filtered rings, tensor products of *)
(* algebras, Hopf algebra maps and base change. Then the Cartier ring is     *)
(* read as a ring of functionals: its operations at elements of s, equality  *)
(* by values, divisibility of products, the points as elements               *)
(* (CARTIER_RING_OPERATIONS_APPLY to CARTIER_RING_PRIME_POW_EQ_1; these nine *)
(* theorems have the names and statements that they have in                  *)
(* FLT/hopfrigidity.ml, where they stand on files that this one does         *)
(* not need), and its filtration by the divisibility of the values.          *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 40 theorems of this file are kept.  *)

let hopf_point_lifting_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Algebra/principal_unit_powers.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := true;;

let hopf_point_lifting_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two p-th roots of unity of a filtered ring that are congruent modulo      *)
(* fl n, (p - 1) n > ee, are equal: their quotient u v^(p - 1) is a p-th     *)
(* root of unity in 1 + fl n.                                                *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_PTH_ROOTS_OF_UNITY_EQ =
  let lemma1 = RING_RULE
   `ring_mul c v vq = ring_1 c
    ==> ring_sub c (ring_mul c u vq) (ring_1 c) =
        ring_mul c (ring_sub c u v) vq:C`
  and lemma2 = RING_RULE
   `ring_mul c v vq = ring_1 c /\ ring_mul c u vq = ring_1 c ==> u = (v:C)` in
  prove
 (`!(c:C ring) p ee (fl:num->C->bool) n u v.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN ring_carrier c /\
               ring_mul c (ring_of_num c p) x IN fl (m + ee) ==> x IN fl m) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        ee < (p - 1) * n /\
        u IN ring_carrier c /\ v IN ring_carrier c /\
        ring_sub c u v IN fl n /\
        ring_pow c u p = ring_1 c /\ ring_pow c v p = ring_1 c
        ==> u = v`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `vq:C = ring_pow c v (p - 1)` THEN
  SUBGOAL_THEN `(vq:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "vq" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c v vq:C = ring_1 c` ASSUME_TAC THENL
   [EXPAND_TAC "vq" THEN REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
    SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (vq:C) p = ring_1 c` ASSUME_TAC THENL
   [EXPAND_TAC "vq" THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[RING_POW_MUL] THEN
    REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] lemma2) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `ee:num`; `fl:num->C->bool`; `n:num`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_POW; RING_MUL_LID; RING_1] THEN
  MP_TAC lemma1 THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tensor products of algebras. Two ring homomorphisms out of s (x) t that   *)
(* are congruent modulo an ideal at every inl x and inr y are congruent      *)
(* everywhere: compose with the quotient map.                                *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_HOMOMORPHISMS_CONGRUENT = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (w:D ring) h k f g j.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) f /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) g /\
        ring_ideal w j /\
        (!x. x IN ring_carrier s
             ==> ring_sub w (f(tensor_ring_inl (r,s,t) (h,k) x))
                            (g(tensor_ring_inl (r,s,t) (h,k) x)) IN j) /\
        (!y. y IN ring_carrier t
             ==> ring_sub w (f(tensor_ring_inr (r,s,t) (h,k) y))
                            (g(tensor_ring_inr (r,s,t) (h,k) y)) IN j)
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
                ==> ring_sub w (f z) (g z) IN j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
         ==> (f:((B#C->A)->bool)->D) z IN ring_carrier w /\
             (g:((B#C->A)->bool)->D) z IN ring_carrier w) /\
    (!x. x IN ring_carrier s
         ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) x IN
             ring_carrier(tensor_ring (r,s,t) (h,k))) /\
    (!y. y IN ring_carrier t
         ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) y IN
             ring_carrier(tensor_ring (r,s,t) (h,k)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
      RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
      RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `quotient_ring (w:D ring) j`;
    `h:A->B`; `k:A->C`;
    `ring_coset (w:D ring) j o (f:((B#C->A)->bool)->D)`;
    `ring_coset (w:D ring) j o (g:((B#C->A)->bool)->D)`]
    RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_SIMP_TAC[o_THM; RING_COSET_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `w:D ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]);;

(* ------------------------------------------------------------------------- *)
(* A functional u0 on s that is multiplicative modulo q carries the lift     *)
(* [f,g] of two algebra maps into s to the lift of the two composites,       *)
(* modulo q: both sides are linear on the tensor product, and at x (x) y     *)
(* they are u0(f x g y) and u0(f x) u0(g y).                                 *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_LIFT_DUAL_DIVIDES = prove
 (`!(r:A ring) (s:B ring) (s1:C ring) (s2:D ring) h h1 h2 q u0 f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,s1) h1 /\
        ring_homomorphism(r,s2) h2 /\ q IN ring_carrier r /\
        u0 IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_divides r q
                     (ring_sub r (u0(ring_mul s x y))
                                 (ring_mul r (u0 x) (u0 y)))) /\
        algebra_homomorphism (r,s1,s) (h1,h) f /\
        algebra_homomorphism (r,s2,s) (h2,h) g
        ==> !z. z IN ring_carrier(tensor_ring (r,s1,s2) (h1,h2))
                ==> ring_divides r q
                     (ring_sub r
                       (u0(tensor_ring_lift (r,s1,s2,s) (h1,h2,h) (f,g) z))
                       (tensor_ring_lift (r,s1,s2,r) (h1,h2,(\x. x))
                         (dual_module_map (algebra_module (r,s1) h1) f u0,
                          dual_module_map (algebra_module (r,s2) h2) g u0)
                         z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s1:C ring`; `s2:D ring`; `h1:A->C`; `h2:A->D`]
    RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s1:C ring`; `s2:D ring`; `s:B ring`;
                 `h1:A->C`; `h2:A->D`; `h:A->B`; `f:C->B`; `g:D->B`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s1:C ring`; `s2:D ring`; `h1:A->C`; `h2:A->D`]
    TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s1:C ring`; `s2:D ring`; `h1:A->C`; `h2:A->D`]
    TENSOR_RING_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s1:C ring`; `s2:D ring`; `h1:A->C`; `h2:A->D`]
    DUAL_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s1 ==> (f:C->B) x IN ring_carrier s) /\
    (!y. y IN ring_carrier s2 ==> (g:D->B) y IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dual_module_map (algebra_module (r:A ring,s1:C ring) h1) (f:C->B) u0 IN
    group_carrier(FST(dual_module r (algebra_module (r,s1) h1))) /\
    dual_module_map (algebra_module (r:A ring,s2:D ring) h2) (g:D->B) u0 IN
    group_carrier(FST(dual_module r (algebra_module (r,s2) h2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s1:C ring`; `s:B ring`; `h1:A->C`;
                     `h:A->B`; `f:C->B`]
        DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM);
      MP_TAC(ISPECL [`r:A ring`; `s2:D ring`; `s:B ring`; `h2:A->D`;
                     `h:A->B`; `g:D->B`]
        DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s1:C ring`; `s2:D ring`; `h1:A->C`; `h2:A->D`;
    `dual_module_map (algebra_module (r:A ring,s1:C ring) h1) (f:C->B) u0`;
    `dual_module_map (algebra_module (r:A ring,s2:D ring) h2) (g:D->B) u0`]
    TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dual_module_map
      (algebra_module (r:A ring,tensor_ring (r,s1:C ring,s2:D ring) (h1,h2))
                      (tensor_ring_inl (r,s1,s2) (h1,h2) o h1))
      (tensor_ring_lift (r,s1,s2,s:B ring) (h1,h2,h) (f,g)) (u0:B->A) IN
    group_carrier(FST(dual_module r
      (tensor_module r (algebra_module (r,s1) h1,algebra_module (r,s2) h2))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `tensor_ring (r:A ring,s1:C ring,s2:D ring) (h1,h2)`;
      `s:B ring`;
      `tensor_ring_inl (r:A ring,s1:C ring,s2:D ring) (h1,h2) o (h1:A->C)`;
      `h:A->B`;
      `tensor_ring_lift (r:A ring,s1:C ring,s2:D ring,s:B ring) (h1,h2,h)
         (f,g)`] DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
            (algebra_module (r:A ring,s1:C ring) h1,
             algebra_module (r,s2:D ring) h2)))
        ==> dual_module_map
              (algebra_module (r,tensor_ring (r,s1,s2) (h1,h2))
                              (tensor_ring_inl (r,s1,s2) (h1,h2) o h1))
              (tensor_ring_lift (r,s1,s2,s:B ring) (h1,h2,h) (f,g))
              (u0:B->A) z =
            u0(tensor_ring_lift (r,s1,s2,s) (h1,h2,h) (f,g) z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 RESTRICTION];
    ALL_TAC] THEN
  ABBREV_TAC
   `fa = dual_module_map
          (algebra_module (r:A ring,tensor_ring (r,s1:C ring,s2:D ring)
                                      (h1,h2))
                          (tensor_ring_inl (r,s1,s2) (h1,h2) o h1))
          (tensor_ring_lift (r,s1,s2,s:B ring) (h1,h2,h) (f,g)) (u0:B->A)` THEN
  ABBREV_TAC
   `fb = tensor_ring_lift (r:A ring,s1:C ring,s2:D ring,r) (h1,h2,(\x. x))
          (dual_module_map (algebra_module (r,s1) h1) (f:C->B) (u0:B->A),
           dual_module_map (algebra_module (r,s2) h2) (g:D->B) u0)` THEN
  ABBREV_TAC
   `tm = tensor_module r (algebra_module (r:A ring,s1:C ring) h1,
                          algebra_module (r,s2:D ring) h2)` THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tm:((C#D->A)->bool)group#
                                 (A->((C#D->A)->bool)->(C#D->A)->bool)))
        ==> group_div (FST(dual_module r tm))
              (fa:((C#D->A)->bool)->A) fb z =
            ring_sub r (fa z) (fb z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `tm:((C#D->A)->bool)group#(A->((C#D->A)->bool)->(C#D->A)->bool)`;
      `fa:((C#D->A)->bool)->A`; `fb:((C#D->A)->bool)->A`;
      `z:(C#D->A)->bool`] DUAL_MODULE_APPLY_DIV) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "tm" THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s1:C ring) h1`;
    `algebra_module (r:A ring,s2:D ring) h2`; `ring_module (r:A ring)`;
    `group_div (FST(dual_module r
       (tm:((C#D->A)->bool)group#(A->((C#D->A)->bool)->(C#D->A)->bool))))
       (fa:((C#D->A)->bool)->A) fb`;
    `{w:A | ring_divides r q w}`]
    MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `q:A`] IDEAL_GENERATED_SING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
      MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN CONJ_TAC THENL
       [EXPAND_TAC "tm" THEN REWRITE_TAC[MODULE_TENSOR_MODULE];
        MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:D`] THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                   RESTRICTION]];
    DISCH_THEN(fun th ->
      X_GEN_TAC `z:(C#D->A)->bool` THEN DISCH_TAC THEN
      MP_TAC(SPEC `z:(C#D->A)->bool` th)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lift [u0,id] of an r0-linear map u0: s -> r into an r0-algebra r is   *)
(* an r-linear functional on the base change s (x) r, with                   *)
(* x (x) y |-> u0(x) y. If u0 is unital and multiplicative modulo an ideal   *)
(* j of r, so is [u0,id]: modulo j it is the lift of the two algebra maps    *)
(* ring_coset o u0 and ring_coset into the quotient ring.                    *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_LIFT_LINEAR_BASE_CHANGE = prove
 (`!(r0:A ring) (s:B ring) (r:D ring) h u u0.
        ring_homomorphism(r0,s) h /\ ring_homomorphism(r0,r) u /\
        module_homomorphism r0
          (algebra_module (r0,s) h,algebra_module (r0,r) u) u0
        ==> tensor_ring_lift (r0,s,r,r) (h,u,u) (u0,(\x. x)) IN
            group_carrier(FST(dual_module r
              (algebra_module (r,tensor_ring (r0,s,r) (h,u))
                              (tensor_ring_inr (r0,s,r) (h,u))))) /\
            module_homomorphism r0
             (algebra_module (r0,tensor_ring (r0,s,r) (h,u))
                             (tensor_ring_inl (r0,s,r) (h,u) o h),
              algebra_module (r0,r) u)
             (tensor_ring_lift (r0,s,r,r) (h,u,u) (u0,(\x. x))) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier r
                   ==> tensor_ring_lift (r0,s,r,r) (h,u,u) (u0,(\x. x))
                         (module_tensor r0
                           (algebra_module (r0,s) h,algebra_module (r0,r) u)
                           x y) =
                       ring_mul r (u0 x) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r0
     (algebra_module (r0:A ring,s:B ring) (h:A->B),
      algebra_module (r0,r:D ring) (u:A->D),
      algebra_module (r0,r) u)
     (\x y. ring_mul r ((u0:B->D) x) y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r0:A ring`; `algebra_module (r0:A ring,s:B ring) h`;
      `algebra_module (r0:A ring,r:D ring) u`;
      `algebra_module (r0:A ring,r:D ring) u`;
      `algebra_module (r0:A ring,r:D ring) u`;
      `algebra_module (r0:A ring,r:D ring) u`;
      `u0:B->D`; `\x:D. x`; `ring_mul (r:D ring)`]
      MODULE_BILINEAR_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_BILINEAR_ALGEBRA_MODULE_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[tensor_ring_lift] THEN
  MP_TAC(ISPECL
   [`r0:A ring`; `algebra_module (r0:A ring,s:B ring) h`;
    `algebra_module (r0:A ring,r:D ring) u`;
    `algebra_module (r0:A ring,r:D ring) u`;
    `\x y. ring_mul r ((u0:B->D) x) y`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  MP_TAC(ISPECL
   [`r0:A ring`; `algebra_module (r0:A ring,s:B ring) h`;
    `algebra_module (r0:A ring,r:D ring) u`;
    `algebra_module (r0:A ring,r:D ring) u`;
    `\x y. ring_mul r ((u0:B->D) x) y`]
    TENSOR_LIFT_EXTENSIONAL) THEN
  ABBREV_TAC
   `ul = tensor_lift r0
          (algebra_module (r0:A ring,s:B ring) h,
           algebra_module (r0,r:D ring) u)
          (algebra_module (r0,r) u)
          (\x y. ring_mul r ((u0:B->D) x) y)` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_TENSOR_RING_ALGEBRA_MODULE] THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`]
    TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:D ring`;
    `algebra_module (r:D ring,tensor_ring (r0:A ring,s:B ring,r) (h,u))
                    (tensor_ring_inr (r0,s,r) (h,u))`;
    `ul:((B#D->A)->bool)->D`] IN_DUAL_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th ->
      let c,_ = strip_comb(concl th) in
      is_const c && fst(dest_const c) = "module_homomorphism" &&
      rand(concl th) = `ul:((B#D->A)->bool)->D`)) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:D`; `z:(B#D->A)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`z:(B#D->A)->bool`,`z:(B#D->A)->bool`) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (u0:B->D) x IN ring_carrier r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r0:A ring`; `algebra_module (r0:A ring,s:B ring) h`;
      `algebra_module (r0:A ring,r:D ring) u`; `u0:B->D`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tensor_ring_inr (r0:A ring,s:B ring,r:D ring) (h,u) a IN
    group_carrier(FST(tensor_module r0
      (algebra_module (r0,s) h,algebra_module (r0,r) u)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:D ring`; `tensor_ring (r0:A ring,s:B ring,r:D ring) (h,u)`;
      `tensor_ring_inr (r0:A ring,s:B ring,r:D ring) (h,u)`; `a:D`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r0
     (tensor_module r0 (algebra_module (r0,s) h,algebra_module (r0,r) u),
      tensor_module r0 (algebra_module (r0,s) h,algebra_module (r0,r) u))
     (tensor_ring_mul (r0:A ring,s:B ring,r:D ring) (h,u)
        (tensor_ring_inr (r0,s,r) (h,u) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`]
      MODULE_BILINEAR_TENSOR_RING_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN; MODULE_HOMOMORPHISM_GEN;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r0:A ring`; `algebra_module (r0:A ring,s:B ring) h`;
    `algebra_module (r0:A ring,r:D ring) u`;
    `algebra_module (r0:A ring,r:D ring) u`;
    `(ul:((B#D->A)->bool)->D) o
     tensor_ring_mul (r0:A ring,s:B ring,r:D ring) (h,u)
       (tensor_ring_inr (r0,s,r) (h,u) a)`;
    `(\y. ring_mul r (a:D) y) o (ul:((B#D->A)->bool)->D)`]
    MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `tensor_module r0 (algebra_module (r0:A ring,s:B ring) h,
                        algebra_module (r0,r:D ring) u)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `algebra_module (r0:A ring,r:D ring) u` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ALGEBRA_MUL];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:D`] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[tensor_ring_inr; TENSOR_RING_MUL_TENSOR; RING_1;
                 RING_MUL_LID; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_AC]]);;

let TENSOR_RING_LIFT_LINEAR_NEAR_HOMOMORPHISM =
  let lemma = RING_RULE
   `ring_sub r (ring_mul r ex u1) ex =
    ring_mul r ex (ring_sub r u1 (ring_1 r)):D` in
  prove
 (`!(r0:A ring) (s:B ring) (r:D ring) h u u0 j.
        ring_homomorphism(r0,s) h /\ ring_homomorphism(r0,r) u /\
        module_homomorphism r0
          (algebra_module (r0,s) h,algebra_module (r0,r) u) u0 /\
        ring_ideal r j /\
        ring_sub r (u0(ring_1 s)) (ring_1 r) IN j /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_sub r (u0(ring_mul s x y))
                              (ring_mul r (u0 x) (u0 y)) IN j)
        ==> ring_sub r
              (tensor_ring_lift (r0,s,r,r) (h,u,u) (u0,(\x. x))
                 (ring_1(tensor_ring (r0,s,r) (h,u)))) (ring_1 r) IN j /\
            (!z z'. z IN ring_carrier(tensor_ring (r0,s,r) (h,u)) /\
                    z' IN ring_carrier(tensor_ring (r0,s,r) (h,u))
                    ==> ring_sub r
                         (tensor_ring_lift (r0,s,r,r) (h,u,u) (u0,(\x. x))
                            (ring_mul (tensor_ring (r0,s,r) (h,u)) z z'))
                         (ring_mul r
                           (tensor_ring_lift (r0,s,r,r) (h,u,u)
                              (u0,(\x. x)) z)
                           (tensor_ring_lift (r0,s,r,r) (h,u,u)
                              (u0,(\x. x)) z'))
                        IN j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`;
                 `u0:B->D`] TENSOR_RING_LIFT_LINEAR_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ul = tensor_ring_lift (r0:A ring,s:B ring,r:D ring,r) (h,u,u)
           (u0,(\x. x))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (u0:B->D) x IN ring_carrier r) /\
    (!z. z IN ring_carrier(tensor_ring (r0,s,r) (h,u))
         ==> (ul:((B#D->A)->bool)->D) z IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r0:A ring`; `algebra_module (r0:A ring,s:B ring) h`;
        `algebra_module (r0:A ring,r:D ring) u`; `u0:B->D`]
        MODULE_HOMOMORPHISM_IN_CARRIER);
      MP_TAC(ISPECL
       [`r0:A ring`;
        `algebra_module (r0:A ring,tensor_ring (r0,s:B ring,r:D ring) (h,u))
                        (tensor_ring_inl (r0,s,r) (h,u) o h)`;
        `algebra_module (r0:A ring,r:D ring) u`;
        `ul:((B#D->A)->bool)->D`] MODULE_HOMOMORPHISM_IN_CARRIER)] THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:D ring`; `j:D->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = quotient_ring (r:D ring) j` THEN
  ABBREV_TAC `qm = ring_coset (r:D ring) j` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ b IN ring_carrier r
          ==> ((qm:D->D->bool) a = qm b <=> ring_sub r a b IN j)`
  (LABEL_TAC "coset") THENL
   [EXPAND_TAC "qm" THEN ASM_SIMP_TAC[RING_COSET_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r0,q) ((qm:D->D->bool) o (u:A->D))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `r:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [RING_HOMOMORPHISM] o check (fun th ->
      rand(concl th) = `qm:D->D->bool`)) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier r0 ==> (h:A->B) x IN ring_carrier s) /\
    (!x. x IN ring_carrier r0 ==> (u:A->D) x IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(qm:D->D->bool) ((u0:B->D) (ring_1 s)) = ring_1 q`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(qm:D->D->bool) (ring_1 r)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_1]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r0,s,q) (h:A->B,(qm:D->D->bool) o (u:A->D))
                         (qm o (u0:B->D))`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; o_THM] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `u0:B->D`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; ALGEBRA_MODULE;
                RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `(qm:D->D->bool) (ring_mul r ((u0:B->D) x) (u0 y))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ASM_SIMP_TAC[]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(u0:B->D) ((h:A->B) a) = ring_mul r (u a) (u0 (ring_1 s))`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `ring_1 s:B`] o
          check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> t = `h:A->B`)) (concl th) &&
            length(fst(strip_forall(concl th))) = 2)) THEN
        ASM_SIMP_TAC[RING_1; RING_MUL_RID];
        ALL_TAC] THEN
      MP_TAC(INST [`(u:A->D) a`,`ex:D`; `(u0:B->D)(ring_1 s)`,`u1:D`]
        lemma) THEN
      ASM_SIMP_TAC[RING_1] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r0,r,q) (u:A->D,(qm:D->D->bool) o u) qm`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r0:A ring`; `s:B ring`; `r:D ring`; `q:(D->bool)ring`; `h:A->B`;
    `u:A->D`; `(qm:D->D->bool) o (u:A->D)`; `(qm:D->D->bool) o (u0:B->D)`;
    `qm:D->D->bool`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  ABBREV_TAC
   `ll = tensor_ring_lift (r0:A ring,s:B ring,r:D ring,q:(D->bool)ring)
           (h,u,(qm:D->D->bool) o u) (qm o (u0:B->D),qm)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`]
    RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r0,s,r) (h,u))
        ==> (qm:D->D->bool) ((ul:((B#D->A)->bool)->D) z) = ll z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`;
      `algebra_module (r0:A ring,q:(D->bool)ring) ((qm:D->D->bool) o u)`;
      `(qm:D->D->bool) o (ul:((B#D->A)->bool)->D)`;
      `ll:((B#D->A)->bool)->D->bool`] TENSOR_RING_LINEAR_EQ) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `algebra_module (r0:A ring,r:D ring) u` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(tensor_ring (r0,s,r) (h,u),q)
      (ll:((B#D->A)->bool)->D->bool)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "coset" (MP_TAC o SPECL
     [`(ul:((B#D->A)->bool)->D) (ring_1(tensor_ring (r0,s,r) (h,u)))`;
      `ring_1 r:D`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RING_1] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    MAP_EVERY X_GEN_TAC [`z:(B#D->A)->bool`; `z':(B#D->A)->bool`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "coset" (MP_TAC o SPECL
     [`(ul:((B#D->A)->bool)->D)
         (ring_mul (tensor_ring (r0,s,r) (h,u)) z z')`;
      `ring_mul r ((ul:((B#D->A)->bool)->D) z) (ul z')`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])]);;

(* ------------------------------------------------------------------------- *)
(* Hopf algebra maps out of a tensor product. The lift [f,g] of two Hopf     *)
(* algebra maps f: s -> w and g: t -> w is a Hopf algebra map on s (x) t     *)
(* (the map x |-> (f x,g x) into a product of groups is a homomorphism):     *)
(* it is enough to compare on the generators inl x and inr y, where inl      *)
(* and inr are Hopf algebra maps. The identity is a Hopf algebra map.        *)
(* ------------------------------------------------------------------------- *)

let HOPF_HOMOMORPHISM_TENSOR_RING_LIFT = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (w:D ring) h k u d e i d' e' i' d'' f g.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_algebra (r,t) k (d',e',i') /\
        algebra_homomorphism (r,w,tensor_ring (r,w,w) (u,u))
                             (u,tensor_ring_inl (r,w,w) (u,u) o u) d'' /\
        hopf_homomorphism (r,s,w) (h,u) (d,d'') f /\
        hopf_homomorphism (r,t,w) (k,u) (d',d'') g
        ==> hopf_homomorphism (r,tensor_ring (r,s,t) (h,k),w)
              (tensor_ring_inl (r,s,t) (h,k) o h,u)
              (hopf_tensor_comul (r,s,t) (h,k) (d,d'),d'')
              (tensor_ring_lift (r,s,t,w) (h,k,u) (f,g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\ ring_homomorphism(r,t) (k:A->C) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool) /\
    algebra_homomorphism (r,t,tensor_ring (r,t,t) (k,k))
      (k,tensor_ring_inl (r,t,t) (k,k) o k) (d':C->(C#C->A)->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d':C->(C#C->A)->bool`; `e':C->A`; `i':C->C`]
    HOPF_ALGEBRA_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "inl" o CONJUNCT2 o
                      GEN_REWRITE_RULE I [hopf_homomorphism])
                     (LABEL_TAC "inr" o CONJUNCT2 o
                      GEN_REWRITE_RULE I [hopf_homomorphism]))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d':C->(C#C->A)->bool`; `e':C->A`; `i':C->C`]
    HOPF_TENSOR_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC
   `hopf_homomorphism (r,s,w) (h:A->B,u:A->D) (d,d'') f` THEN
  UNDISCH_TAC
   `hopf_homomorphism (r,t,w) (k:A->C,u:A->D) (d',d'') g` THEN
  GEN_REWRITE_TAC LAND_CONV [hopf_homomorphism] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [hopf_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f")) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:D ring`; `h:A->B`;
                 `k:A->C`; `u:A->D`; `f:B->D`; `g:C->D`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC HOPF_HOMOMORPHISM_GENERATORS THEN
  EXISTS_TAC
   `IMAGE (tensor_ring_inl (r,s,t) (h:A->B,k:A->C)) (ring_carrier s) UNION
    IMAGE (tensor_ring_inr (r,s,t) (h:A->B,k:A->C)) (ring_carrier t)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE;
               TENSOR_RING_GENERATED_INL_INR] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `z:(B#C->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[] THENL
   [SUBGOAL_THEN
     `(d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r,s,s) (h,h))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `s:B ring`;
      `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
      `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
      `w:D ring`; `w:D ring`; `h:A->B`; `h:A->B`;
      `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o (h:A->B)`;
      `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o (h:A->B)`;
      `u:A->D`; `u:A->D`;
      `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k)`;
      `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k)`;
      `tensor_ring_lift (r:A ring,s:B ring,t:C ring,w:D ring) (h,k,u) (f,g)`;
      `tensor_ring_lift (r:A ring,s:B ring,t:C ring,w:D ring) (h,k,u) (f,g)`;
      `(d:B->(B#B->A)->bool) x`] TENSOR_RING_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `tensor_ring_map (r,s,s,w,w) (h:A->B,h,u:A->D,u)
        (tensor_ring_lift (r,s,t:C ring,w) (h,k,u) (f,g) o
         tensor_ring_inl (r,s,t) (h,k),
         tensor_ring_lift (r,s,t,w) (h,k,u) (f,g) o
         tensor_ring_inl (r,s,t) (h,k)) =
      tensor_ring_map (r,s,s,w,w) (h,h,u,u) (f,f)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TENSOR_RING_MAP_EQ THEN ASM_SIMP_TAC[o_THM];
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `(d':C->(C#C->A)->bool) x IN ring_carrier(tensor_ring (r,t,t) (k,k))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `t:C ring`; `t:C ring`;
      `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
      `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
      `w:D ring`; `w:D ring`; `k:A->C`; `k:A->C`;
      `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o (h:A->B)`;
      `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o (h:A->B)`;
      `u:A->D`; `u:A->D`;
      `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k)`;
      `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k)`;
      `tensor_ring_lift (r:A ring,s:B ring,t:C ring,w:D ring) (h,k,u) (f,g)`;
      `tensor_ring_lift (r:A ring,s:B ring,t:C ring,w:D ring) (h,k,u) (f,g)`;
      `(d':C->(C#C->A)->bool) x`] TENSOR_RING_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `tensor_ring_map (r,t,t,w,w) (k:A->C,k,u:A->D,u)
        (tensor_ring_lift (r,s:B ring,t,w) (h,k,u) (f,g) o
         tensor_ring_inr (r,s,t) (h,k),
         tensor_ring_lift (r,s,t,w) (h,k,u) (f,g) o
         tensor_ring_inr (r,s,t) (h,k)) =
      tensor_ring_map (r,t,t,w,w) (k,k,u,u) (g,g)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TENSOR_RING_MAP_EQ THEN ASM_SIMP_TAC[o_THM];
      ASM_SIMP_TAC[]]]);;

let HOPF_HOMOMORPHISM_IDENTITY = prove
 (`!(r:A ring) (s:B ring) h d.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d
        ==> hopf_homomorphism (r,s,s) (h,h) (d,d) (\x. x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hopf_homomorphism; ALGEBRA_HOMOMORPHISM_ID] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC TENSOR_RING_MAP_ID THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The counit laws in the tensor square: (id (x) h o e) o d = inl,           *)
(* (h o e (x) id) o d = inr and (h o e (x) h o e) o d = inl o h o e, the     *)
(* identity laws of the group of points of s in s (x) s at the points inl,   *)
(* inr and the identity. Hence the trivial endomorphism h o e is a Hopf      *)
(* algebra map, and for the two axes a1 = [id,h o e] and a2 = [h o e,id]     *)
(* of the product, (a1 (x) a2) o d is the identity of s (x) s.               *)
(* ------------------------------------------------------------------------- *)

let HOPF_COUNIT_TENSOR_RING_MAP =
  let UNFOLD_TAC =
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_var(rand(concl th)) &&
         (let c = fst(strip_comb(lhand(concl th))) in
          is_const c && fst(dest_const c) = "RESTRICTION")
      then SUBST_ALL_TAC(SYM th) else failwith "UNFOLD_TAC")) in
  prove
 (`!(r:A ring) (s:B ring) h d e i x.
        hopf_algebra (r,s) h (d,e,i) /\ x IN ring_carrier s
        ==> tensor_ring_map (r,s,s,s,s) (h,h,h,h) ((\x. x),h o e) (d x) =
            tensor_ring_inl (r,s,s) (h,h) x /\
            tensor_ring_map (r,s,s,s,s) (h,h,h,h) (h o e,(\x. x)) (d x) =
            tensor_ring_inr (r,s,s) (h,h) x /\
            tensor_ring_map (r,s,s,s,s) (h,h,h,h) (h o e,h o e) (d x) =
            tensor_ring_inl (r,s,s) (h,h) (h(e x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s ==> (e:B->A) y IN ring_carrier r`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `pl = RESTRICTION (ring_carrier s)
           (tensor_ring_inl (r:A ring,s:B ring,s) (h,h))` THEN
  ABBREV_TAC
   `pr = RESTRICTION (ring_carrier s)
           (tensor_ring_inr (r:A ring,s:B ring,s) (h,h))` THEN
  ABBREV_TAC
   `p0 = RESTRICTION (ring_carrier s)
           ((tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h) o (e:B->A))` THEN
  SUBGOAL_THEN
   `(pl:B->(B#B->A)->bool) IN
    hopf_points (r,s,tensor_ring (r,s,s) (h,h))
                (h,tensor_ring_inl (r,s,s) (h,h) o h) /\
    (pr:B->(B#B->A)->bool) IN
    hopf_points (r,s,tensor_ring (r,s,s) (h,h))
                (h,tensor_ring_inl (r,s,s) (h,h) o h) /\
    (p0:B->(B#B->A)->bool) IN
    hopf_points (r,s,tensor_ring (r,s,s) (h,h))
                (h,tensor_ring_inl (r,s,s) (h,h) o h)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pl"; "pr"; "p0"] THEN
    REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT CONJ_TAC THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `h:A->B`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`] HOPF_CONV_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `pl:B->(B#B->A)->bool` th) THEN
    MP_TAC(SPEC `pr:B->(B#B->A)->bool` th) THEN
    MP_TAC(SPEC `p0:B->(B#B->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[TAUT `p /\ p <=> p`])) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `d:B->(B#B->A)->bool`]
    HOPF_CONV_TENSOR_RING_MAP) THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`\x:B. x`; `(h:A->B) o (e:B->A)`; `x:B`] th) THEN
    MP_TAC(ISPECL [`(h:A->B) o (e:B->A)`; `\x:B. x`; `x:B`] th) THEN
    MP_TAC(ISPECL [`(h:A->B) o (e:B->A)`; `(h:A->B) o (e:B->A)`; `x:B`]
      th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) d
      (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (\x. x))
      (tensor_ring_inr (r,s,s) (h,h) o h o e) =
    hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) d pl p0 /\
    hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) d
      (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h o e)
      (tensor_ring_inr (r,s,s) (h,h) o (\x. x)) =
    hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) d p0 pr /\
    hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) d
      (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h o e)
      (tensor_ring_inr (r,s,s) (h,h) o h o e) =
    hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) d p0 p0`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC HOPF_CONV_EQ THEN
    UNFOLD_TAC THEN
    SIMP_TAC[RESTRICTION; o_THM] THEN
    ASM_SIMP_TAC[TENSOR_RING_INL_INR];
    ASM_REWRITE_TAC[] THEN UNFOLD_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM]]);;

let HOPF_HOMOMORPHISM_UNIT_COUNIT = prove
 (`!(r:A ring) (s:B ring) h d e i.
        hopf_algebra (r,s) h (d,e,i)
        ==> hopf_homomorphism (r,s,s) (h,h) (d,d) (h o e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool) /\
    algebra_homomorphism (r,s,r) (h,(\x. x)) (e:B->A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  REWRITE_TAC[hopf_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `x:B`]
      HOPF_COUNIT_TENSOR_RING_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism; o_THM]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let HOPF_TENSOR_COMUL_AXES = prove
 (`!(r:A ring) (s:B ring) h d e i z.
        hopf_algebra (r,s) h (d,e,i) /\
        z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_map
             (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),s,s)
             (tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h,h,h)
             (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),h o e),
              tensor_ring_lift (r,s,s,s) (h,h,h) (h o e,(\x. x)))
             (hopf_tensor_comul (r,s,s) (h,h) (d,d) z) = z`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`z:(B#B->A)->bool`,`z:(B#B->A)->bool`) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool) /\
    algebra_homomorphism (r,s,r) (h,(\x. x)) (e:B->A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s) (h:A->B,h) (h o (e:B->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `(h:A->B) o (e:B->A)`]
    TENSOR_RING_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `(h:A->B) o (e:B->A)`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `a1 = tensor_ring_lift (r:A ring,s:B ring,s,s) (h,h,h) ((\x. x),h o e)` THEN
  ABBREV_TAC
   `a2 = tensor_ring_lift (r:A ring,s:B ring,s,s) (h,h,h) (h o e,(\x. x))` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_ALGEBRA_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inl" o CONJUNCT2 o
                      GEN_REWRITE_RULE I [hopf_homomorphism])
                     (LABEL_TAC "inr" o CONJUNCT2 o
                      GEN_REWRITE_RULE I [hopf_homomorphism]))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_TENSOR_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `s:B ring`; `s:B ring`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `h:A->B`; `h:A->B`;
    `a1:((B#B->A)->bool)->B`; `a2:((B#B->A)->bool)->B`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> (d:B->(B#B->A)->bool) x IN
            ring_carrier(tensor_ring (r,s,s) (h,h)) /\
            (e:B->A) x IN ring_carrier r`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`;
    `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `h:A->B`; `h:A->B`;
    `tensor_ring_map
      (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),s,s)
      (tensor_ring_inl (r,s,s) (h,h) o h,
       tensor_ring_inl (r,s,s) (h,h) o h,h,h)
      (a1:((B#B->A)->bool)->B,a2:((B#B->A)->bool)->B) o
     hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `\z:(B#B->A)->bool. z`] RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `tensor_ring (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
        (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B),
         tensor_ring_inl (r,s,s) (h,h) o h)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "inl" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `s:B ring`;
      `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
      `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `s:B ring`; `s:B ring`;
      `h:A->B`; `h:A->B`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
      `h:A->B`; `h:A->B`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h,h)`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h,h)`;
      `a1:((B#B->A)->bool)->B`; `a2:((B#B->A)->bool)->B`;
      `(d:B->(B#B->A)->bool) x`] TENSOR_RING_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `tensor_ring_map (r,s,s,s,s) (h:A->B,h,h,h)
        ((a1:((B#B->A)->bool)->B) o tensor_ring_inl (r,s,s) (h,h),
         (a2:((B#B->A)->bool)->B) o tensor_ring_inl (r,s,s) (h,h)) =
      tensor_ring_map (r,s,s,s,s) (h,h,h,h) ((\x. x),h o e)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TENSOR_RING_MAP_EQ THEN ASM_SIMP_TAC[o_THM];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `x:B`]
        HOPF_COUNIT_TENSOR_RING_MAP) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "inr" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `s:B ring`;
      `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
      `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `s:B ring`; `s:B ring`;
      `h:A->B`; `h:A->B`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
      `h:A->B`; `h:A->B`;
      `tensor_ring_inr (r:A ring,s:B ring,s) (h,h)`;
      `tensor_ring_inr (r:A ring,s:B ring,s) (h,h)`;
      `a1:((B#B->A)->bool)->B`; `a2:((B#B->A)->bool)->B`;
      `(d:B->(B#B->A)->bool) y`] TENSOR_RING_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `tensor_ring_map (r,s,s,s,s) (h:A->B,h,h,h)
        ((a1:((B#B->A)->bool)->B) o tensor_ring_inr (r,s,s) (h,h),
         (a2:((B#B->A)->bool)->B) o tensor_ring_inr (r,s,s) (h,h)) =
      tensor_ring_map (r,s,s,s,s) (h,h,h,h) (h o e,(\x. x))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TENSOR_RING_MAP_EQ THEN ASM_SIMP_TAC[o_THM];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `y:B`]
        HOPF_COUNIT_TENSOR_RING_MAP) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* If the generic point of s has n-th power 1, every point of s in every     *)
(* r-algebra has: composition with a point is a homomorphism of point        *)
(* groups.                                                                   *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINT_GROUP_KILLED_POINTS = prove
 (`!(r:A ring) (s:B ring) (w:D ring) h u d e i n P.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism (r,w) u /\
        group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) n =
        group_id (hopf_point_group (r,s,s) (h,h) (d,e,i)) /\
        P IN hopf_points (r,s,w) (h,u)
        ==> group_pow (hopf_point_group (r,s,w) (h,u) (d,e,i)) P n =
            group_id (hopf_point_group (r,s,w) (h,u) (d,e,i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_HOPF_POINTS]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                 `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`; `e:B->A`;
                 `i:B->B`; `P:B->D`] HOPF_POINT_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`RESTRICTION (ring_carrier s) (\x:B. x)`; `n:num`] o
   MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
      HOPF_POINT_GROUP) THEN
    ASM_SIMP_TAC[HOPF_POINTS_IDENTITY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s)
      ((P:B->D) o RESTRICTION (ring_carrier s) (\x:B. x)) = P`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:B` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_EXTENSIONAL_UNDEFINED];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* If the generic point of s is killed by k, so is the generic point of      *)
(* every base change s (x) w over w: the points of the base change in        *)
(* itself are the points of s in s (x) w, and the generic one is inl.        *)
(* ------------------------------------------------------------------------- *)

let HOPF_GENERIC_POINT_POW_BASE_CHANGE = prove
 (`!(r:A ring) (s:B ring) (w:D ring) h u d e i k.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) k =
        group_id (hopf_point_group (r,s,s) (h,h) (d,e,i))
        ==> group_pow
             (hopf_point_group
               (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
               (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,s,w) (h,u))
               (base_change_comul (r,s,w) (h,u) d,
                base_change_counit (r,s,w) (h,u) e,
                base_change_antipode (r,s,w) (h,u) i))
             (RESTRICTION (ring_carrier(tensor_ring (r,s,w) (h,u))) (\x. x))
             k =
            group_id
             (hopf_point_group
               (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
               (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,s,w) (h,u))
               (base_change_comul (r,s,w) (h,u) d,
                base_change_counit (r,s,w) (h,u) e,
                base_change_antipode (r,s,w) (h,u) i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `w:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_ALGEBRA_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`;
    `base_change_comul (r:A ring,s:B ring,w:D ring) (h,u) d`;
    `base_change_counit (r:A ring,s:B ring,w:D ring) (h,u) e`;
    `base_change_antipode (r:A ring,s:B ring,w:D ring) (h,u) i`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`; `h:A->B`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o (u:A->D)`;
    `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `w:D ring`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`; `h:A->B`; `u:A->D`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`;
    `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `gb = hopf_point_group
          (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
          (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u),
           tensor_ring_inr (r,s,w) (h,u))
          (base_change_comul (r,s,w) (h,u) d,
           base_change_counit (r,s,w) (h,u) e,
           base_change_antipode (r,s,w) (h,u) i)` THEN
  ABBREV_TAC
   `gs = hopf_point_group (r,s,tensor_ring (r,s,w) (h,u))
          (h,tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o u)
          (d,e,i)` THEN
  ABBREV_TAC
   `ph = \p:((B#D->A)->bool)->(B#D->A)->bool.
            RESTRICTION (ring_carrier s)
              (p o tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u))` THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  ABBREV_TAC
   `g0 = RESTRICTION (ring_carrier(tensor_ring (r,s,w) (h,u)))
           (\x:(B#D->A)->bool. x)` THEN
  SUBGOAL_THEN
   `(g0:((B#D->A)->bool)->(B#D->A)->bool) IN group_carrier gb`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "g0" THEN
    MATCH_MP_TAC HOPF_POINTS_IDENTITY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  EXPAND_TAC "gs" THEN MATCH_MP_TAC HOPF_POINT_GROUP_KILLED_POINTS THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = "gs")) THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Cartier ring as a ring of functionals.                                *)
(* ------------------------------------------------------------------------- *)

let CARTIER_RING_OPERATIONS_APPLY = prove
 (`!r s (h:A->B) d e i f g x.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        x IN ring_carrier s
        ==> ring_0 (cartier_ring (r,s) h (d,e)) x = ring_0 r /\
            ring_1 (cartier_ring (r,s) h (d,e)) x = e x /\
            ring_add (cartier_ring (r,s) h (d,e)) f g x =
            ring_add r (f x) (g x) /\
            ring_mul (cartier_ring (r,s) h (d,e)) f g x =
            tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (f,g) (d x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `f:B->A`; `g:B->A`; `ring_1 r:A`; `x:B`]
                   DUAL_MODULE_APPLY) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[hopf_conv; RESTRICTION; o_THM]);;

let CARTIER_RING_IN_CARRIER = prove
 (`!r s (h:A->B) d e i f.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        f IN ring_carrier (cartier_ring (r,s) h (d,e))
        ==> f IN EXTENSIONAL (ring_carrier s) /\
            !x. x IN ring_carrier s ==> f x IN ring_carrier r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  UNDISCH_TAC `(f:B->A) IN ring_carrier (cartier_ring (r,s) h (d,e))` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `f:B->A`] IN_DUAL_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(K ALL_TAC) THEN MESON_TAC[]);;

let CARTIER_RING_EQ = prove
 (`!r s (h:A->B) d e i f g.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        f IN ring_carrier (cartier_ring (r,s) h (d,e)) /\
        g IN ring_carrier (cartier_ring (r,s) h (d,e)) /\
        (!x. x IN ring_carrier s ==> f x = g x)
        ==> f = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g:B->A`] CARTIER_RING_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `f:B->A`] CARTIER_RING_IN_CARRIER) THEN
  ASM_REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier s` THEN ASM_SIMP_TAC[]);;

let CARTIER_RING_NEG_APPLY = prove
 (`!r s (h:A->B) d e i f x.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        f IN ring_carrier (cartier_ring (r,s) h (d,e)) /\ x IN ring_carrier s
        ==> ring_neg (cartier_ring (r,s) h (d,e)) f x = ring_neg r (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`cartier_ring (r:A ring,s:B ring) h (d,e)`; `f:B->A`]
    RING_ADD_RNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `f:B->A`;
                 `ring_neg (cartier_ring (r:A ring,s:B ring) h (d,e)) f`;
                 `x:B`] CARTIER_RING_OPERATIONS_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(f:B->A) x IN ring_carrier r /\
    ring_neg (cartier_ring (r,s) h (d,e)) f (x:B) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CARTIER_RING_IN_CARRIER; RING_NEG]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_add (r:A ring) a b = ring_0 r ==> b = ring_neg r a`)) THEN
  ASM_REWRITE_TAC[]);;

let CARTIER_RING_OF_NUM_APPLY = prove
 (`!r s (h:A->B) d e i f x n.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        f IN ring_carrier (cartier_ring (r,s) h (d,e)) /\ x IN ring_carrier s
        ==> ring_mul (cartier_ring (r,s) h (d,e))
              (ring_of_num (cartier_ring (r,s) h (d,e)) n) f x =
            ring_mul r (ring_of_num r n) (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B->A) x IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARTIER_RING_IN_CARRIER]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[ring_of_num] THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`; `f:B->A`; `x:B`]
      CARTIER_RING_OPERATIONS_APPLY) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_OF_NUM; RING_1; RING_MUL_LID] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`;
                 `ring_mul (cartier_ring (r:A ring,s:B ring) h (d,e))
                    (ring_of_num (cartier_ring (r,s) h (d,e)) n) f`;
                 `f:B->A`; `x:B`] CARTIER_RING_OPERATIONS_APPLY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_OF_NUM; RING_1; RING_MUL_LID]);;

let CARTIER_RING_MUL_DIVIDES = prove
 (`!r s (h:A->B) d e i f g a b.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        f IN ring_carrier (cartier_ring (r,s) h (d,e)) /\
        g IN ring_carrier (cartier_ring (r,s) h (d,e)) /\
        (!x. x IN ring_carrier s ==> ring_divides r a (f x)) /\
        (!x. x IN ring_carrier s ==> ring_divides r b (g x))
        ==> !x. x IN ring_carrier s
                ==> ring_divides r (ring_mul r a b)
                      (ring_mul (cartier_ring (r,s) h (d,e)) f g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (b:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `f:B->A`; `g:B->A`; `x:B`]
    CARTIER_RING_OPERATIONS_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `f:B->A`; `g:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_SIMP_TAC[DUAL_TENSOR_RING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,s:B ring) h`;
                 `ring_module (r:A ring)`;
                 `tensor_ring_lift (r,s,s,r) (h,h,(\x:A. x)) (f:B->A,g:B->A)`;
                 `{z:A | ring_divides r (ring_mul r a b) z}`]
    MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_mul r a b:A`] IDEAL_GENERATED_SING) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
      MP_TAC(ISPECL [`r:A ring`;
        `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                          algebra_module (r,s) h)`] DUAL_MODULE) THEN
      REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_DIVIDES_MUL2 THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
      TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    UNDISCH_TAC
     `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
        (h:A->B,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool)` THEN
    REWRITE_TAC[algebra_homomorphism] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let HOPF_POINTS_CARTIER_RING = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> hopf_points (r,s,r) (h,(\x. x)) SUBSET
            ring_carrier (cartier_ring (r,s) h (d,e)) /\
            group_id (hopf_point_group (r,s,r) (h,(\x. x)) (d,e,i)) =
            ring_1 (cartier_ring (r,s) h (d,e)) /\
            (!p q. group_mul (hopf_point_group (r,s,r) (h,(\x. x)) (d,e,i))
                     p q =
                   ring_mul (cartier_ring (r,s) h (d,e)) p q) /\
            (!p n. group_pow (hopf_point_group (r,s,r) (h,(\x. x)) (d,e,i))
                     p n =
                   ring_pow (cartier_ring (r,s) h (d,e)) p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
                   HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SUBSET; IN_HOPF_POINTS] THEN X_GEN_TAC `q:B->A` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
      DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[GSYM ALGEBRA_MODULE_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[o_DEF; ETA_AX];
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; ring_pow; o_DEF; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The filtration of the Cartier ring by the divisibility of the values by   *)
(* the powers of an element t of r: its m-th step holds the functionals all  *)
(* of whose values are divisible by t^m. The steps are ideals, decreasing,   *)
(* and multiplicative (CARTIER_VALUE_FILTRATION).                            *)
(* ------------------------------------------------------------------------- *)

let cartier_value_filtration = new_definition
 `cartier_value_filtration (r:A ring,s:B ring) (h:A->B)
                           (d:B->(B#B->A)->bool,e:B->A) (t:A) (m:num) =
        {f | f IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
             !x. x IN ring_carrier s
                 ==> ring_divides r (ring_pow r t m) (f x)}`;;

let IN_CARTIER_VALUE_FILTRATION = prove
 (`!(r:A ring) (s:B ring) h d e t m f.
        f IN cartier_value_filtration (r,s) h (d,e) t m <=>
        f IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        !x. x IN ring_carrier s ==> ring_divides r (ring_pow r t m) (f x)`,
  REWRITE_TAC[cartier_value_filtration; IN_ELIM_THM]);;

let CARTIER_VALUE_FILTRATION = prove
 (`!(r:A ring) (s:B ring) h d e i t.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        t IN ring_carrier r
        ==> cartier_value_filtration (r,s) h (d,e) t 0 =
            ring_carrier(cartier_ring (r,s) h (d,e)) /\
            (!m. ring_ideal (cartier_ring (r,s) h (d,e))
                   (cartier_value_filtration (r,s) h (d,e) t m)) /\
            (!m. cartier_value_filtration (r,s) h (d,e) t (SUC m) SUBSET
                 cartier_value_filtration (r,s) h (d,e) t m) /\
            (!m n f g.
                 f IN cartier_value_filtration (r,s) h (d,e) t m /\
                 g IN cartier_value_filtration (r,s) h (d,e) t n
                 ==> ring_mul (cartier_ring (r,s) h (d,e)) f g IN
                     cartier_value_filtration (r,s) h (d,e) t (m + n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `c = cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
  SUBGOAL_THEN
   `!f x. f IN ring_carrier c /\ x IN ring_carrier s
          ==> (f:B->A) x IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`] CARTIER_RING_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g x. x IN ring_carrier s
            ==> ring_0 c x = ring_0 (r:A ring) /\
                ring_add c f g x = ring_add r ((f:B->A) x) (g x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`; `g:B->A`; `x:B`]
      CARTIER_RING_OPERATIONS_APPLY) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN ring_carrier c /\ x IN ring_carrier s
          ==> ring_neg c f x = ring_neg (r:A ring) ((f:B->A) x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CARTIER_RING_NEG_APPLY THEN
    EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g a b. f IN ring_carrier c /\ g IN ring_carrier c /\
              (!x. x IN ring_carrier s ==> ring_divides r a ((f:B->A) x)) /\
              (!x. x IN ring_carrier s ==> ring_divides r b (g x))
              ==> !x. x IN ring_carrier s
                      ==> ring_divides r (ring_mul r a b)
                                         (ring_mul c f g x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CARTIER_RING_MUL_DIVIDES THEN
    EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_pow r (t:A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; SUBSET; ring_ideal] THEN
  ASM_REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->A` THEN REWRITE_TAC[ring_pow; RING_DIVIDES_1] THEN
    ASM_SMT_TAC[];
    GEN_TAC THEN SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
    ASM_SIMP_TAC[RING_DIVIDES_0; RING_DIVIDES_NEG; RING_DIVIDES_ADD] THEN
    MAP_EVERY X_GEN_TAC [`g:B->A`; `f:B->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`g:B->A`; `f:B->A`; `ring_1 r:A`; `ring_pow r (t:A) m`] o
     check (fun th -> length(fst(strip_forall(concl th))) = 4)) THEN
    ASM_SIMP_TAC[RING_DIVIDES_1; RING_MUL_LID];
    MAP_EVERY X_GEN_TAC [`m:num`; `f:B->A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_pow r (t:A) (SUC m)` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ring_pow; ring_divides] THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `t:A` THEN
    ASM_SIMP_TAC[RING_MUL_SYM];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`; `f:B->A`; `g:B->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* When r is an integral domain and p = u t^ee with u a unit and t <> 0,     *)
(* multiplication by p shifts the filtration by ee, and can be undone.       *)
(* ------------------------------------------------------------------------- *)

let CARTIER_VALUE_FILTRATION_PRIME = prove
 (`!(r:A ring) (s:B ring) h d e i t p u ee.
        integral_domain r /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee)
        ==> (!m f. f IN cartier_value_filtration (r,s) h (d,e) t m
                   ==> ring_mul (cartier_ring (r,s) h (d,e))
                         (ring_of_num (cartier_ring (r,s) h (d,e)) p) f IN
                       cartier_value_filtration (r,s) h (d,e) t (m + ee)) /\
            (!m f. f IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
                   ring_mul (cartier_ring (r,s) h (d,e))
                     (ring_of_num (cartier_ring (r,s) h (d,e)) p) f IN
                   cartier_value_filtration (r,s) h (d,e) t (m + ee)
                   ==> f IN cartier_value_filtration (r,s) h (d,e) t m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `p:num`; `u:A`; `ee:num`]
    RING_PRINCIPAL_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  ABBREV_TAC `c = cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
  SUBGOAL_THEN
   `!f x. f IN ring_carrier c /\ x IN ring_carrier s
          ==> (f:B->A) x IN ring_carrier r /\
              ring_mul c (ring_of_num c p) f x =
              ring_mul r (ring_of_num r p) (f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                     `e:B->A`; `i:B->B`; `f:B->A`]
        CARTIER_RING_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CARTIER_RING_OF_NUM_APPLY THEN
      EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of the Cartier ring are the r-linear functionals on s, and   *)
(* an element of fl (m + ee) is p times an element of fl m: the quotient of  *)
(* a functional by p is again linear, because p is not a zero divisor.       *)
(* ------------------------------------------------------------------------- *)

let CARTIER_RING_CARRIER_LINEAR = prove
 (`!(r:A ring) (s:B ring) h d e i f.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> (f IN ring_carrier(cartier_ring (r,s) h (d,e)) <=>
             f IN EXTENSIONAL (ring_carrier s) /\
             (!x. x IN ring_carrier s ==> f x IN ring_carrier r) /\
             (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                    ==> f(ring_add s x y) = ring_add r (f x) (f y)) /\
             (!a x. a IN ring_carrier r /\ x IN ring_carrier s
                    ==> f(ring_mul s (h a) x) = ring_mul r a (f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `f:B->A`] IN_DUAL_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

let CARTIER_VALUE_FILTRATION_DIVISION = prove
 (`!(r:A ring) (s:B ring) h d e i t p u ee m f.
        integral_domain r /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        f IN cartier_value_filtration (r,s) h (d,e) t (m + ee)
        ==> ?q. q IN cartier_value_filtration (r,s) h (d,e) t m /\
                ring_mul (cartier_ring (r,s) h (d,e))
                  (ring_of_num (cartier_ring (r,s) h (d,e)) p) q = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`; `p:num`; `u:A`; `ee:num`]
    CARTIER_VALUE_FILTRATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `p:num`; `u:A`; `ee:num`]
    RING_PRINCIPAL_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2 o CONJUNCT2) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_of_num r p:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_1 r:A`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    ASM_SMT_TAC[integral_domain];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `ring_of_num r p:A`
    then RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]) else failwith "") THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_CARTIER_VALUE_FILTRATION]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING_CARRIER_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPEC `f:B->A` th) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  ABBREV_TAC
   `q = RESTRICTION (ring_carrier s)
          (\x:B. @y:A. y IN ring_carrier r /\
                       ring_mul r (ring_of_num r p) y = f x)` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> (q:B->A) x IN ring_carrier r /\
            ring_mul r (ring_of_num r p) (q x) = f x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "q" THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC SELECT_CONV THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `(f:B->A) x`] o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[ring_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z:A. y IN ring_carrier r /\ z IN ring_carrier r /\
            ring_mul r (ring_of_num r p) y = ring_mul r (ring_of_num r p) z
            ==> y = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_of_num r p:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "q" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_ADD_LDISTRIB; RING_OF_NUM];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      SUBGOAL_THEN
       `(q:B->A) x IN ring_carrier r /\
        ring_mul r (ring_of_num r p) (q x) = (f:B->A) x`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_THEN `ring_mul r (ring_of_num r p) ((q:B->A) x) = f x`
       (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`r:A ring`; `p:num`] RING_OF_NUM) THEN
      UNDISCH_TAC `(q:B->A) x IN ring_carrier r` THEN
      UNDISCH_TAC `(a:A) IN ring_carrier r` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      SPEC_TAC(`ring_of_num r p:A`,`n:A`) THEN
      SPEC_TAC(`(q:B->A) x`,`y:A`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `q:B->A` THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARTIER_RING_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
      `i:B->B`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `q:B->A`; `x:B`; `p:num`]
      CARTIER_RING_OF_NUM_APPLY) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `cartier_value_filtration:
        A ring#B ring->(A->B)->(B->(B#B->A)->bool)#(B->A)->A->num->
        (B->A)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION]]);;

(* ------------------------------------------------------------------------- *)
(* If r is complete for (t), the Cartier ring is separated and complete for  *)
(* the filtration by values: the limit of a sequence of functionals is taken *)
(* at each element of s, and is linear because limits in r are unique.       *)
(* ------------------------------------------------------------------------- *)

let CARTIER_VALUE_FILTRATION_COMPLETE =
  let lemma1 = RING_RULE
   `sxx = ring_add r sx sx'
    ==> ring_sub r axx (ring_add r ax ax') =
        ring_sub r (ring_sub r axx sxx)
                   (ring_add r (ring_sub r ax sx) (ring_sub r ax' sx')):A`
  and lemma2 = RING_RULE
   `sbx = ring_mul r b sx
    ==> ring_sub r abx (ring_mul r b ax) =
        ring_sub r (ring_sub r abx sbx) (ring_mul r b (ring_sub r ax sx)):A` in
  prove
 (`!(r:A ring) (s:B ring) h d e i t.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        t IN ring_carrier r /\ adically_complete r (ideal_generated r {t})
        ==> (!f. (!m. f IN cartier_value_filtration (r,s) h (d,e) t m)
                 ==> f = ring_0(cartier_ring (r,s) h (d,e))) /\
            (!sq. (!j. sq j IN ring_carrier(cartier_ring (r,s) h (d,e))) /\
                  (!j. ring_sub (cartier_ring (r,s) h (d,e))
                         (sq(SUC j)) (sq j) IN
                       cartier_value_filtration (r,s) h (d,e) t j)
                  ==> ?a. a IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
                          !j. ring_sub (cartier_ring (r,s) h (d,e))
                                a (sq j) IN
                              cartier_value_filtration (r,s) h (d,e) t j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`] RING_PRINCIPAL_FILTRATION_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "com")) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING_CARRIER_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "lin" o REWRITE_RULE
   [TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)`; FORALL_AND_THM]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ABBREV_TAC `c = cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
  SUBGOAL_THEN
   `!f g x. f IN ring_carrier c /\ g IN ring_carrier c /\
            x IN ring_carrier s
            ==> ring_sub c f g x = ring_sub (r:A ring) ((f:B->A) x) (g x)`
  (LABEL_TAC "sub") THENL
   [EXPAND_TAC "c" THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`;
                   `ring_neg (cartier_ring (r:A ring,s:B ring) h (d,e)) g`;
                   `x:B`] CARTIER_RING_OPERATIONS_APPLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    AP_TERM_TAC THEN EXPAND_TAC "c" THEN
    MATCH_MP_TAC CARTIER_RING_NEG_APPLY THEN
    EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o SPEC `0`) THEN
    EXPAND_TAC "c" THEN MATCH_MP_TAC CARTIER_RING_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
      `i:B->B`] THEN
    ASM_REWRITE_TAC[RING_0] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`; `f:B->A`; `x:B`]
      CARTIER_RING_OPERATIONS_APPLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sep" MATCH_MP_TAC THEN GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `sq:num->B->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j x. x IN ring_carrier s
          ==> (sq:num->B->A) j x IN ring_carrier r /\
              ring_divides r (ring_pow r t j)
                (ring_sub r (sq (SUC j) x) (sq j x))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "lin" (MP_TAC o SPEC `(sq:num->B->A) j` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT2 o SPEC `j:num`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = RESTRICTION (ring_carrier s)
          (\x:B. @y:A. y IN ring_carrier r /\
                       !j. ring_divides r (ring_pow r t j)
                             (ring_sub r y ((sq:num->B->A) j x)))` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> (a:B->A) x IN ring_carrier r /\
            !j. ring_divides r (ring_pow r t j)
                  (ring_sub r (a x) ((sq:num->B->A) j x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "com" (MP_TAC o SPEC `\j. (sq:num->B->A) j x`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN ring_carrier r /\
          (!j. ring_divides r (ring_pow r t j) w) ==> w = ring_0 r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "sep" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x y. x IN ring_carrier s /\ y IN ring_carrier s
            ==> (sq:num->B->A) j (ring_add s x y) =
                ring_add r (sq j x) (sq j y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "lin" (MP_TAC o SPEC `(sq:num->B->A) j` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j b x. b IN ring_carrier r /\ x IN ring_carrier s
            ==> (sq:num->B->A) j (ring_mul s (h b) x) =
                ring_mul r b (sq j x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "lin" (MP_TAC o SPEC `(sq:num->B->A) j` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:B->A) IN ring_carrier c` ASSUME_TAC THENL
   [USE_THEN "lin" (MATCH_MP_TAC o CONJUNCT2) THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(a:B->A) (ring_add s x y)`;
                     `ring_add r ((a:B->A) x) (a y)`] RING_SUB_EQ_0) THEN
      ASM_SIMP_TAC[RING_ADD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        fst(dest_var(fst(dest_forall(concl th)))) = "w")) THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN X_GEN_TAC `j:num` THEN
      MP_TAC(INST
       [`(sq:num->B->A) j (ring_add s x y)`,`sxx:A`;
        `(sq:num->B->A) j x`,`sx:A`; `(sq:num->B->A) j y`,`sx':A`;
        `(a:B->A) (ring_add s x y)`,`axx:A`;
        `(a:B->A) x`,`ax:A`; `(a:B->A) y`,`ax':A`] lemma1) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `ring_add s x y:B` o check (fun th ->
          is_forall(concl th) &&
          fst(dest_var(fst(dest_forall(concl th)))) = "x" &&
          can (find_term ((=) `a:B->A`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; SIMP_TAC[]];
        MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:A->B) b IN ring_carrier s` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `(a:B->A) (ring_mul s ((h:A->B) b) x)`;
                     `ring_mul r b ((a:B->A) x)`] RING_SUB_EQ_0) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        fst(dest_var(fst(dest_forall(concl th)))) = "w")) THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN X_GEN_TAC `j:num` THEN
      MP_TAC(INST
       [`(sq:num->B->A) j (ring_mul s ((h:A->B) b) x)`,`sbx:A`;
        `(sq:num->B->A) j x`,`sx:A`;
        `(a:B->A) (ring_mul s ((h:A->B) b) x)`,`abx:A`;
        `(a:B->A) x`,`ax:A`] lemma2) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `ring_mul s ((h:A->B) b) x:B` o
        check (fun th ->
          is_forall(concl th) &&
          fst(dest_var(fst(dest_forall(concl th)))) = "x" &&
          can (find_term ((=) `a:B->A`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; SIMP_TAC[]];
        MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `a:B->A` THEN ASM_SIMP_TAC[RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Values of differences; separation of the filtration from that of r.       *)
(* ------------------------------------------------------------------------- *)

let CARTIER_RING_SUB_VALUE = prove
 (`!(r:A ring) (s:B ring) h d e i f g x.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        f IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        g IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        x IN ring_carrier s
        ==> ring_sub (cartier_ring (r,s) h (d,e)) f g x =
            ring_sub r (f x) (g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `f:B->A`;
                 `ring_neg (cartier_ring (r:A ring,s:B ring) h (d,e)) g`;
                 `x:B`] CARTIER_RING_OPERATIONS_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CARTIER_RING_NEG_APPLY THEN
  EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[]);;

let CARTIER_VALUE_FILTRATION_SEPARATED = prove
 (`!(r:A ring) (s:B ring) h d e i t.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        (!x. x IN ring_carrier r /\
             (!m. ring_divides r (ring_pow r t m) x) ==> x = ring_0 r)
        ==> !f. (!m. f IN cartier_value_filtration (r,s) h (d,e) t m)
                ==> f = ring_0(cartier_ring (r,s) h (d,e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN
  X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o SPEC `0`) THEN
  MATCH_MP_TAC CARTIER_RING_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
    `i:B->B`] THEN
  ASM_REWRITE_TAC[RING_0] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `f:B->A`; `f:B->A`; `x:B`]
    CARTIER_RING_OPERATIONS_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_eq(rand(snd(dest_forall(concl th)))))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`] CARTIER_RING_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two points that are congruent modulo t^n are equal when (p - 1) n > ee:   *)
(* their quotient in the group of points is a p-th root of unity of the      *)
(* Cartier ring that lies in 1 + fl n.                                       *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME =
  let lemma = RING_RULE
   `ring_mul c q qi = ring_1 c
    ==> ring_sub c (ring_mul c pp qi) (ring_1 c) =
        ring_mul c (ring_sub c pp q) qi:C` in
  prove
 (`!(r:A ring) (s:B ring) h d e i p t u ee n P Q.
        integral_domain r /\ hopf_algebra (r,s) h (d,e,i) /\
        hopf_cocommutative (r,s) h d /\
        prime p /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        (!x. x IN ring_carrier r /\
             (!m. x IN ideal_generated r {ring_pow r t m}) ==> x = ring_0 r) /\
        group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) p =
        group_id (hopf_point_group (r,s,s) (h,h) (d,e,i)) /\
        ee < (p - 1) * n /\
        P IN hopf_points (r,s,r) (h,(\x. x)) /\
        Q IN hopf_points (r,s,r) (h,(\x. x)) /\
        (!x. x IN ring_carrier s
             ==> ring_sub r (P x) (Q x) IN ideal_generated r {ring_pow r t n})
        ==> P = Q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`] CARTIER_VALUE_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`; `p:num`; `u:A`; `ee:num`]
    CARTIER_VALUE_FILTRATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`]
    CARTIER_VALUE_FILTRATION_SEPARATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_eq(rand(snd(dest_forall(concl th)))))) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> ring_divides r (ring_pow r t n)
              (ring_sub r ((P:B->A) x) (Q x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(P:B->A) x`)) (concl th))) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = hopf_point_group (r:A ring,s:B ring,r) (h,(\x. x)) (d,e,i)` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_POINTS_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(P:B->A) IN group_carrier G /\ (Q:B->A) IN group_carrier G /\
    group_inv G Q IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REWRITE_TAC[GROUP_INV] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(B->A)group`; `P:B->A`; `Q:B->A`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_div] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `qi:B->A = group_inv G Q` THEN
  SUBGOAL_THEN
   `(P:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
    (Q:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
    (qi:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (cartier_ring (r,s) h (d,e)) (Q:B->A) qi =
    ring_1 (cartier_ring (r,s) h (d,e))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:(B->A)group`; `Q:B->A`] GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `ee:num`;
    `cartier_value_filtration (r:A ring,s:B ring) h (d,e) t`; `n:num`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [MP_TAC(INST
     [`cartier_ring (r:A ring,s:B ring) h (d,e)`,`c:(B->A)ring`;
      `P:B->A`,`pp:B->A`; `Q:B->A`,`q:B->A`] (INST_TYPE [`:B->A`,`:C`] lemma))
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN
    ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `P:B->A`; `Q:B->A`; `x:B`]
      CARTIER_RING_SUB_VALUE) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `p:num`;
                   `ring_mul (cartier_ring (r,s) h (d,e)) (P:B->A) qi`]
      HOPF_POINT_GROUP_KILLED_POINTS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`G:(B->A)group`; `P:B->A`; `qi:B->A`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a functional that is a point modulo t^m. The composite of an    *)
(* element of the Cartier ring with an algebra endomorphism of s is an       *)
(* element. If u0(1) - 1 and all u0(x y) - u0(x) u0(y) are divisible by      *)
(* t^m, the k-th convolution power of u0 is congruent modulo t^m to          *)
(* u0 o [k], where [k] is the k-th power of the generic point of s           *)
(* (multiplication by k on the group scheme). So if [k] is trivial, the      *)
(* k-th power of u0 is congruent to 1.                                       *)
(* ------------------------------------------------------------------------- *)

let CARTIER_RING_DUAL_MODULE_MAP = prove
 (`!(r:A ring) (s:B ring) h d e i f v.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        algebra_homomorphism (r,s,s) (h,h) f /\
        v IN ring_carrier(cartier_ring (r,s) h (d,e))
        ==> dual_module_map (algebra_module (r,s) h) f v IN
            ring_carrier(cartier_ring (r,s) h (d,e)) /\
            !x. x IN ring_carrier s
                ==> dual_module_map (algebra_module (r,s) h) f v x = v(f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `f:B->B`] DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
             RESTRICTION]]);;

let CARTIER_RING_POW_NEAR_POINT =
  let lemma1 = RING_RULE
   `ring_sub c vs (ring_mul c u uk) =
    ring_add c (ring_sub c vs (ring_mul c u vk))
               (ring_mul c u (ring_sub c vk uk)):C`
  and lemma2 = RING_RULE
   `ring_sub r (ring_mul r ex u1) ex =
    ring_mul r ex (ring_sub r u1 (ring_1 r)):A` in
  prove
 (`!(r:A ring) (s:B ring) h d e i t m u0.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        t IN ring_carrier r /\
        u0 IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        ring_divides r (ring_pow r t m)
                       (ring_sub r (u0(ring_1 s)) (ring_1 r)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_divides r (ring_pow r t m)
                     (ring_sub r (u0(ring_mul s x y))
                                 (ring_mul r (u0 x) (u0 y))))
        ==> !k. ring_sub (cartier_ring (r,s) h (d,e))
                  (dual_module_map (algebra_module (r,s) h)
                    (group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                               (RESTRICTION (ring_carrier s) (\x. x)) k) u0)
                  (ring_pow (cartier_ring (r,s) h (d,e)) u0 k)
                IN cartier_value_filtration (r,s) h (d,e) t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool) /\
    algebra_homomorphism (r,s,r) (h,(\x. x)) (e:B->A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> (e:B->A) x IN ring_carrier r /\
            (h:A->B) (e x) IN ring_carrier s /\
            (d:B->(B#B->A)->bool) x IN
            ring_carrier(tensor_ring (r,s,s) (h,h))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `u0:B->A`]
    CARTIER_RING_CARRIER_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!x. x IN ring_carrier s
          ==> (u0:B->A) (h ((e:B->A) x)) = ring_mul r (e x) (u0(ring_1 s))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(e:B->A) x`; `ring_1 s:B`] th) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING_SUB_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f g x. x IN ring_carrier s
            ==> ring_1 (cartier_ring (r,s) h (d,e)) x = (e:B->A) x /\
                ring_mul (cartier_ring (r,s) h (d,e)) f g x =
                tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (f,g)
                  ((d:B->(B#B->A)->bool) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`; `g:B->A`; `x:B`]
      CARTIER_RING_OPERATIONS_APPLY) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[CONJUNCT1 th]
     (ASSUME `(u0:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e))`))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = hopf_point_group (r:A ring,s:B ring,s) (h,h) (d,e,i)` THEN
  STRIP_TAC THEN
  ABBREV_TAC `g0 = RESTRICTION (ring_carrier s) (\x:B. x)` THEN
  SUBGOAL_THEN `(g0:B->B) IN hopf_points (r,s,s) (h:A->B,h)` ASSUME_TAC THENL
   [EXPAND_TAC "g0" THEN ASM_SIMP_TAC[HOPF_POINTS_IDENTITY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. algebra_homomorphism (r,s,s) (h:A->B,h) (group_pow G (g0:B->B) k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:(B->B)group`; `g0:B->B`; `k:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_HOPF_POINTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`] CARTIER_VALUE_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `m:num` o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!k. dual_module_map (algebra_module (r,s) h)
          (group_pow G (g0:B->B) k) (u0:B->A) IN
        ring_carrier (cartier_ring (r,s) h (d,e)) /\
        !x. x IN ring_carrier s
            ==> dual_module_map (algebra_module (r,s) h)
                  (group_pow G g0 k) u0 x = u0(group_pow G g0 k x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CARTIER_RING_DUAL_MODULE_MAP THEN
    EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN ring_carrier (cartier_ring (r,s) h (d,e)) /\
          x IN ring_carrier s
          ==> (f:B->A) x IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`] CARTIER_RING_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `0`) THEN
    REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[group_pow; RESTRICTION; o_THM; RING_1] THEN
    MP_TAC(INST [`(e:B->A) x`,`ex:A`; `(u0:B->A)(ring_1 s)`,`u1:A`]
      lemma2) THEN
    ASM_SIMP_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "dual_module_map")) (concl th)
    then STRIP_ASSUME_TAC(SPEC `k:num` th) THEN
         STRIP_ASSUME_TAC(SPEC `SUC k` th)
    else failwith "") THEN
  ASSUME_TAC(SPEC `k:num` (ASSUME
   `!k. algebra_homomorphism (r,s,s) (h:A->B,h)
          (group_pow G (g0:B->B) k)`)) THEN
  ABBREV_TAC `gk = group_pow G (g0:B->B) k` THEN
  ABBREV_TAC
   `vk = dual_module_map (algebra_module (r:A ring,s:B ring) h)
           (gk:B->B) (u0:B->A)` THEN
  ABBREV_TAC `uk:B->A = ring_pow c u0 k` THEN
  ABBREV_TAC
   `vs = dual_module_map (algebra_module (r:A ring,s:B ring) h)
           (group_pow G (g0:B->B) (SUC k)) (u0:B->A)` THEN
  SUBGOAL_THEN `(uk:B->A) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "uk" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MP_TAC(INST [`u0:B->A`,`u:B->A`] (INST_TYPE [`:B->A`,`:C`] lemma1)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[group_pow] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  SUBGOAL_THEN
   `tensor_ring_lift (r,s,s,r) (h:A->B,h,(\x. x)) (u0,vk) =
    tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
     (dual_module_map (algebra_module (r,s) h) (g0:B->B) u0,vk)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN
    SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
             RESTRICTION] THEN
    EXPAND_TAC "g0" THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
    `h:A->B`; `ring_pow r (t:A) m`; `u0:B->A`; `g0:B->B`; `gk:B->B`]
    TENSOR_RING_LIFT_DUAL_DIVIDES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[IN_HOPF_POINTS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(d:B->(B#B->A)->bool) x`) THEN
  ASM_SIMP_TAC[]);;

let CARTIER_RING_POW_NEAR_ONE =
  let lemma = RING_RULE
   `ring_sub c uq (ring_1 c) =
    ring_sub c (ring_sub c v0 (ring_1 c)) (ring_sub c v0 uq):C` in
  prove
 (`!(r:A ring) (s:B ring) h d e i t m u0 k.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        t IN ring_carrier r /\
        u0 IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        ring_divides r (ring_pow r t m)
                       (ring_sub r (u0(ring_1 s)) (ring_1 r)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_divides r (ring_pow r t m)
                     (ring_sub r (u0(ring_mul s x y))
                                 (ring_mul r (u0 x) (u0 y)))) /\
        group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) k =
        group_id (hopf_point_group (r,s,s) (h,h) (d,e,i))
        ==> ring_sub (cartier_ring (r,s) h (d,e))
              (ring_pow (cartier_ring (r,s) h (d,e)) u0 k)
              (ring_1 (cartier_ring (r,s) h (d,e)))
            IN cartier_value_filtration (r,s) h (d,e) t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`; `m:num`; `u0:B->A`]
    CARTIER_RING_POW_NEAR_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `k:num` th) THEN MP_TAC(SPEC `0` th)) THEN
  ASM_REWRITE_TAC[group_pow; ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`] CARTIER_VALUE_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `m:num` o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
    `i:B->B`;
    `group_id (hopf_point_group (r:A ring,s:B ring,s) (h,h) (d,e,i))`;
    `u0:B->A`] CARTIER_RING_DUAL_MODULE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`hopf_point_group (r:A ring,s:B ring,s) (h,h) (d,e,i)`] GROUP_ID) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
      HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SIMP_TAC[IN_HOPF_POINTS];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ABBREV_TAC `c = cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
  ABBREV_TAC
   `v0 = dual_module_map (algebra_module (r:A ring,s:B ring) h)
           (group_id (hopf_point_group (r,s,s) (h,h) (d,e,i))) (u0:B->A)` THEN
  ABBREV_TAC `uq:B->A = ring_pow c u0 k` THEN
  SUBGOAL_THEN `(uq:B->A) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "uq" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(INST_TYPE [`:B->A`,`:C`] lemma) THEN ASM_REWRITE_TAC[RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A functional that is a point modulo t^(n + ee) is congruent modulo t^n    *)
(* to a p-th root of unity of the Cartier ring: its p-th power is 1 + p z    *)
(* with z in fl n, and it is divided by the p-th root of 1 + p z in          *)
(* 1 + fl n.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CARTIER_RING_PTH_ROOT_OF_UNITY_NEAR =
  let lemma1 = RING_RULE
   `ring_add c (ring_1 c) (ring_sub c uq (ring_1 c)) = uq:C`
  and lemma2 = RING_RULE
   `ring_sub c (ring_mul c u w) u =
    ring_mul c u (ring_sub c w (ring_1 c)):C` in
  prove
 (`!(r:A ring) (s:B ring) h d e i p t u ee n u0.
        integral_domain r /\ hopf_algebra (r,s) h (d,e,i) /\
        hopf_cocommutative (r,s) h d /\
        prime p /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        adically_complete r (ideal_generated r {t}) /\
        group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) p =
        group_id (hopf_point_group (r,s,s) (h,h) (d,e,i)) /\
        ee < (p - 1) * n /\
        u0 IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        ring_divides r (ring_pow r t (n + ee))
                       (ring_sub r (u0(ring_1 s)) (ring_1 r)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_divides r (ring_pow r t (n + ee))
                     (ring_sub r (u0(ring_mul s x y))
                                 (ring_mul r (u0 x) (u0 y))))
        ==> ?P. P IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
                ring_pow (cartier_ring (r,s) h (d,e)) P p =
                ring_1(cartier_ring (r,s) h (d,e)) /\
                ring_sub (cartier_ring (r,s) h (d,e)) P u0 IN
                cartier_value_filtration (r,s) h (d,e) t n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`; `n + ee`; `u0:B->A`; `p:num`]
    CARTIER_RING_POW_NEAR_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`] CARTIER_VALUE_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`; `p:num`; `u:A`; `ee:num`]
    CARTIER_VALUE_FILTRATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `t:A`]
    CARTIER_VALUE_FILTRATION_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m f. f IN cartier_value_filtration (r,s) h (d,e) t (m + ee)
          ==> ?q. q IN cartier_value_filtration (r,s) h (d,e) t m /\
                  ring_mul (cartier_ring (r,s) h (d,e))
                    (ring_of_num (cartier_ring (r,s) h (d,e)) p) q =
                  (f:B->A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTIER_VALUE_FILTRATION_DIVISION THEN
    MAP_EVERY EXISTS_TAC [`i:B->B`; `u:A`; `ee:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
  ABBREV_TAC
   `fl = cartier_value_filtration (r:A ring,s:B ring) h (d,e) t` THEN
  ABBREV_TAC `uq:B->A = ring_pow c u0 p` THEN
  SUBGOAL_THEN `(uq:B->A) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "uq" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`n:num`; `ring_sub c (uq:B->A) (ring_1 c)`] o check (fun th ->
     can (find_term is_exists) (concl th) &&
     not (can (find_term (fun t -> is_var t && fst(dest_var t) = "sq"))
              (concl th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(z:B->A) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_ideal; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:(B->A)ring`; `p:num`; `ee:num`; `fl:num->(B->A)->bool`;
                 `n:num`; `z:B->A`] RING_FILTRATION_PTH_ROOT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B->A` STRIP_ASSUME_TAC o
    CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  SUBGOAL_THEN `ring_pow c (ring_add c (ring_1 c) (y:B->A)) p = uq`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(INST_TYPE [`:B->A`,`:C`] lemma1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B->A) IN ring_carrier c /\ y IN fl 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ring_ideal; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPEC `fl:num->(B->A)->bool` SUBSET_CHAIN_ANTIMONO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`1`; `n:num`]) THEN
    ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    ASM_CASES_TAC `n = 0` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `ee < (p - 1) * n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:(B->A)ring`; `fl:num->(B->A)->bool`; `y:B->A`]
    RING_FILTRATION_UNIT_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul c (u0:B->A) w` THEN ASM_SIMP_TAC[RING_MUL] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW] THEN
    SUBST1_TAC(SYM(ASSUME
     `ring_pow c (ring_add c (ring_1 c) (y:B->A)) p = uq`)) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_ADD; RING_1; RING_POW_ONE];
    MP_TAC(INST [`u0:B->A`,`u:B->A`] (INST_TYPE [`:B->A`,`:C`] lemma2)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Cartier ring of s (x) s. The transposes of the Hopf algebra maps      *)
(* [f,g]: s (x) s -> s are ring homomorphisms from the Cartier ring of s     *)
(* to that of s (x) s, and the product (ph o a1) * (ps o a2) of the          *)
(* transposes along the two axes is the functional [ph,ps].                  *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_CARTIER_DUAL_MAP_LIFT = prove
 (`!(r:A ring) (s:B ring) h d e i f g.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        hopf_homomorphism (r,s,s) (h,h) (d,d) f /\
        hopf_homomorphism (r,s,s) (h,h) (d,d) g
        ==> ring_homomorphism
             (cartier_ring (r,s) h (d,e),
              cartier_ring (r,tensor_ring (r,s,s) (h,h))
                (tensor_ring_inl (r,s,s) (h,h) o h)
                (hopf_tensor_comul (r,s,s) (h,h) (d,d),
                 hopf_tensor_counit (r,s,s) (h,h) (e,e)))
             (dual_module_map
               (algebra_module (r,tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_lift (r,s,s,s) (h,h,h) (f,g)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `s:B ring`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`; `h:A->B`;
    `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `hopf_tensor_counit (r:A ring,s:B ring,s) (h,h) (e,e)`;
    `hopf_tensor_antipode (r:A ring,s:B ring,s) (h,h) (i,i)`;
    `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h,h,h) (f,g)`]
    ALGEBRA_HOMOMORPHISM_CARTIER_DUAL_MAP) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[algebra_homomorphism]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
      HOPF_ALGEBRA_TENSOR_RING) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC HOPF_COCOMMUTATIVE_TENSOR_RING THEN
    MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`; `e:B->A`; `i:B->B`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HOPF_HOMOMORPHISM_TENSOR_RING_LIFT THEN
    MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`; `e:B->A`; `i:B->B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[hopf_algebra]]);;

let CARTIER_RING_MUL_DUAL_MAP_AXES = prove
 (`!(r:A ring) (s:B ring) h d e i ph ps z.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ph IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        ps IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> ring_mul
             (cartier_ring (r,tensor_ring (r,s,s) (h,h))
                (tensor_ring_inl (r,s,s) (h,h) o h)
                (hopf_tensor_comul (r,s,s) (h,h) (d,d),
                 hopf_tensor_counit (r,s,s) (h,h) (e,e)))
             (dual_module_map
               (algebra_module (r,tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),h o e)) ph)
             (dual_module_map
               (algebra_module (r,tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_lift (r,s,s,s) (h,h,h) (h o e,(\x. x))) ps) z =
            tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (ph,ps) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool) /\
    algebra_homomorphism (r,s,r) (h,(\x. x)) (e:B->A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th])) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_ALGEBRA_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_COCOMMUTATIVE_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_TENSOR_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s) (h:A->B,h) (h o (e:B->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `(h:A->B) o (e:B->A)`]
    TENSOR_RING_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `(h:A->B) o (e:B->A)`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `hopf_tensor_counit (r:A ring,s:B ring,s) (h,h) (e,e)`;
    `hopf_tensor_antipode (r:A ring,s:B ring,s) (h,h) (i,i)`;
    `dual_module_map
       (algebra_module (r,tensor_ring (r,s,s) (h,h))
                       (tensor_ring_inl (r,s,s) (h,h) o h))
       (tensor_ring_lift (r:A ring,s:B ring,s,s) (h,h,h) ((\x. x),h o e))
       (ph:B->A)`;
    `dual_module_map
       (algebra_module (r,tensor_ring (r,s,s) (h,h))
                       (tensor_ring_inl (r,s,s) (h,h) o h))
       (tensor_ring_lift (r:A ring,s:B ring,s,s) (h,h,h) (h o e,(\x. x)))
       (ps:B->A)`;
    `z:(B#B->A)->bool`] CARTIER_RING_OPERATIONS_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `s:B ring`; `s:B ring`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `h:A->B`; `h:A->B`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h,h,h) ((\x. x),h o e)`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h,h,h) (h o e,(\x. x))`;
    `ph:B->A`; `ps:B->A`] TENSOR_RING_LIFT_DUAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d) z`) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC HOPF_TENSOR_COMUL_AXES THEN
  EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A p-th root of unity P of the Cartier ring that is multiplicative modulo  *)
(* t^n, (p - 1) n > ee, is multiplicative. In the Cartier ring of s (x) s    *)
(* the functionals x (x) y |-> P(x y) and x (x) y |-> P(x) P(y) are the      *)
(* transpose of P along the multiplication and the product of the two        *)
(* transposes of P along the axes: p-th roots of unity, congruent modulo     *)
(* t^n because they are so at the pure tensors.                              *)
(* ------------------------------------------------------------------------- *)

let CARTIER_RING_PTH_ROOT_OF_UNITY_MULTIPLICATIVE = prove
 (`!(r:A ring) (s:B ring) h d e i p t u ee n P.
        integral_domain r /\ hopf_algebra (r,s) h (d,e,i) /\
        hopf_cocommutative (r,s) h d /\
        prime p /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        (!x. x IN ring_carrier r /\
             (!m. ring_divides r (ring_pow r t m) x) ==> x = ring_0 r) /\
        ee < (p - 1) * n /\
        P IN ring_carrier(cartier_ring (r,s) h (d,e)) /\
        ring_pow (cartier_ring (r,s) h (d,e)) P p =
        ring_1(cartier_ring (r,s) h (d,e)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_divides r (ring_pow r t n)
                     (ring_sub r (P(ring_mul s x y))
                                 (ring_mul r (P x) (P y))))
        ==> !x y. x IN ring_carrier s /\ y IN ring_carrier s
                  ==> P(ring_mul s x y) = ring_mul r (P x) (P y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_ALGEBRA_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_COCOMMUTATIVE_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `hopf_homomorphism (r,s,s) (h:A->B,h) (d,d) (\x:B. x) /\
    hopf_homomorphism (r,s,s) (h:A->B,h) (d,d) (h o (e:B->A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[HOPF_HOMOMORPHISM_IDENTITY] THEN
    MATCH_MP_TAC HOPF_HOMOMORPHISM_UNIT_COUNIT THEN
    EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`]
    RING_HOMOMORPHISM_CARTIER_DUAL_MAP_LIFT) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`\x:B. x`; `\x:B. x`] th) THEN
    MP_TAC(SPECL [`\x:B. x`; `(h:A->B) o (e:B->A)`] th) THEN
    MP_TAC(SPECL [`(h:A->B) o (e:B->A)`; `\x:B. x`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    TENSOR_RING_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[CONJUNCT1 th]
     (ASSUME `(P:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e))`))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `P:B->A`; `P:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
    DUAL_MODULE_MAP_MULTIPLICATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `P:B->A` o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `P:B->A`; `P:B->A`]
    CARTIER_RING_MUL_DUAL_MAP_AXES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `hopf_tensor_counit (r:A ring,s:B ring,s) (h,h) (e,e)`;
    `hopf_tensor_antipode (r:A ring,s:B ring,s) (h,h) (i,i)`; `t:A`]
    CARTIER_VALUE_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `hopf_tensor_counit (r:A ring,s:B ring,s) (h,h) (e,e)`;
    `hopf_tensor_antipode (r:A ring,s:B ring,s) (h,h) (i,i)`; `t:A`;
    `p:num`; `u:A`; `ee:num`] CARTIER_VALUE_FILTRATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `hopf_tensor_counit (r:A ring,s:B ring,s) (h,h) (e,e)`;
    `hopf_tensor_antipode (r:A ring,s:B ring,s) (h,h) (i,i)`; `t:A`]
    CARTIER_VALUE_FILTRATION_SEPARATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `hopf_tensor_counit (r:A ring,s:B ring,s) (h,h) (e,e)`;
    `hopf_tensor_antipode (r:A ring,s:B ring,s) (h,h) (i,i)`]
    CARTIER_RING_SUB_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `hopf_tensor_comul (r:A ring,s:B ring,s) (h,h) (d,d)`;
    `hopf_tensor_counit (r:A ring,s:B ring,s) (h,h) (e,e)`;
    `hopf_tensor_antipode (r:A ring,s:B ring,s) (h,h) (i,i)`]
    CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    DUAL_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  ABBREV_TAC `c = cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
  ABBREV_TAC
   `c2 = cartier_ring (r:A ring,tensor_ring (r,s:B ring,s) (h,h))
           (tensor_ring_inl (r,s,s) (h,h) o h)
           (hopf_tensor_comul (r,s,s) (h,h) (d,d),
            hopf_tensor_counit (r,s,s) (h,h) (e,e))` THEN
  SUBGOAL_THEN
   `!ph. ring_homomorphism (c,c2) ph
         ==> (ph:(B->A)->((B#B->A)->bool)->A) P IN ring_carrier c2 /\
             ring_pow c2 (ph P) p = ring_1 c2`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))) THEN
  ABBREV_TAC
   `fm = dual_module_map
          (algebra_module (r:A ring,tensor_ring (r,s:B ring,s) (h,h))
                          (tensor_ring_inl (r,s,s) (h,h) o h))
          (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x))) (P:B->A)` THEN
  ABBREV_TAC
   `f1 = dual_module_map
          (algebra_module (r:A ring,tensor_ring (r,s:B ring,s) (h,h))
                          (tensor_ring_inl (r,s,s) (h,h) o h))
          (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),h o e)) (P:B->A)` THEN
  ABBREV_TAC
   `f2 = dual_module_map
          (algebra_module (r:A ring,tensor_ring (r,s:B ring,s) (h,h))
                          (tensor_ring_inl (r,s,s) (h,h) o h))
          (tensor_ring_lift (r,s,s,s) (h,h,h) (h o e,(\x. x))) (P:B->A)` THEN
  ABBREV_TAC
   `fg:((B#B->A)->bool)->A = ring_mul c2 f1 f2` THEN
  SUBGOAL_THEN
   `(fg:((B#B->A)->bool)->A) IN ring_carrier c2 /\
    ring_pow c2 fg p = ring_1 c2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fg" THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_POW; RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h)))
        ==> ring_divides r (ring_pow r t n)
              (ring_sub c2 (fm:((B#B->A)->bool)->A) fg z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
      `algebra_module (r:A ring,s:B ring) h`; `ring_module (r:A ring)`;
      `ring_sub c2 (fm:((B#B->A)->bool)->A) fg`;
      `{w:A | ring_divides r (ring_pow r t n) w}`]
      MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO) THEN
    REWRITE_TAC[MODULE_RING_MODULE; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_pow r (t:A) n`]
        IDEAL_GENERATED_SING) THEN
      ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
      MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
      REWRITE_TAC[MODULE_TENSOR_MODULE] THEN ASM_SIMP_TAC[RING_SUB];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fm:((B#B->A)->bool)->A) = fg` MP_TAC THENL
   [MATCH_MP_TAC RING_FILTRATION_PTH_ROOTS_OF_UNITY_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`c2:(((B#B->A)->bool)->A)ring`; `p:num`; `ee:num`;
      `cartier_value_filtration
         (r:A ring,tensor_ring (r,s:B ring,s) (h,h))
         (tensor_ring_inl (r,s,s) (h,h) o h)
         (hopf_tensor_comul (r,s,s) (h,h) (d,d),
          hopf_tensor_counit (r,s,s) (h,h) (e,e)) t`;
      `n:num`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_CARTIER_VALUE_FILTRATION] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th ->
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      MP_TAC(AP_THM th
       `module_tensor r (algebra_module (r:A ring,s:B ring) h,
                         algebra_module (r,s) h) x y`)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma: a linear functional u0 on s that is a point modulo     *)
(* t^(n + ee) is congruent modulo t^n to exactly one point, for              *)
(* (p - 1) n > ee. The p-th root of unity P close to u0 is multiplicative    *)
(* by the last theorem; P(1) = 1 because P(1) is an idempotent congruent     *)
(* to 1; uniqueness is HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME.             *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_LIFT_KILLED_BY_PRIME =
  let lemma1 = RING_RULE
   `ring_sub r pxy (ring_mul r px py) =
    ring_sub r
     (ring_add r (ring_sub r pxy uxy) (ring_sub r uxy (ring_mul r ux uy)))
     (ring_add r (ring_mul r (ring_sub r px ux) py)
                 (ring_mul r ux (ring_sub r py uy))):A`
  and lemma2 = RING_RULE
   `ring_sub r px qx = ring_sub r (ring_sub r px ux) (ring_sub r qx ux):A`
  and lemma3 = RING_RULE
   `a = ring_mul r a a
    ==> ring_sub r a (ring_1 r) =
        ring_neg r (ring_mul r (ring_sub r a (ring_1 r))
                               (ring_sub r a (ring_1 r))):A`
  and lemma4 = RING_RULE
   `ring_sub r a (ring_1 r) =
    ring_add r (ring_sub r a u1) (ring_sub r u1 (ring_1 r)):A` in
  prove
 (`!(r:A ring) (s:B ring) h d e i p t u ee n u0.
        integral_domain r /\ hopf_algebra (r,s) h (d,e,i) /\
        hopf_cocommutative (r,s) h d /\
        prime p /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        adically_complete r (ideal_generated r {t}) /\
        group_pow (hopf_point_group (r,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) p =
        group_id (hopf_point_group (r,s,s) (h,h) (d,e,i)) /\
        ee < (p - 1) * n /\
        u0 IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        ring_sub r (u0(ring_1 s)) (ring_1 r) IN
        ideal_generated r {ring_pow r t (n + ee)} /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_sub r (u0(ring_mul s x y))
                              (ring_mul r (u0 x) (u0 y)) IN
                   ideal_generated r {ring_pow r t (n + ee)})
        ==> ?!P. P IN hopf_points (r,s,r) (h,(\x. x)) /\
                 !x. x IN ring_carrier s
                     ==> ring_sub r (P x) (u0 x) IN
                         ideal_generated r {ring_pow r t n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m x. x IN ideal_generated r {ring_pow r (t:A) m} <=>
          ring_divides r (ring_pow r t m) x`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
             LABEL_TAC "ideal" th)
  THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`] RING_PRINCIPAL_FILTRATION_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `ee < (p - 1) * n` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_divides r (ring_pow r (t:A) (n + ee)) x
        ==> ring_divides r (ring_pow r t n) x`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] RING_DIVIDES_TRANS) THEN
    MATCH_MP_TAC RING_DIVIDES_POW_LE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[GSYM(CONJUNCT1 th)]
     (ASSUME
       `(u0:B->A) IN
        group_carrier(FST(dual_module r (algebra_module (r,s) h)))`))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING_SUB_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(cartier_ring (r,s) h (d,e))
        ==> (f:B->A) IN EXTENSIONAL (ring_carrier s) /\
            (!x. x IN ring_carrier s ==> f x IN ring_carrier r) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                   ==> f(ring_add s x y) = ring_add r (f x) (f y)) /\
            (!a x. a IN ring_carrier r /\ x IN ring_carrier s
                   ==> f(ring_mul s ((h:A->B) a) x) = ring_mul r a (f x))`
  (LABEL_TAC "lin") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `f:B->A`]
      CARTIER_RING_CARRIER_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`P:B->A`; `Q:B->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
      `i:B->B`; `p:num`; `t:A`; `u:A`; `ee:num`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:B->A) x IN ring_carrier r /\ (Q:B->A) x IN ring_carrier r /\
      (u0:B->A) x IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(INST [`(P:B->A) x`,`px:A`; `(Q:B->A) x`,`qx:A`;
                 `(u0:B->A) x`,`ux:A`] lemma2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `p:num`; `t:A`; `u:A`; `ee:num`;
                 `n:num`; `u0:B->A`] CARTIER_RING_PTH_ROOT_OF_UNITY_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P:B->A` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> (P:B->A) x IN ring_carrier r /\ (u0:B->A) x IN ring_carrier r`
  ASSUME_TAC THENL
   [USE_THEN "lin" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME
       `(P:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e))`)) THEN
      MP_TAC(MATCH_MP th (ASSUME
       `(u0:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e))`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> ring_divides r (ring_pow r t n)
              (ring_sub r ((P:B->A) x) (u0 x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT2 o
      GEN_REWRITE_RULE I [IN_CARTIER_VALUE_FILTRATION]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier s /\ y IN ring_carrier s
          ==> (P:B->A)(ring_mul s x y) = ring_mul r (P x) (P y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARTIER_RING_PTH_ROOT_OF_UNITY_MULTIPLICATIVE THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `p:num`; `t:A`;
      `u:A`; `ee:num`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(INST
     [`(P:B->A)(ring_mul s x y)`,`pxy:A`; `(P:B->A) x`,`px:A`;
      `(P:B->A) y`,`py:A`; `(u0:B->A)(ring_mul s x y)`,`uxy:A`;
      `(u0:B->A) x`,`ux:A`; `(u0:B->A) y`,`uy:A`] lemma1) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_ADD THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_RMUL; RING_DIVIDES_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:B->A)(ring_1 s) = ring_1 r` ASSUME_TAC THENL
   [ABBREV_TAC `a = (P:B->A)(ring_1 s)` THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ring_mul r a a = a`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_1] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`ring_1 s:B`; `ring_1 s:B`] o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 2 &&
          is_eq(rand(snd(strip_forall(concl th)))))) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_divides r (ring_pow r t n) (ring_sub r (a:A) (ring_1 r))`
    ASSUME_TAC THENL
     [MP_TAC(INST [`(u0:B->A)(ring_1 s)`,`u1:A`] lemma4) THEN
      ASM_SIMP_TAC[RING_1] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPEC `ring_1 s:B` (ASSUME
       `!x. x IN ring_carrier s
            ==> ring_divides r (ring_pow r t n)
                  (ring_sub r ((P:B->A) x) (u0 x))`)) THEN
      REWRITE_TAC[RING_1] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ring_divides r (ring_pow r t m) (ring_sub r (a:A) (ring_1 r))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [ASM_SIMP_TAC[ring_pow; RING_DIVIDES_1; RING_SUB; RING_1];
        ALL_TAC] THEN
      MP_TAC lemma3 THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_DIVIDES_NEG THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow r (t:A) (m + n)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIVIDES_POW_LE THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        ASM_SIMP_TAC[RING_POW_ADD] THEN MATCH_MP_TAC RING_DIVIDES_MUL2 THEN
        ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
       `!x:A. (!m. ring_divides r (ring_pow r t m) x) ==> x = ring_0 r`)) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism; RING_HOMOMORPHISM] THEN
  USE_THEN "lin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(P:B->A) IN ring_carrier(cartier_ring (r,s) h (d,e))`))) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) b IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:A`; `ring_1 s:B`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> t = `h:A->B`)) (concl th) &&
    length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The two lifting statements over a base ring: s a Hopf algebra over r0     *)
(* with [p] trivial, and r an r0-algebra that is a domain with               *)
(* p = uu t^ee. The points of s in r are the points of the base change       *)
(* s (x) r over r, and an r0-linear map u0: s -> r is the functional         *)
(* [u0,id] on s (x) r.                                                       *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME_ALGEBRA =
  let lemma = prove
   (`!f:A->D. (\x. x) o f = f`,
    REWRITE_TAC[FUN_EQ_THM; o_THM]) in
  prove
 (`!(r0:A ring) (s:B ring) (r:D ring) h u d e i p t uu ee n P Q.
        integral_domain r /\ hopf_algebra (r0,s) h (d,e,i) /\
        hopf_cocommutative (r0,s) h d /\ ring_homomorphism(r0,r) u /\
        prime p /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
        ring_unit r uu /\
        ring_of_num r p = ring_mul r uu (ring_pow r t ee) /\
        (!x. x IN ring_carrier r /\
             (!m. x IN ideal_generated r {ring_pow r t m})
             ==> x = ring_0 r) /\
        group_pow (hopf_point_group (r0,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) p =
        group_id (hopf_point_group (r0,s,s) (h,h) (d,e,i)) /\
        ee < (p - 1) * n /\
        P IN hopf_points (r0,s,r) (h,u) /\
        Q IN hopf_points (r0,s,r) (h,u) /\
        (!x. x IN ring_carrier s
             ==> ring_sub r (P x) (Q x) IN
                 ideal_generated r {ring_pow r t n})
        ==> P = Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r0,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN hopf_points (r0,s,r) (h:A->B,u:A->D)
        ==> RESTRICTION (ring_carrier(tensor_ring (r0,s,r) (h,u)))
              (tensor_ring_lift (r0,s,r,r) (h,u,u) (f,(\x. x))) IN
            hopf_points (r,tensor_ring (r0,s,r) (h,u),r)
                        (tensor_ring_inr (r0,s,r) (h,u),(\x. x)) /\
            (!x. x IN ring_carrier s
                 ==> RESTRICTION (ring_carrier(tensor_ring (r0,s,r) (h,u)))
                       (tensor_ring_lift (r0,s,r,r) (h,u,u) (f,(\x. x)))
                       (tensor_ring_inl (r0,s,r) (h,u) x) = f x) /\
            (!y. y IN ring_carrier r
                 ==> RESTRICTION (ring_carrier(tensor_ring (r0,s,r) (h,u)))
                       (tensor_ring_lift (r0,s,r,r) (h,u,u) (f,(\x. x)))
                       (tensor_ring_inr (r0,s,r) (h,u) y) = y)`
  (LABEL_TAC "lift") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_HOPF_POINTS] THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[lemma]
     (ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `r:D ring`; `h:A->B`;
              `u:A->D`; `\x:D. x`; `f:B->D`]
       TENSOR_RING_LIFT_BASE_CHANGE)) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `r:D ring`; `h:A->B`;
                   `u:A->D`; `u:A->D`; `f:B->D`; `\x:D. x`]
      TENSOR_RING_LIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)] THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `tensor_ring_inl (r0:A ring,s:B ring,r:D ring) (h,u) x IN
        ring_carrier(tensor_ring (r0,s,r) (h,u))`
      (fun th -> ASM_SIMP_TAC[RESTRICTION; th]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `tensor_ring_inr (r0:A ring,s:B ring,r:D ring) (h,u) y IN
        ring_carrier(tensor_ring (r0,s,r) (h,u))`
      (fun th -> ASM_SIMP_TAC[RESTRICTION; th]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  USE_THEN "lift" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(P:B->D) IN hopf_points (r0,s,r) (h:A->B,u:A->D)`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(Q:B->D) IN hopf_points (r0,s,r) (h:A->B,u:A->D)`))) THEN
  ABBREV_TAC
   `pl = RESTRICTION (ring_carrier(tensor_ring (r0,s,r) (h,u)))
           (tensor_ring_lift (r0:A ring,s:B ring,r:D ring,r) (h,u,u)
              (P,(\x. x)))` THEN
  ABBREV_TAC
   `ql = RESTRICTION (ring_carrier(tensor_ring (r0,s,r) (h,u)))
           (tensor_ring_lift (r0:A ring,s:B ring,r:D ring,r) (h,u,u)
              (Q,(\x. x)))` THEN
  SUBGOAL_THEN `(pl:((B#D->A)->bool)->D) = ql` ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_POINTS_CONGRUENT_EQ_KILLED_BY_PRIME THEN
    MAP_EVERY EXISTS_TAC
     [`r:D ring`; `tensor_ring (r0:A ring,s:B ring,r:D ring) (h,u)`;
      `tensor_ring_inr (r0:A ring,s:B ring,r:D ring) (h,u)`;
      `base_change_comul (r0:A ring,s:B ring,r:D ring) (h,u) d`;
      `base_change_counit (r0:A ring,s:B ring,r:D ring) (h,u) e`;
      `base_change_antipode (r0:A ring,s:B ring,r:D ring) (h,u) i`;
      `p:num`; `t:D`; `uu:D`; `ee:num`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_ALGEBRA_BASE_CHANGE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOPF_COCOMMUTATIVE_BASE_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOPF_GENERIC_POINT_POW_BASE_CHANGE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC TENSOR_RING_HOMOMORPHISMS_CONGRUENT THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_SUB_REFL;
                   IN_RING_IDEAL_0] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier (s:B ring)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_HOPF_POINTS];
    ASM_SMT_TAC[IN_HOPF_POINTS];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `(pl:((B#D->A)->bool)->D) = ql`
      then MP_TAC(AP_THM th
            `tensor_ring_inl (r0:A ring,s:B ring,r:D ring) (h,u) (x:B)`)
      else failwith "") THEN
    ASM_SIMP_TAC[]]);;

let HOPF_POINTS_LIFT_KILLED_BY_PRIME_ALGEBRA =
  let lemma = prove
   (`!f:A->D. (\x. x) o f = f`,
    REWRITE_TAC[FUN_EQ_THM; o_THM]) in
  prove
 (`!(r0:A ring) (s:B ring) (r:D ring) h u d e i p t uu ee n u0.
        integral_domain r /\ hopf_algebra (r0,s) h (d,e,i) /\
        hopf_cocommutative (r0,s) h d /\ ring_homomorphism(r0,r) u /\
        prime p /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
        ring_unit r uu /\
        ring_of_num r p = ring_mul r uu (ring_pow r t ee) /\
        adically_complete r (ideal_generated r {t}) /\
        group_pow (hopf_point_group (r0,s,s) (h,h) (d,e,i))
                  (RESTRICTION (ring_carrier s) (\x. x)) p =
        group_id (hopf_point_group (r0,s,s) (h,h) (d,e,i)) /\
        ee < (p - 1) * n /\
        module_homomorphism r0
          (algebra_module (r0,s) h,algebra_module (r0,r) u) u0 /\
        ring_sub r (u0(ring_1 s)) (ring_1 r) IN
        ideal_generated r {ring_pow r t (n + ee)} /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> ring_sub r (u0(ring_mul s x y))
                              (ring_mul r (u0 x) (u0 y)) IN
                   ideal_generated r {ring_pow r t (n + ee)})
        ==> ?P. P IN hopf_points (r0,s,r) (h,u) /\
                !x. x IN ring_carrier s
                    ==> ring_sub r (P x) (u0 x) IN
                        ideal_generated r {ring_pow r t n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r0,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (u0:B->D) x IN ring_carrier r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r0:A ring`; `algebra_module (r0:A ring,s:B ring) h`;
      `algebra_module (r0:A ring,r:D ring) u`; `u0:B->D`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`;
                 `u0:B->D`] TENSOR_RING_LIFT_LINEAR_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `h:A->B`; `u:A->D`;
                 `u0:B->D`; `ideal_generated r {ring_pow r (t:D) (n + ee)}`]
    TENSOR_RING_LIFT_LINEAR_NEAR_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:D ring`; `tensor_ring (r0:A ring,s:B ring,r:D ring) (h,u)`;
    `tensor_ring_inr (r0:A ring,s:B ring,r:D ring) (h,u)`;
    `base_change_comul (r0:A ring,s:B ring,r:D ring) (h,u) d`;
    `base_change_counit (r0:A ring,s:B ring,r:D ring) (h,u) e`;
    `base_change_antipode (r0:A ring,s:B ring,r:D ring) (h,u) i`;
    `p:num`; `t:D`; `uu:D`; `ee:num`; `n:num`;
    `tensor_ring_lift (r0:A ring,s:B ring,r:D ring,r) (h,u,u)
       (u0,(\x. x))`] HOPF_POINTS_LIFT_KILLED_BY_PRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_ALGEBRA_BASE_CHANGE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOPF_COCOMMUTATIVE_BASE_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOPF_GENERIC_POINT_POW_BASE_CHANGE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `pl:((B#D->A)->bool)->D` STRIP_ASSUME_TAC o
      CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM])] THEN
  EXISTS_TAC
   `RESTRICTION (ring_carrier s)
      ((pl:((B#D->A)->bool)->D) o
       tensor_ring_inl (r0:A ring,s:B ring,r:D ring) (h,u))` THEN
  CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[lemma]
     (ISPECL [`r0:A ring`; `s:B ring`; `r:D ring`; `r:D ring`; `h:A->B`;
              `u:A->D`; `\x:D. x`] HOPF_POINTS_BASE_CHANGE)) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o SPEC `pl:((B#D->A)->bool)->D` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `tensor_ring_inl (r0:A ring,s:B ring,r:D ring) (h,u) (x:B)`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[tensor_ring_inl] THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID]]);;

the_interface := hopf_point_lifting_saved_interface;;
type_invention_error := hopf_point_lifting_saved_tie;;
