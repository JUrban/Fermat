(* ========================================================================= *)
(* Iterates of Frobenius as multiplication maps: let k be an algebraically   *)
(* closed field of prime characteristic p, q = p^d with d > 0, and E a curve *)
(* over k with nonzero discriminant whose coefficients are fixed by x ->     *)
(* x^q. If E(k) has no point of order p, then some iterate (n > 0) of the    *)
(* q-power Frobenius map on E(k) is multiplication by an integer a. The      *)
(* proof writes the x-coordinate of [q]P as c0 x^(q^2) + c1, so that [q] is  *)
(* an affine map composed with the square of Frobenius.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 14 theorems of this file are kept.   *)

needs "Elliptic/ecmorph.ml";;
needs "FLT/ecdivdeg.ml";;

(* ------------------------------------------------------------------------- *)
(* Group-theoretic helpers: torsion-freeness for prime powers and two        *)
(* homomorphisms agreeing up to sign.                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMS_ALL_EQ_OR_ALL_INV = prove
 (`!(G:A group) f h.
        abelian_group G /\ group_homomorphism (G,G) f /\
        group_homomorphism (G,G) h /\
        (!x. x IN group_carrier G ==> f x = h x \/ f x = group_inv G (h x))
        ==> (!x. x IN group_carrier G ==> f x = h x) \/
            (!x. x IN group_carrier G ==> f x = group_inv G (h x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_CASES_TAC `!x:A. x IN group_carrier G ==> (f:A->A) x = h x` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:A->A) a = group_inv G (h a) /\
                ~(group_inv G ((h:A->A) a) = h a)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) b = h b \/ f b = group_inv G ((h:A->A) b)`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:A->A)(group_mul G a b) = (h:A->A)(group_mul G a b) \/
    f(group_mul G a b) = group_inv G (h(group_mul G a b))`
  MP_TAC THENL [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_RCANCEL; GROUP_INV] THEN
  SUBGOAL_THEN `group_mul (G:A group) (group_inv G ((h:A->A) b))
                  (group_inv G (h a)) =
                group_mul G (group_inv G (h a)) (group_inv G (h b))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[abelian_group; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Points over a given x-coordinate, iterates of the Frobenius map and the   *)
(* x-coordinate of [q]P.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_ALGCLOSED_X_POINT = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A).
    algebraically_closed_field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
    ==> ?y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f a1 x) (a3:A)`;
    `ring_add f (ring_pow f x (3:num))
      (ring_add f (ring_mul f a2 (ring_pow f x (2:num)))
                  (ring_add f (ring_mul f a4 x) (a6:A)))`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:A` THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && free_in `y:A` (concl th))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN RING_TAC);;

let EC_GROUP_SAME_X = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 x y1 y2.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y2))
        ==> SOME(x,y2) = SOME(x,y1) \/
            SOME(x,y2) = group_inv(ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y1))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_GROUP; ec_neg; option_INJ; PAIR_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y1:A`; `y2:A`] EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  POP_ASSUM MP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  W(fun (asl,w) -> MATCH_ACCEPT_TAC (RING_RULE w) ORELSE
    (MATCH_MP_TAC (RING_RULE w) THEN ASM_SIMP_TAC[RING_MUL; RING_ADD])));;
