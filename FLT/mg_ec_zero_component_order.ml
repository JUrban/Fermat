(* ========================================================================= *)
(* The points of a nodal cubic over a finite field, and the order of a       *)
(* rational torsion point in the zero component at a multiplicative prime.   *)
(*                                                                           *)
(* Let f be a field of prime characteristic, q a power of it, and            *)
(*                                                                           *)
(*        y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6                     *)
(*                                                                           *)
(* a Weierstrass cubic whose coefficients are fixed by z |-> z^q, with a     *)
(* singular point (x0,y0) at which b2 + 12 x0 is not 0 (a node). Then        *)
(* there is n, equal to q - 1 or to q + 1, such that n P = O for every       *)
(* nonsingular point P whose coordinates are fixed by z |-> z^q              *)
(* (EC_NODE_QFROB_FIXED_POW): the points over the field with q elements      *)
(* form a group of exponent dividing q - 1 (the tangents at the node are     *)
(* defined over that field) or q + 1 (they are conjugate).                   *)
(*                                                                           *)
(* The proof. A singular point of a Weierstrass cubic is unique              *)
(* (EC_SINGULAR_POINT_UNIQUE), so it is fixed by every endomorphism of the   *)
(* field that fixes the coefficients (EC_SINGULAR_POINT_FIXED), and the      *)
(* translation that moves it to the origin keeps the fixed points. For       *)
(* y^2 + a1 x y = x^3 + a2 x^2 with tangent slopes al, be in the field       *)
(* (al + be = -a1, al be = -a2) the map (x,y) |-> (y - al x) / (y - be x)    *)
(* is an isomorphism onto the unit group (ZCB_NODE_SPLIT_ISO). An            *)
(* endomorphism s of the field that fixes a1 and a2 fixes the two slopes     *)
(* or swaps them (EC_NODE_SLOPES_PERMUTED), so it fixes the image u of       *)
(* every fixed point, or s(u) u = 1 for every fixed point                    *)
(* (EC_NODE_UNIT_FIXED_OR_INVERTED). For s = (z |-> z^q) this reads          *)
(* u^(q - 1) = 1 or u^(q + 1) = 1 (EC_NODE_SPLIT_QFROB_FIXED_POW). The       *)
(* slopes exist over an algebraically closed field                           *)
(* (EC_NODE_QFROB_FIXED_POW_ALGCLOSED), and a field embeds into one.         *)
(*                                                                           *)
(* The application (EC_ZERO_COMPONENT_RATIONAL_ORDER_DIVIDES). Let W be a    *)
(* Weierstrass equation over the integers with nonzero discriminant, l a     *)
(* prime of multiplicative reduction (l divides the discriminant and not     *)
(* c4), and Q a point fixed by the Galois group of the rationals, of order   *)
(* prime to l, in the zero component at a place over l. Then the order of    *)
(* Q divides l - 1 or l + 1. Indeed Q is integral at the place               *)
(* (EC_TORSION_INTEGRAL_COPRIME); its reduction is a nonsingular point of    *)
(* the reduced cubic with coordinates in the prime field                     *)
(* (VALUATION_RESIDUE_PRIME_SUBFIELD_FROBENIUS); the reduced cubic has a     *)
(* node (EC_CRITICAL_CENTRE_EXISTS, MRB_REDUCED_NODE); so n times the        *)
(* reduction is O for n = l - 1 or n = l + 1. Then n Q reduces to O          *)
(* (MRB_VREDUCE_POW), and it is a torsion point of the zero component of     *)
(* order prime to l, so n Q = O (FRD_ZERO_TORSION_INJECTIVE). The primes 2   *)
(* and 3 are not excluded anywhere. The case of a point of prime order p     *)
(* other than l is EC_ZERO_COMPONENT_RATIONAL_PRIME_ORDER_DIVIDES.           *)
(*                                                                           *)
(* Numeral priorities: int, then num on top, pinned after the needs line;    *)
(* the interface and the type invention flag of the caller are restored at   *)
(* the end.                                                                  *)
(* ========================================================================= *)

let mg_ec_zero_component_order_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Elliptic/ecfrey2.ml";;
type_invention_error := true;;

let mg_ec_zero_component_order_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Groups, fields and the Frobenius endomorphism.                            *)
(* ------------------------------------------------------------------------- *)

(* A monomorphism of groups reflects the relations x^n = 1.                  *)

let GROUP_MONOMORPHISM_POW_EQ_ID = prove
 (`!G H (f:A->B) x n.
        group_monomorphism(G,H) f /\ x IN group_carrier G
        ==> (group_pow H (f x) n = group_id H <=>
             group_pow G x n = group_id G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_MONOMORPHISM_ALT_EQ] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW]);;

(* In a field (w / u) (u / w) = 1 for u, w not 0.                            *)

let FIELD_DIV_SWAP_MUL_EQ_1 = prove
 (`!f u w:A.
        field f /\ u IN ring_carrier f /\ w IN ring_carrier f /\
        ~(u = ring_0 f) /\ ~(w = ring_0 f)
        ==> ring_mul f (ring_div f w u) (ring_div f u w) = ring_1 f`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* A nonzero element of a field with t^q = t has t^(q - 1) = 1.              *)

let FIELD_POW_FIXED_PRED = prove
 (`!f (t:A) q.
        field f /\ t IN ring_carrier f /\ ~(t = ring_0 f) /\
        ring_pow f t q = t /\ ~(q = 0)
        ==> ring_pow f t (q - 1) = ring_1 f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `t:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(q = 0) ==> SUC(q - 1) = q`]);;

(* In an integral domain, if x b = a with b not 0 and the n-th power map     *)
(* fixes a and b, then it fixes x.                                           *)

let INTEGRAL_DOMAIN_POW_FIXED_CANCEL = prove
 (`!r (x:A) a b n.
        integral_domain r /\ x IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ ~(b = ring_0 r) /\
        ring_mul r x b = a /\ ring_pow r a n = a /\ ring_pow r b n = b
        ==> ring_pow r x n = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `b:A`] THEN ASM_SIMP_TAC[RING_POW] THEN
  SUBGOAL_THEN
   `ring_pow r (ring_mul r x b) n =
    ring_mul r (ring_pow r x n) (ring_pow r b n):A`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* The q-th power map, q a power of the prime characteristic, is an          *)
(* endomorphism of the ring; it fixes the image of the integers.             *)

let RING_HOMOMORPHISM_FROBENIUS_EXP = prove
 (`!(r:A ring) q.
        prime(ring_char r) /\ (?e. q = ring_char r EXP e)
        ==> ring_homomorphism(r,r) (\z. ring_pow r z q) /\ ~(q = 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:num` SUBST1_TAC)) THEN
  REWRITE_TAC[EXP_EQ_0; GSYM ring_endomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_ENDOMORPHISM_FROBENIUS_ITERATE THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[PRIME_0]]);;

let RING_POW_RING_OF_INT_CHAR_EXP = prove
 (`!(r:A ring) e n.
        prime(ring_char r)
        ==> ring_pow r (ring_of_int r n) (ring_char r EXP e) =
            ring_of_int r n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:num` o
    MATCH_MP RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
  REWRITE_TAC[ring_endomorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The singular point of a Weierstrass cubic.                                *)
(* ------------------------------------------------------------------------- *)

(* From |- ring_homomorphism(r,r') h and asms |- s = t, an equation between  *)
(* ring expressions of r, the image equation under h is added to the         *)
(* assumptions (the atoms must be known to lie in the carrier of r).         *)

let RING_HOM_EQ_IMAGE_TAC (hth:thm) (eth:thm) : tactic =
  let s,t = dest_eq(concl eth) in
  let th1 = RING_HOMOMORPHISM_IMAGE_RULE hth s
  and th2 = RING_HOMOMORPHISM_IMAGE_RULE hth t in
  ASSUME_TAC(TRANS (TRANS (SYM th1) (AP_TERM (rand(concl hth)) eth)) th2);;

(* A ring homomorphism carries a singular point of a cubic to a singular     *)
(* point of the image cubic.                                                 *)

let EC_SINGULAR_POINT_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~ec_points(k,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_curve(k',h a1,h a2,h a3,h a4,h a6) (SOME(h x,h y)) /\
            ~ec_points(k',h a1,h a2,h a3,h a4,h a6) (SOME(h x,h y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_TAC THEN
  UNDISCH_TAC `~ec_points(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` THEN
  ASM_REWRITE_TAC[ec_points] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun eth ->
    if is_eq(concl eth)
    then RING_HOM_EQ_IMAGE_TAC
          (ASSUME `ring_homomorphism(k,k') (h:A->B)`) eth
    else ALL_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* The translation by a point, as a change of variables.                     *)

let EC_COV_POINT_TRANSLATE = prove
 (`!f x0 y0 x y:A.
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ring_1 f,x0,ring_0 f,y0) (SOME(x,y)) =
            SOME(ring_sub f x x0,ring_sub f y y0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov_point; ring_div; RING_POW_ONE; RING_INV_1;
              option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_SUB; RING_MUL_LZERO; RING_SUB_RZERO]);;

(* A Weierstrass cubic over a field has at most one singular point: moved    *)
(* to the origin the cubic is y^2 + a1 x y = x^3 + c x^2, whose only         *)
(* singular point is the origin.                                             *)

let EC_SINGULAR_POINT_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x1 y1:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x1,y1))
        ==> x1 = x0 /\ y1 = y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier f /\ y0 IN ring_carrier f /\
    x1 IN ring_carrier f /\ y1 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_SINGULAR_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 f:A`; `x0:A`; `ring_0 f:A`; `y0:A`; `x1:A`; `y1:A`]
    EC_COV_POINTS_EQ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 f:A`; `x0:A`; `ring_0 f:A`; `y0:A`;
                 `SOME(x1:A,y1:A)`] EC_COV_CURVE) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL; EC_COV_POINT_TRANSLATE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`;
                 `ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A`;
                 `ring_sub f x1 x0:A`; `ring_sub f y1 y0:A`]
    ZCB_NODE_POINTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* Hence the singular point is fixed by every endomorphism of the field      *)
(* that fixes the coefficients.                                              *)

let EC_SINGULAR_POINT_FIXED = prove
 (`!f (s:A->A) a1 a2 a3 a4 a6 x0 y0.
        field f /\ ring_homomorphism(f,f) s /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        s a1 = a1 /\ s a2 = a2 /\ s a3 = a3 /\ s a4 = a4 /\ s a6 = a6 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> s x0 = x0 /\ s y0 = y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_SINGULAR_POINT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `s:A->A`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x0:A`; `y0:A`] EC_SINGULAR_POINT_MAP) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The node at the origin, y^2 + a1 x y = x^3 + a2 x^2, with tangent         *)
(* slopes al and be (al + be = -a1, al be = -a2), under an endomorphism      *)
(* of the field.                                                             *)
(* ------------------------------------------------------------------------- *)

(* Two elements with the sum and the product of the slopes are the slopes,   *)
(* in one order or the other.                                                *)

let EC_NODE_SLOPES_PERMUTED = prove
 (`!f a1 a2 al be sa sb:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        sa IN ring_carrier f /\ sb IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        ring_add f sa sb = ring_neg f a1 /\
        ring_mul f sa sb = ring_neg f a2
        ==> sa = al /\ sb = be \/ sa = be /\ sb = al`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f sa al) (ring_sub f sa be) = ring_0 f:A`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB; RING_SUB_EQ_0] THEN
  STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN ASM_REWRITE_TAC[] THEN
  RING_TAC);;

(* An endomorphism s of the field that fixes a1 and a2 fixes the unit        *)
(* (y - al x) / (y - be x) of every nonsingular point fixed by s, or         *)
(* inverts the unit of every such point.                                     *)

let EC_NODE_UNIT_FIXED_OR_INVERTED = prove
 (`!f (s:A->A) a1 a2 al be.
        field f /\ ring_homomorphism(f,f) s /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        s a1 = a1 /\ s a2 = a2
        ==> (!x y. ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f)
                    (SOME(x,y)) /\
                   s x = x /\ s y = y
                   ==> s(ring_div f (ring_sub f y (ring_mul f al x))
                                    (ring_sub f y (ring_mul f be x))) =
                       ring_div f (ring_sub f y (ring_mul f al x))
                                  (ring_sub f y (ring_mul f be x))) \/
            (!x y. ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f)
                    (SOME(x,y)) /\
                   s x = x /\ s y = y
                   ==> ring_mul f
                        (s(ring_div f (ring_sub f y (ring_mul f al x))
                                      (ring_sub f y (ring_mul f be x))))
                        (ring_div f (ring_sub f y (ring_mul f al x))
                                    (ring_sub f y (ring_mul f be x))) =
                       ring_1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->A) al IN ring_carrier f /\ s be IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY (fun tm ->
    RING_HOM_EQ_IMAGE_TAC (ASSUME `ring_homomorphism(f,f) (s:A->A)`)
                          (ASSUME tm))
   [`ring_add f al be = ring_neg f (a1:A)`;
    `ring_mul f al be = ring_neg f (a2:A)`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`;
                 `(s:A->A) al`; `(s:A->A) be`] EC_NODE_SLOPES_PERMUTED) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `s:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "div") THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`; `y:A`]
    ZCB_SPLIT_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "div" (MP_TAC o SPECL
   [`ring_sub f y (ring_mul f al x):A`;
    `ring_sub f y (ring_mul f be x):A`]) THEN
  (ANTS_TAC THENL
    [CONJ_TAC THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_IMAGE_RULE
               (ASSUME `ring_homomorphism(f,f) (s:A->A)`)
               `ring_sub f y (ring_mul f al x):A`;
              RING_HOMOMORPHISM_IMAGE_RULE
               (ASSUME `ring_homomorphism(f,f) (s:A->A)`)
               `ring_sub f y (ring_mul f be x):A`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_DIV_SWAP_MUL_EQ_1 THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The exponent of the group of points of a nodal cubic over a finite        *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The node at the origin with the slopes in the field: the nonsingular      *)
(* points fixed by the q-th power map are all killed by q - 1 (the map       *)
(* fixes the slopes) or all by q + 1 (it swaps them).                        *)

let EC_NODE_SPLIT_QFROB_FIXED_POW = prove
 (`!f a1 a2 al (be:A) q.
        field f /\ prime(ring_char f) /\ (?e. q = ring_char f EXP e) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2
        ==> ?n. (n = q - 1 \/ n = q + 1) /\
                !x y. ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f)
                       (SOME(x,y)) /\
                      ring_pow f x q = x /\ ring_pow f y q = y
                      ==> group_pow
                           (ec_group(f,a1,a2,ring_0 f,ring_0 f,ring_0 f))
                           (SOME(x,y)) n = NONE`,
  let psi =
   `\p:(A#A)option.
        if p = NONE then ring_1 (f:A ring)
        else ring_div f
              (ring_sub f (SND(ec_coords p))
                          (ring_mul f al (FST(ec_coords p))))
              (ring_sub f (SND(ec_coords p))
                          (ring_mul f be (FST(ec_coords p))))`
  and grp = `ec_group(f:A ring,a1,a2,ring_0 f,ring_0 f,ring_0 f)`
  and pt = `SOME(x:A,y:A)` in
  let simps =
   [EC_GROUP; RING_0; option_DISTINCT; ec_coords;
    ISPEC `ec_points(f:A ring,a1,a2,ring_0 f,ring_0 f,ring_0 f)` IN] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `q:num`] RING_HOMOMORPHISM_FROBENIUS_EXP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `\z:A. ring_pow f z q`; `a1:A`; `a2:A`; `al:A`; `be:A`]
   EC_NODE_UNIT_FIXED_OR_INVERTED)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; psi]
    ZCB_NODE_SPLIT_ISO) THEN
  ASM_REWRITE_TAC[option_DISTINCT; ec_coords] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [EXISTS_TAC `(q:num) - 1`; EXISTS_TAC `(q:num) + 1`] THEN
  REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`; `y:A`]
    ZCB_SPLIT_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [grp; `f:A ring`; psi; pt; `(q:num) - 1`]
      ZCB_MONO_UNITS_POW) THEN
    ASM_SIMP_TAC simps THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC FIELD_POW_FIXED_PRED THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_SUB; RING_MUL];
    MP_TAC(ISPECL [grp; `f:A ring`; psi; pt; `(q:num) + 1`]
      ZCB_MONO_UNITS_POW) THEN
    ASM_SIMP_TAC simps THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]]);;

(* The discriminant of the tangent cone after the translation, and the two   *)
(* slopes from one root of T^2 + a1 T = c.                                   *)

let EC_NODE_B2_TRANSLATE = prove
 (`!f a1 a2 a3 a4 a6 x0:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ x0 IN ring_carrier f
        ==> ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                       (ring_mul f (ring_of_num f 12) x0) =
            ring_add f (ring_pow f a1 2)
                       (ring_mul f (ring_of_num f 4)
                         (ring_add f a2 (ring_mul f (ring_of_num f 3) x0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_b2] THEN RING_TAC);;

let EC_NODE_SLOPES_OF_ROOT = prove
 (`!f a1 c al:A.
        a1 IN ring_carrier f /\ c IN ring_carrier f /\ al IN ring_carrier f /\
        ring_add f (ring_pow f al 2) (ring_mul f a1 al) = c
        ==> ring_add f al (ring_neg f (ring_add f a1 al)) = ring_neg f a1 /\
            ring_mul f al (ring_neg f (ring_add f a1 al)) = ring_neg f c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The node at the origin over an algebraically closed field.                *)

let EC_NODE_ORIGIN_QFROB_FIXED_POW = prove
 (`!f a1 (c:A) q.
        algebraically_closed_field f /\
        prime(ring_char f) /\ (?e. q = ring_char f EXP e) /\
        a1 IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ring_add f (ring_pow f a1 2) (ring_mul f (ring_of_num f 4) c) =
          ring_0 f) /\
        ring_pow f a1 q = a1 /\ ring_pow f c q = c
        ==> ?n. (n = q - 1 \/ n = q + 1) /\
                !x y. ec_points(f,a1,c,ring_0 f,ring_0 f,ring_0 f)
                       (SOME(x,y)) /\
                      ring_pow f x q = x /\ ring_pow f y q = y
                      ==> group_pow
                           (ec_group(f,a1,c,ring_0 f,ring_0 f,ring_0 f))
                           (SOME(x,y)) n = NONE`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `2:num`; `a1:A`; `c:A`]
    ALGCLOSED_XPOW_LIN_ROOT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EC_NODE_SPLIT_QFROB_FIXED_POW THEN
  MAP_EVERY EXISTS_TAC [`al:A`; `ring_neg f (ring_add f a1 al):A`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `c:A`; `al:A`]
    EC_NODE_SLOPES_OF_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ZCB_ROOTS_DISTINCT THEN EXISTS_TAC `c:A` THEN
  ASM_REWRITE_TAC[]);;

(* A nodal cubic over an algebraically closed field: the node is fixed by    *)
(* the q-th power map, and the translation to the origin is an isomorphism   *)
(* of groups that keeps the fixed points.                                    *)

let EC_NODE_QFROB_FIXED_POW_ALGCLOSED = prove
 (`!f a1 a2 a3 a4 a6 x0 (y0:A) q.
        algebraically_closed_field f /\
        prime(ring_char f) /\ (?e. q = ring_char f EXP e) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\
        ring_pow f a3 q = a3 /\ ring_pow f a4 q = a4 /\
        ring_pow f a6 q = a6 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> ?n. (n = q - 1 \/ n = q + 1) /\
                !x y. ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ring_pow f x q = x /\ ring_pow f y q = y
                      ==> group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                    (SOME(x,y)) n = NONE`,
  let ctm = `ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A`
  and hom = ASSUME `ring_homomorphism(f,f) (\z:A. ring_pow f z q)`
  and covl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
              `ring_1 f:A`; `x0:A`; `ring_0 f:A`; `y0:A`] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `q:num`] RING_HOMOMORPHISM_FROBENIUS_EXP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ y0 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `\z:A. ring_pow f z q`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `x0:A`; `y0:A`] EC_SINGULAR_POINT_FIXED)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_SINGULAR_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL covl EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; ctm; `q:num`]
    EC_NODE_ORIGIN_QFROB_FIXED_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`] EC_NODE_B2_TRANSLATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hom ctm)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `n:num` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ y IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(f:A ring,a1,
              ring_add f a2 (ring_mul f (ring_of_num f 3) x0),
              ring_0 f,ring_0 f,ring_0 f)`;
    `ec_cov_point f (ring_1 f:A,x0,ring_0 f,y0)`; `SOME(x:A,y:A)`; `n:num`]
   GROUP_MONOMORPHISM_POW_EQ_ID) THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0; EC_COV_POINT_TRANSLATE; RING_ADD; RING_MUL;
               RING_OF_NUM; ISPEC `ec_points(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL (covl @ [`x:A`; `y:A`]) EC_COV_POINTS_EQ) THEN
    ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL; EC_COV_POINT_TRANSLATE];
    MP_TAC(BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hom
      `ring_sub f x x0:A`)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hom
      `ring_sub f y y0:A`)) THEN
    ASM_REWRITE_TAC[]]);;

(* The theorem over any field of prime characteristic: by base change to     *)
(* an algebraic closure, which embeds the group of points and keeps the      *)
(* points fixed by the q-th power map.                                       *)

let EC_NODE_QFROB_FIXED_POW = prove
 (`!f a1 a2 a3 a4 a6 x0 (y0:A) q.
        field f /\
        prime(ring_char f) /\ (?e. q = ring_char f EXP e) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\
        ring_pow f a3 q = a3 /\ ring_pow f a4 q = a4 /\
        ring_pow f a6 q = a6 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> ?n. (n = q - 1 \/ n = q + 1) /\
                !x y. ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ring_pow f x q = x /\ ring_pow f y q = y
                      ==> group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                    (SOME(x,y)) n = NONE`,
  let mapl = [`f:A ring`; `L:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
              `a3:A`; `a4:A`; `a6:A`] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`L:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `ring_char(L:(A#num)ring) = ring_char(f:A ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier f ==> (h:A->A#num) z IN ring_carrier L`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier f /\ ring_pow f z q = z
          ==> ring_pow L ((h:A->A#num) z) q = h z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`z:A`; `q:num`] (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ y0 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
    `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
    `(h:A->A#num) x0`; `(h:A->A#num) y0`; `q:num`]
   EC_NODE_QFROB_FIXED_POW_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL (mapl @ [`x0:A`; `y0:A`]) EC_SINGULAR_POINT_MAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) x0) = ring_0 f:A)` THEN
    REWRITE_TAC[ec_b2] THEN
    MP_TAC(RING_MONOMORPHIC_IMAGE_RULE
     (ASSUME `ring_monomorphism(f,L) (h:A->A#num)`)
     `ring_add f (ring_add f (ring_pow f a1 2)
                             (ring_mul f (ring_of_num f 4) a2))
                 (ring_mul f (ring_of_num f 12) x0) = ring_0 (f:A ring)`) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `n:num` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ y IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(L:(A#num)ring,(h:A->A#num) a1,h a2,h a3,h a4,h a6)`;
    `ec_map (h:A->A#num)`; `SOME(x:A,y:A)`; `n:num`]
   GROUP_MONOMORPHISM_POW_EQ_ID) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ZCB_EC_MAP_MONO THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[EC_GROUP] THEN ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP; ec_map] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL (mapl @ [`SOME(x:A,y:A)`]) ZCB_EC_MAP_POINTS) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a place over a prime l, the residue of an integral element of the      *)
(* prime field lies in the prime field of the residue field (it is fixed     *)
(* by the l-th power map).                                                   *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_PRIME_SUBFIELD_FROBENIUS = prove
 (`!(k:A ring) v m l z.
        ring_char k = 0 /\ prime l /\ valuation_lies_over k (v,m) l /\
        z IN v /\ z IN ring_carrier(subfield_generated k {})
        ==> ring_pow (quotient_ring (subring_generated k v) m)
                     (ring_coset (subring_generated k v) m z) l =
            ring_coset (subring_generated k v) m z`,
  let ztm = `ring_div k (ring_of_int k a) (ring_of_int k b):A` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`]
    QBAR_VALUATION_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_int k a IN (v:A->bool) /\ ring_of_int k b IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_int k b = ring_0 k:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(ring_0 k:A) IN m` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  ABBREV_TAC `rho = ring_coset (subring_generated k v) (m:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rint") (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
     (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `ring_mul kb (rho (ring_div k (ring_of_int k a) (ring_of_int k b):A))
                (ring_of_int kb b) =
    ring_of_int kb a:A->bool`
  ASSUME_TAC THENL
   [REMOVE_THEN "rint" (fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [ztm; `ring_of_int k b:A`]
       (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:(A->bool)ring`; `1:num`; `a:int`]
    RING_POW_RING_OF_INT_CHAR_EXP) THEN
  MP_TAC(ISPECL [`kb:(A->bool)ring`; `1:num`; `b:int`]
    RING_POW_RING_OF_INT_CHAR_EXP) THEN
  ASM_REWRITE_TAC[EXP_1] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_POW_FIXED_CANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_int kb a:A->bool`; `ring_of_int kb b:A->bool`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT; RING_OF_INT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A rational point in the zero component at a place over a prime l of       *)
(* multiplicative reduction, of order prime to l: its order divides l - 1    *)
(* or l + 1. With n = l - 1 or l + 1 the exponent of the rational points of  *)
(* the reduced cubic, n Q reduces to O; it is a torsion point of the zero    *)
(* component of order prime to l, so n Q = O.                                *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_RATIONAL_ORDER_DIVIDES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 l v m Q.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
    prime l /\
    (&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&l:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
    valuation_lies_over k (v,m) l /\
    Q IN group_carrier
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) /\
    (!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
         ==> ec_map g Q = Q) /\
    ~(l divides
      group_element_order
       (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) Q) /\
    ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
    ==> group_element_order
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) Q divides (l - 1) \/
        group_element_order
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) Q divides (l + 1)`,
  let ekl = [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
             `ring_of_int k A3:A`; `ring_of_int k A4:A`;
             `ring_of_int k A6:A`]
  and grk = `ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`
  and intl = [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
  and vml = [`k:A ring`; `v:A->bool`; `m:A->bool`]
  and nq = `group_pow
             (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
             (SOME(x:A,y:A)) n` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL ekl EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n. (n = l - 1 \/ n = l + 1) /\
        group_pow
         (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
         Q n = NONE`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `n:num`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL [grk; `Q:(A#A)option`; `n:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
      check (is_disj o concl)) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `Q:(A#A)option = NONE` THENL
   [EXISTS_TAC `(l:num) - 1` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [grk; `(l:num) - 1`]
     (GEN_ALL GROUP_POW_ID)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?(x:A) (y:A). Q = SOME(x,y)`
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))
  THENL
   [MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = group_element_order
         (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
         (SOME(x:A,y:A))` THEN
  SUBGOAL_THEN
   `ec_points (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (SOME(x,y))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN group_carrier
       (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) d`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [grk; `SOME(x:A,y:A)`] GROUP_POW_ELEMENT_ORDER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL (intl @ [`l:num`; `d:num`; `v:A->bool`; `m:A->bool`;
                         `x:A`; `y:A`]) EC_TORSION_INTEGRAL_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier(subfield_generated k {}) /\
    y IN ring_carrier(subfield_generated k {})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD] THEN
    UNDISCH_TAC
     `!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> ec_map g (SOME(x:A,y:A)) = SOME(x,y)` THEN
    REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (vml @ [`l:num`]) VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (vml @ [`l:num`]) VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL vml ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL (vml @ [`l:num`; `x:A`])
    VALUATION_RESIDUE_PRIME_SUBFIELD_FROBENIUS) THEN
  MP_TAC(ISPECL (vml @ [`l:num`; `y:A`])
    VALUATION_RESIDUE_PRIME_SUBFIELD_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL (vml @ [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                        `x:A`; `y:A`]) ZCC_ZERO_COMPONENT_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (intl @ [`l:num`; `v:A->bool`; `m:A->bool`])
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL (intl @ [`v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`])
    MRB_REDUCED_NODE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; STRIP_TAC] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  ABBREV_TAC `rho = ring_coset (subring_generated k v) (m:A->bool)` THEN
  SUBGOAL_THEN
   `!n. ring_pow kb (ring_of_int kb n) l = ring_of_int kb n:A->bool`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`kb:(A->bool)ring`; `1:num`; `n:int`]
      RING_POW_RING_OF_INT_CHAR_EXP) THEN
    ASM_REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:(A->bool)ring`;
    `ring_of_int kb A1:A->bool`; `ring_of_int kb A2:A->bool`;
    `ring_of_int kb A3:A->bool`; `ring_of_int kb A4:A->bool`;
    `ring_of_int kb A6:A->bool`;
    `(rho:A->A->bool) x0`; `(rho:A->A->bool) y0`; `l:num`]
   EC_NODE_QFROB_FIXED_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN EXISTS_TAC `1:num` THEN
    REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL [`(rho:A->A->bool) x`; `(rho:A->A->bool) y`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (intl @ [`l:num`; `v:A->bool`; `m:A->bool`;
                         `SOME(x:A,y:A)`]) MRB_VREDUCE_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `n:num`)] THEN
  ASM_REWRITE_TAC[ec_vreduce] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (intl @ [`d:num`; `SOME(x:A,y:A)`; `n:num`])
    FRD_GALOIS_FIXED_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(NONE:(A#A)option) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) d /\
    ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (NONE:(A#A)option)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve; ec_zero_component] THEN
    MP_TAC(ISPECL [grk; `d:num`] (GEN_ALL GROUP_POW_ID)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (intl @ [`l:num`; `d:num`; `v:A->bool`; `m:A->bool`;
                         nq; `NONE:(A#A)option`])
    FRD_ZERO_TORSION_INJECTIVE) THEN
  ASM_REWRITE_TAC[ec_vreduce] THEN DISCH_TAC THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* The case of a point of prime order p other than l.                        *)

let EC_ZERO_COMPONENT_RATIONAL_PRIME_ORDER_DIVIDES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q l v m.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
    prime p /\ prime l /\ ~(l = p) /\
    (&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&l:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
    valuation_lies_over k (v,m) l /\
    Q IN group_carrier
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) /\
    (!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
         ==> ec_map g Q = Q) /\
    group_element_order
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) Q = p /\
    ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
    ==> p divides (l - 1) \/ p divides (l + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `Q:(A#A)option`]
    EC_ZERO_COMPONENT_RATIONAL_ORDER_DIVIDES) THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ec_zero_component_order_saved_interface;;
type_invention_error := mg_ec_zero_component_order_saved_tie;;
