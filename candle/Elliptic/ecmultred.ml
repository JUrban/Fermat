(* ========================================================================= *)
(* Multiplicative reduction: inertia on E/E_0 and on E[n], and E[l]          *)
(* unramified when l divides v_q(Delta).                                     *)
(*                                                                           *)
(* At a multiplicative prime q, with the critical centre (x0,y0), an         *)
(* inertia-fixed lift of the node (ec_critical_centre; F0 =                  *)
(* ec_centre_value is F(x0,y0)), points near the node have a level (the      *)
(* valuation of X = x - x0) and a branch (the tangent their slope            *)
(* (y - y0) / (x - x0) is close to).                                         *)
(*                                                                           *)
(*   at the centre: Delta = F0 (beta^3 - 432 F0), c4 = beta^2                *)
(*   (EC_CRITICAL_CENTRE_DISC_EQ), the tangent slopes                        *)
(*   (EC_CRITICAL_CENTRE_TANGENTS), the product and doubling formulas        *)
(*   (EC_CENTRE_ADD_PRODUCT, EC_CENTRE_DOUBLE)                               *)
(*   shallow points have integral slopes near a tangent                      *)
(*   (EC_NODE_SLOPE_SHALLOW); same level and branch: the difference is in    *)
(*   E_0 (EC_ZERO_COMPONENT_SUB_BRANCH_EQ); antipodal points add into E_0    *)
(*   (EC_ZERO_COMPONENT_ADD_ANTIPODAL); the level calculus                   *)
(*   (EC_LEVEL_ADD_BRANCH_NE, _BRANCH_EQ, _ZERO_COMPONENT, _ANTIPODAL)       *)
(*   inertia: valuations are kept (EC_DECOMPOSITION_RATIO_UNIT), and so      *)
(*   are levels and branches (EC_INERTIA_LEVEL_BRANCH); inertia is trivial   *)
(*   on E/E_0 (EC_INERTIA_ZERO_COMPONENT_SUB) and on E_0[n]                  *)
(*   (EC_ZERO_COMPONENT_TORSION_INERTIA), unipotent on E[n]                  *)
(*   (EC_INERTIA_UNIPOTENT_MULTIPLICATIVE); E_0[n] has at most n points,     *)
(*   and some l-torsion lies outside E_0 (EC_TORSION_NOT_ZERO_COMPONENT)     *)
(*   l-torsion near the node: X^l ~ Delta^j with 2 j < l                     *)
(*   (EC_MULT_TORSION_LEVEL); if l divides v_q(Delta), inertia fixes E[l]    *)
(*   (EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE and the rational form); the Frey   *)
(*   curve is unramified at every prime other than 2 and p                   *)
(*   (FREY_GALOIS_UNRAMIFIED)                                                *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/eczero.ml";;
needs "Elliptic/freypkg.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecmultred_iface = !the_interface;;
let ellport_ecmultred_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions: the value of F at the centre, and the critical               *)
(* centre.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* F(x0,y0) for F = y^2 + a1 x y + a3 y - (x^3 + a2 x^2 + a4 x + a6).        *)

let ec_centre_value = new_definition
 `ec_centre_value (k:A ring) (A1:int,A2:int,A3:int,A4:int,A6:int)
                  (x0:A,y0:A) =
        ring_sub k
         (ring_add k
           (ring_add k (ring_pow k y0 2)
             (ring_mul k (ring_of_int k A1) (ring_mul k x0 y0)))
           (ring_mul k (ring_of_int k A3) y0))
         (ring_add k
           (ring_add k
             (ring_add k (ring_pow k x0 3)
               (ring_mul k (ring_of_int k A2) (ring_pow k x0 2)))
             (ring_mul k (ring_of_int k A4) x0))
           (ring_of_int k A6))`;;

(* The hypotheses on a critical centre: x0, y0 integral, F_x = F_y = 0       *)
(* there, b2 + 12 x0 a unit and F0 in m.                                     *)

let ec_critical_centre = new_definition
 `ec_critical_centre (k:A ring) (v:A->bool,m:A->bool)
                     (A1:int,A2:int,A3:int,A4:int,A6:int) (x0:A,y0:A) <=>
        x0 IN v /\ y0 IN v /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        ~(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                     (ring_mul k (ring_of_num k 12) x0) IN m) /\
        ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN m`;;

(* ------------------------------------------------------------------------- *)
(* Local algebra at the critical centre.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Valuation-ring arithmetic: closure of v and m, squares, powers, inverses. *)
(* ------------------------------------------------------------------------- *)

let MRA_VAL_RULES = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x y. x IN m /\ y IN m ==> ring_add k x y IN m) /\
            (!x y. x IN m /\ y IN m ==> ring_sub k x y IN m) /\
            (!x. x IN m ==> ring_neg k x IN m) /\
            (!x y. x IN m /\ y IN v ==> ring_mul k x y IN m) /\
            (!x y. x IN v /\ y IN m ==> ring_mul k x y IN m) /\
            (!x n. x IN m /\ ~(n = 0) ==> ring_pow k x n IN m) /\
            (!x y. x IN v /\ y IN v ==> ring_add k x y IN v) /\
            (!x y. x IN v /\ y IN v ==> ring_sub k x y IN v) /\
            (!x. x IN v ==> ring_neg k x IN v) /\
            (!x y. x IN v /\ y IN v ==> ring_mul k x y IN v) /\
            (!x n. x IN v ==> ring_pow k x n IN v) /\
            (!x. x IN m ==> x IN v) /\
            (!n. ring_of_num k n IN v) /\ (!n. ring_of_int k n IN v) /\
            ring_0 k IN m /\ ring_1 k IN v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ZCC_VAL_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ZCC_VAL_IDEAL) THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_NEG;
               IN_SUBRING_MUL; IN_SUBRING_POW; IN_SUBRING_NUM;
               IN_SUBRING_INT; IN_SUBRING_1] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[GSYM SUBSET]] THEN
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; ring_pow] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k x n IN (v:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]);;

(* Membership of ring expressions in v or m, from the memberships of the     *)
(* atoms in the assumptions (it fails unless it proves the goal).            *)

let MRA_MEM_TAC : tactic =
  fun (asl,w) ->
    let ths = map snd asl in
    let hd_is s th =
      try fst(dest_const(fst(strip_comb(concl th)))) = s
      with Failure _ -> false in
    let vth = find (hd_is "valuation_subring") ths
    and mth = find (hd_is "maximal_ideal") ths in
    let cths = CONJUNCTS(MATCH_MP MRA_VAL_RULES (CONJ vth mth)) in
    let rules, facts =
      partition (fun th -> is_imp(snd(strip_forall(concl th)))) cths in
    let rec prove_in g =
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       FIRST (map MATCH_ACCEPT_TAC facts) ORELSE
       (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE
       FIRST (map (fun th -> MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
                             prove_in) rules)) g in
    (prove_in THEN NO_TAC) (asl,w);;

let MRA_VAL_POW_M = prove
 (`!(k:A ring) v m z n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN v /\ ring_pow k z n IN m
        ==> z IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_pow k z n IN (m:A->bool)` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`;
                 `ring_pow k z n:A`] ZCC_VAL_PRIME) THEN
  ASM_SIMP_TAC[IN_SUBRING_POW] THEN ASM_MESON_TAC[]);;

let MRA_VAL_SQ = prove
 (`!(k:A ring) v m z.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN ring_carrier k /\ ring_pow k z 2 IN v
        ==> z IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ZCC_VAL_MONIC THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `m:A->bool`; `ring_0 k:A`;
    `ring_neg k (ring_pow k z 2):A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MRA_MEM_TAC; MRA_MEM_TAC; ZCC_PURE_RING_TAC]);;

let MRA_VAL_INV = prove
 (`!(k:A ring) v m z.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN ring_carrier k /\ ~(z IN v)
        ==> ~(z = ring_0 k) /\ ring_inv k z IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant at a critical centre: Delta = F0 (beta^3 - 432 F0),      *)
(* c4 = beta^2, and F0 has the valuation of Delta.                           *)
(* ------------------------------------------------------------------------- *)

(* The identity over any ring, after eliminating a3 and a4 by the two        *)
(* critical equations.                                                       *)

let MRA_CRIT_DISC_ALG = prove
 (`!r a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                               (ring_mul r a1 x)) a3 = ring_0 r /\
        ring_mul r a1 y =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x))) a4
        ==> ec_disc(r,a1,a2,a3,a4,a6) =
            ring_mul r
             (ring_sub r
               (ring_add r
                 (ring_add r (ring_pow r y 2) (ring_mul r a1 (ring_mul r x y)))
                 (ring_mul r a3 y))
               (ring_add r
                 (ring_add r
                   (ring_add r (ring_pow r x 3)
                               (ring_mul r a2 (ring_pow r x 2)))
                   (ring_mul r a4 x))
                 a6))
             (ring_sub r
               (ring_pow r (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                                       (ring_mul r (ring_of_num r 12) x)) 3)
               (ring_mul r (ring_of_num r 432)
                 (ring_sub r
                   (ring_add r
                     (ring_add r (ring_pow r y 2)
                                 (ring_mul r a1 (ring_mul r x y)))
                     (ring_mul r a3 y))
                   (ring_add r
                     (ring_add r
                       (ring_add r (ring_pow r x 3)
                                   (ring_mul r a2 (ring_pow r x 2)))
                       (ring_mul r a4 x))
                     a6))))`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_disc] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a3 = ring_neg r (ring_add r (ring_mul r (ring_of_num r 2) y)
                                (ring_mul r a1 x)) /\
    a4 = ring_sub r (ring_mul r a1 y)
          (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
                      (ring_mul r (ring_of_num r 2) (ring_mul r a2 x))):A`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THEN REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ZCC_PURE_RING_TAC]);;

let EC_CRITICAL_CENTRE_DISC_EQ = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 x0 y0.
        x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4)
        ==> ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
            ring_mul k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
             (ring_sub k
               (ring_pow k (ring_add k (ring_of_int k
                                         (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                             (ring_mul k (ring_of_num k 12) x0))
                 3)
                (ring_mul k (ring_of_num k 432)
                  (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))) /\
            ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) =
            ring_pow k (ring_add k (ring_of_int k
                                     (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                         (ring_mul k (ring_of_num k 12) x0))
             2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_centre_value; GSYM GXA_EC_DISC_INT_EQ;
              GSYM(CONJUNCT1(SPEC_ALL ZCC_INT_INVARIANTS));
              GSYM(CONJUNCT2(SPEC_ALL ZCC_INT_INVARIANTS))] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MRA_CRIT_DISC_ALG THEN ASM_REWRITE_TAC[RING_OF_INT];
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `x0:A`; `y0:A`] ZCC_CRIT_ALG) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN SIMP_TAC[]]);;

let EC_CRITICAL_CENTRE_DISC = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0)
        ==> ~(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) = ring_0 k) /\
            ?u. u IN v /\ ~(u IN m) /\
                ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
                ring_mul k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                `A6:int`; `x0:A`; `y0:A`] EC_CRITICAL_CENTRE_DISC_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `F0 = ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)` THEN
  ABBREV_TAC
   `beta = ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                      (ring_mul k (ring_of_num k 12) (x0:A))` THEN
  SUBGOAL_THEN `(beta:A) IN v /\ (F0:A) IN v` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "beta" THEN CONJ_TAC THEN MRA_MEM_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
        ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW; MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[RING_OF_NUM]] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_sub k (ring_pow k beta 3)
                         (ring_mul k (ring_of_num k 432) F0):A` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; DISCH_TAC] THEN
  UNDISCH_TAC `~((beta:A) IN m)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MRA_VAL_POW_M THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `3`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow k beta 3 =
    ring_add k (ring_sub k (ring_pow k beta 3)
                           (ring_mul k (ring_of_num k 432) F0))
               (ring_mul k (ring_of_num k 432) (F0:A))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(beta:A) IN ring_carrier k /\ F0 IN ring_carrier k`
    MP_TAC THENL [ASM SET_TAC[]; ZCC_PURE_RING_TAC];
    MRA_MEM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The tangent slopes a, b at the node: roots of t^2 + a1 t - (a2 + 3 x0),   *)
(* with (a - b)^2 = beta.                                                    *)
(* ------------------------------------------------------------------------- *)

(* With 2h = 1 and s^2 = a1^2 + 4c, a = h (s - a1) is a root of              *)
(* t^2 + a1 t - c, and a - (-a1 - a) = s.                                    *)

let MRA_HALF_ROOT = prove
 (`!(k:A ring) h s a1 c.
        h IN ring_carrier k /\ s IN ring_carrier k /\
        a1 IN ring_carrier k /\ c IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) h = ring_1 k /\
        ring_pow k s 2 =
        ring_add k (ring_pow k a1 2) (ring_mul k (ring_of_num k 4) c)
        ==> ring_add k (ring_pow k (ring_mul k h (ring_sub k s a1)) 2)
             (ring_add k (ring_mul k a1 (ring_mul k h (ring_sub k s a1)))
                         (ring_neg k c)) = ring_0 k /\
            ring_sub k (ring_mul k h (ring_sub k s a1))
             (ring_sub k (ring_neg k a1) (ring_mul k h (ring_sub k s a1))) =
            s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_add k
       (ring_mul k (ring_pow k h 2)
         (ring_sub k (ring_pow k s 2)
           (ring_add k (ring_pow k a1 2) (ring_mul k (ring_of_num k 4) c))))
       (ring_mul k (ring_sub k (ring_1 k) (ring_mul k (ring_of_num k 2) h))
         (ring_sub k (ring_mul k a1 (ring_mul k h (ring_sub k s a1)))
           (ring_mul k c (ring_add k (ring_1 k)
                                     (ring_mul k (ring_of_num k 2) h))))):A`;
    TRANS_TAC EQ_TRANS
     `ring_add k s
       (ring_mul k (ring_sub k (ring_mul k (ring_of_num k 2) h) (ring_1 k))
         (ring_sub k s a1)):A`] THEN
  (CONJ_TAC THENL [ZCC_PURE_RING_TAC; ASM_REWRITE_TAC[] THEN
                                      ZCC_PURE_RING_TAC]));;

let EC_CRITICAL_CENTRE_TANGENTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0)
        ==> ?a b. a IN v /\ b IN v /\
                  ring_add k a b = ring_neg k (ring_of_int k A1) /\
                  ring_mul k a b =
                  ring_neg k (ring_add k (ring_of_int k A2)
                                         (ring_mul k (ring_of_num k 3) x0)) /\
                  ~(ring_sub k a b IN m) /\
                  !g. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                              (subring_generated k v)
                              m) /\
                      g x0 = x0
                      ==> g a = a /\ g b = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
               (ring_mul k (ring_of_num k 12) x0) =
    ring_add k (ring_pow k (ring_of_int k A1) 2)
     (ring_mul k (ring_of_num k 4)
       (ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0))):A`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL ZCC_INT_INVARIANTS)); ec_b2] THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0):A` THEN
  ABBREV_TAC `a1 = ring_of_int k A1:A` THEN
  SUBGOAL_THEN `(a1:A) IN v /\ (c:A) IN v` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN EXPAND_TAC "c" THEN CONJ_TAC THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a1:A) IN ring_carrier k /\ (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `2`;
    `ring_add k (ring_pow k a1 2) (ring_mul k (ring_of_num k 4) c):A`]
    ALGCLOSED_POW_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`] RING_INV) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  ABBREV_TAC `h = ring_inv k (ring_of_num k 2):A` THEN
  EXISTS_TAC `ring_mul k h (ring_sub k s a1):A` THEN
  EXISTS_TAC
   `ring_sub k (ring_neg k a1) (ring_mul k h (ring_sub k s a1)):A` THEN
  MP_TAC(ISPECL [`k:A ring`; `h:A`; `s:A`; `a1:A`; `c:A`] MRA_HALF_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `a = ring_mul k h (ring_sub k s a1):A` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_MONIC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`; `a1:A`; `ring_neg k c:A`] THEN
    ASM_REWRITE_TAC[] THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MRA_MEM_TAC;
    ZCC_PURE_RING_TAC;
    UNDISCH_TAC
     `ring_add k (ring_pow k a 2) (ring_add k (ring_mul k a1 a)
                                             (ring_neg k c)) = ring_0 k:A` THEN
    ZCC_PURE_RING_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow k s 2 IN (m:A->bool)` MP_TAC THENL
     [MRA_MEM_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    GFD_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `b = ring_sub k (ring_neg k a1) a:A` THEN
  SUBGOAL_THEN `(g:A->A) a1 = a1 /\ g c = c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ASSUME `ring_homomorphism(k,k) (g:A->A)`)] THEN
    MP_TAC(DISCH_ALL(RING_HOMOMORPHISM_IMAGE_RULE
     (ASSUME `ring_homomorphism(k,k) (g:A->A)`)
     `ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0):A`)) THEN
    ASM_REWRITE_TAC[RING_OF_INT; MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) a IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k /\ b IN v` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN CONJ_TAC THENL [RING_CARRIER_TAC; MRA_MEM_TAC];
    ALL_TAC] THEN
  MP_TAC(AP_TERM `g:A->A` (ASSUME
   `ring_add k (ring_pow k a 2) (ring_add k (ring_mul k a1 a)
                                           (ring_neg k c)) = ring_0 k:A`)) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_IMAGE_RULE
   (ASSUME `ring_homomorphism(k,k) (g:A->A)`)
   `ring_add k (ring_pow k a 2) (ring_add k (ring_mul k a1 a)
                                           (ring_neg k c)):A`;
   MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(k,k) (g:A->A)`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:A->A) a = a` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_sub k ((g:A->A) a) a`;
                   `ring_sub k ((g:A->A) a) b`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    MATCH_MP_TAC(TAUT `p /\ ~r ==> (p <=> q \/ r) ==> q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_add k (ring_pow k ((g:A->A) a) 2)
         (ring_add k (ring_mul k a1 (g a)) (ring_neg k c)) = ring_0 k:A` THEN
      UNDISCH_TAC
       `ring_add k (ring_pow k a 2)
         (ring_add k (ring_mul k a1 a) (ring_neg k c)) = ring_0 k:A` THEN
      EXPAND_TAC "b" THEN ZCC_PURE_RING_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_pow k s 2 IN (m:A->bool)` MP_TAC THENL
       [SUBGOAL_THEN `s = ring_neg k (ring_sub k b a):A` SUBST1_TAC THENL
         [UNDISCH_TAC `ring_sub k a b = s:A` THEN ZCC_PURE_RING_TAC;
          MRA_MEM_TAC];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN
  MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE
   (ASSUME `ring_homomorphism(k,k) (g:A->A)`)
   `ring_sub k (ring_neg k a1) a:A`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Centred coordinates X = x - x0, Y = y - y0 at a critical point (x0,y0):   *)
(* the curve is Y^2 + a1 X Y - c X^2 - X^3 + F0 = 0 with c = a2 + 3 x0.      *)
(* ------------------------------------------------------------------------- *)

let MRA_CENTRED = prove
 (`!r a1 a2 a3 a4 a6 x0 y0 x y:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x0 IN ring_carrier r /\ y0 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                               (ring_mul r a1 x0)) a3 = ring_0 r /\
        ring_mul r a1 y0 =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))) a4 /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
                      (ring_add r (ring_mul r a4 x) a6))
        ==> ring_add r
             (ring_sub r
               (ring_sub r
                 (ring_add r (ring_pow r (ring_sub r y y0) 2)
                   (ring_mul r a1 (ring_mul r (ring_sub r x x0)
                                              (ring_sub r y y0))))
                 (ring_mul r (ring_add r a2 (ring_mul r (ring_of_num r 3) x0))
                             (ring_pow r (ring_sub r x x0) 2)))
               (ring_pow r (ring_sub r x x0) 3))
             (ring_sub r
               (ring_add r
                 (ring_add r (ring_pow r y0 2)
                             (ring_mul r a1 (ring_mul r x0 y0)))
                 (ring_mul r a3 y0))
               (ring_add r
                 (ring_add r
                   (ring_add r (ring_pow r x0 3)
                               (ring_mul r a2 (ring_pow r x0 2)))
                   (ring_mul r a4 x0))
                 a6)) = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a3 = ring_neg r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                                (ring_mul r a1 x0)) /\
    a4 = ring_sub r (ring_mul r a1 y0)
          (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                      (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))):A`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THEN REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC]);;

(* The product formula in centred coordinates, for the numerators            *)
(* X3 D^2 and X4 D^2 (D = X2 - X1) of P1 + P2 and P1 - P2.                   *)

let MRA_PRODUCT_CORE = prove
 (`!r a1 c f0 X1 Y1 X2 Y2:A.
        a1 IN ring_carrier r /\ c IN ring_carrier r /\ f0 IN ring_carrier r /\
        X1 IN ring_carrier r /\ Y1 IN ring_carrier r /\
        X2 IN ring_carrier r /\ Y2 IN ring_carrier r /\
        ring_add r
         (ring_sub r
           (ring_sub r (ring_add r (ring_pow r Y1 2)
                                   (ring_mul r a1 (ring_mul r X1 Y1)))
                       (ring_mul r c (ring_pow r X1 2)))
           (ring_pow r X1 3)) f0 = ring_0 r /\
        ring_add r
         (ring_sub r
           (ring_sub r (ring_add r (ring_pow r Y2 2)
                                   (ring_mul r a1 (ring_mul r X2 Y2)))
                       (ring_mul r c (ring_pow r X2 2)))
           (ring_pow r X2 3)) f0 = ring_0 r
        ==> ring_mul r
             (ring_sub r
               (ring_add r (ring_pow r (ring_sub r Y2 Y1) 2)
                 (ring_mul r a1 (ring_mul r (ring_sub r Y2 Y1)
                                            (ring_sub r X2 X1))))
               (ring_mul r (ring_add r c (ring_add r X1 X2))
                           (ring_pow r (ring_sub r X2 X1) 2)))
             (ring_sub r
               (ring_add r
                 (ring_pow r (ring_sub r (ring_sub r (ring_neg r Y2)
                                                     (ring_mul r a1 X2)) Y1) 2)
                 (ring_mul r a1
                   (ring_mul r (ring_sub r (ring_sub r (ring_neg r Y2)
                                                       (ring_mul r a1 X2)) Y1)
                               (ring_sub r X2 X1))))
               (ring_mul r (ring_add r c (ring_add r X1 X2))
                           (ring_pow r (ring_sub r X2 X1) 2))) =
            ring_mul r (ring_pow r (ring_sub r X2 X1) 2)
             (ring_add r (ring_pow r (ring_mul r X1 X2) 2)
               (ring_mul r f0
                 (ring_add r
                   (ring_add r (ring_mul r (ring_of_num r 4) X1)
                               (ring_mul r (ring_of_num r 4) X2))
                   (ring_add r (ring_pow r a1 2)
                               (ring_mul r (ring_of_num r 4) c)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* The same with the slopes of the two chords.                               *)

let MRA_PRODUCT_SLOPES = prove
 (`!r a1 c f0 X1 Y1 X2 Y2 l l':A.
        a1 IN ring_carrier r /\ c IN ring_carrier r /\ f0 IN ring_carrier r /\
        X1 IN ring_carrier r /\ Y1 IN ring_carrier r /\
        X2 IN ring_carrier r /\ Y2 IN ring_carrier r /\
        l IN ring_carrier r /\ l' IN ring_carrier r /\
        ring_add r
         (ring_sub r
           (ring_sub r (ring_add r (ring_pow r Y1 2)
                                   (ring_mul r a1 (ring_mul r X1 Y1)))
                       (ring_mul r c (ring_pow r X1 2)))
           (ring_pow r X1 3)) f0 = ring_0 r /\
        ring_add r
         (ring_sub r
           (ring_sub r (ring_add r (ring_pow r Y2 2)
                                   (ring_mul r a1 (ring_mul r X2 Y2)))
                       (ring_mul r c (ring_pow r X2 2)))
           (ring_pow r X2 3)) f0 = ring_0 r /\
        ring_mul r l (ring_sub r X2 X1) = ring_sub r Y2 Y1 /\
        ring_mul r l' (ring_sub r X2 X1) =
        ring_sub r (ring_sub r (ring_neg r Y2) (ring_mul r a1 X2)) Y1
        ==> ring_mul r (ring_pow r (ring_sub r X2 X1) 2)
             (ring_mul r
               (ring_mul r
                 (ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r a1 l))
                             (ring_add r c (ring_add r X1 X2)))
                 (ring_sub r (ring_add r (ring_pow r l' 2) (ring_mul r a1 l'))
                             (ring_add r c (ring_add r X1 X2))))
               (ring_pow r (ring_sub r X1 X2) 2)) =
            ring_mul r (ring_pow r (ring_sub r X2 X1) 2)
             (ring_add r (ring_pow r (ring_mul r X1 X2) 2)
               (ring_mul r f0
                 (ring_add r
                   (ring_add r (ring_mul r (ring_of_num r 4) X1)
                               (ring_mul r (ring_of_num r 4) X2))
                   (ring_add r (ring_pow r a1 2)
                               (ring_mul r (ring_of_num r 4) c)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `a1:A`; `c:A`; `f0:A`; `X1:A`; `Y1:A`; `X2:A`;
                `Y2:A`] MRA_PRODUCT_CORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r
     (ring_mul r
       (ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r a1 l))
                   (ring_add r c (ring_add r X1 X2)))
       (ring_pow r (ring_sub r X2 X1) 2))
     (ring_mul r
       (ring_sub r (ring_add r (ring_pow r l' 2) (ring_mul r a1 l'))
                   (ring_add r c (ring_add r X1 X2)))
       (ring_pow r (ring_sub r X2 X1) 2)):A` THEN
  CONJ_TAC THENL [ZCC_PURE_RING_TAC; BINOP_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && not(free_in `l:A` (concl th)) &&
    not(free_in `l':A` (concl th))))) THEN
  RING_TAC);;

(* For th = |- t = SOME(a,b), supply a and b for the next two existentials.  *)

let MRA_EXISTS_SOME_TAC (th:thm) : tactic =
  let a,b = dest_pair(rand(rand(concl th))) in
  EXISTS_TAC a THEN EXISTS_TAC b THEN REWRITE_TAC[th];;

(* The product formula for a general model over a field.                     *)

let MRA_ADD_PRODUCT_GEN = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x1 y1 x2 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                               (ring_mul f a1 x0)) a3 = ring_0 f /\
        ring_mul f a1 y0 =
        ring_add f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                     (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))) a4 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2)
        ==> ?x3 y3 x4 y4.
              ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
              SOME(x3,y3) /\
              ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1))
               (ec_neg(f,a1,a2,a3,a4,a6) (SOME(x2,y2))) = SOME(x4,y4) /\
              ring_mul f (ring_mul f (ring_sub f x3 x0) (ring_sub f x4 x0))
                         (ring_pow f (ring_sub f x1 x2) 2) =
              ring_add f (ring_pow f (ring_mul f (ring_sub f x1 x0)
                                                 (ring_sub f x2 x0)) 2)
               (ring_mul f
                 (ring_sub f
                   (ring_add f
                     (ring_add f (ring_pow f y0 2)
                                 (ring_mul f a1 (ring_mul f x0 y0)))
                     (ring_mul f a3 y0))
                   (ring_add f
                     (ring_add f
                       (ring_add f (ring_pow f x0 3)
                                   (ring_mul f a2 (ring_pow f x0 2)))
                       (ring_mul f a4 x0))
                     a6))
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_of_num f 4) (ring_sub f x1 x0))
                     (ring_mul f (ring_of_num f 4) (ring_sub f x2 x0)))
                   (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x2:A,y2:A)`] EC_CURVE_NEG) THEN
  ASM_REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MRA_EXISTS_SOME_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`;
                 `ring_neg f (ring_add f y2 (ring_add f (ring_mul f a1 x2)
                                                        a3)):A`]
    EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[ec_neg] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MRA_EXISTS_SOME_TAC))) THEN
  SUBGOAL_THEN
   `ring_mul f l (ring_sub f (ring_sub f x2 x0) (ring_sub f x1 x0)) =
    ring_sub f (ring_sub f y2 y0) (ring_sub f y1 (y0:A)) /\
    ring_mul f l' (ring_sub f (ring_sub f x2 x0) (ring_sub f x1 x0)) =
    ring_sub f (ring_sub f (ring_neg f (ring_sub f y2 y0))
                           (ring_mul f a1 (ring_sub f x2 x0)))
               (ring_sub f y1 (y0:A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 (y1:A)`;
      UNDISCH_TAC
       `ring_mul f l' (ring_sub f x2 x1) =
        ring_sub f
         (ring_neg f (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)))
         (y1:A)` THEN
      UNDISCH_TAC
       `ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                               (ring_mul f a1 x0)) a3 =
        ring_0 (f:A ring)`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve] o
    check (fun th -> concl th =
     `ec_curve (f,a1,a2,a3,a4,a6) (SOME(x1:A,y1:A))`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve] o
    check (fun th -> concl th =
     `ec_curve (f,a1,a2,a3,a4,a6) (SOME(x2:A,y2:A))`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `x1:A`; `y1:A`] MRA_CENTRED) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `x2:A`; `y2:A`] MRA_CENTRED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A`;
    `ring_sub f
      (ring_add f
        (ring_add f (ring_pow f y0 2) (ring_mul f a1 (ring_mul f x0 y0)))
        (ring_mul f a3 y0))
      (ring_add f
        (ring_add f
          (ring_add f (ring_pow f x0 3) (ring_mul f a2 (ring_pow f x0 2)))
          (ring_mul f a4 x0))
        a6):A`;
    `ring_sub f x1 x0:A`; `ring_sub f y1 y0:A`;
    `ring_sub f x2 x0:A`; `ring_sub f y2 y0:A`; `l:A`; `l':A`]
   MRA_PRODUCT_SLOPES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN EXISTS_TAC `f:A ring` THEN
  EXISTS_TAC `ring_pow f (ring_sub f (ring_sub f x2 x0)
                                     (ring_sub f x1 x0)) 2:A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; ARITH_EQ] THEN
    SUBGOAL_THEN `ring_sub f (ring_sub f x2 x0) (ring_sub f x1 x0) =
                  ring_sub f x2 (x1:A)` SUBST1_TAC THENL
     [ZCC_PURE_RING_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[]];
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    free_in `l':A` (concl th) && free_in `l:A` (concl th))) THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  BINOP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ec_b2] THEN ZCC_PURE_RING_TAC);;

let EC_CENTRE_ADD_PRODUCT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 x0 y0 x1 y1 x2 y2.
        field k /\ x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ~(x1 = x2)
        ==> ?x3 y3 x4 y4.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2)) = SOME(x3,y3) /\
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                 (SOME(x2,y2))) = SOME(x4,y4) /\
              ring_mul k (ring_mul k (ring_sub k x3 x0) (ring_sub k x4 x0))
                         (ring_pow k (ring_sub k x1 x2) 2) =
              ring_add k (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                       (ring_sub k x2 x0))
                           2)
               (ring_mul k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                 (ring_add k
                   (ring_add k (ring_mul k (ring_of_num k 4)
                                 (ring_sub k x1 x0))
                               (ring_mul k (ring_of_num k 4)
                                 (ring_sub k x2 x0)))
                   (ring_add k (ring_of_int k
                                 (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                     (ring_mul k (ring_of_num k 12) x0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x1:A`; `y1:A`;
                 `x2:A`; `y2:A`] MRA_ADD_PRODUCT_GEN) THEN
  ASM_REWRITE_TAC[RING_OF_INT; ec_centre_value; ZCC_INT_INVARIANTS]);;

(* ------------------------------------------------------------------------- *)
(* Doubling: X(2P) (2y + a1 x + a3)^2 = X^4 + 8 F0 X + beta F0.              *)
(* ------------------------------------------------------------------------- *)

(* The critical equations solved for a3 and a4.                              *)

let MRA_CRIT_SOLVE = prove
 (`!r a1 a2 a3 a4 x0 y0:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ x0 IN ring_carrier r /\ y0 IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                               (ring_mul r a1 x0)) a3 = ring_0 r /\
        ring_mul r a1 y0 =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))) a4
        ==> a3 = ring_neg r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                                        (ring_mul r a1 x0)) /\
            a4 = ring_sub r (ring_mul r a1 y0)
                  (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                              (ring_mul r (ring_of_num r 2)
                                          (ring_mul r a2 x0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

(* Doubling in centred coordinates (l the tangent slope).                    *)

let MRA_DOUBLE_CORE = prove
 (`!r a1 c f0 X Y l:A.
        a1 IN ring_carrier r /\ c IN ring_carrier r /\ f0 IN ring_carrier r /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\ l IN ring_carrier r /\
        ring_add r
         (ring_sub r
           (ring_sub r (ring_add r (ring_pow r Y 2)
                                   (ring_mul r a1 (ring_mul r X Y)))
                       (ring_mul r c (ring_pow r X 2)))
           (ring_pow r X 3)) f0 = ring_0 r /\
        ring_mul r l (ring_add r (ring_mul r (ring_of_num r 2) Y)
                                 (ring_mul r a1 X)) =
        ring_sub r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r X 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r c X)))
         (ring_mul r a1 Y)
        ==> ring_mul r
             (ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r a1 l))
                         (ring_add r c (ring_mul r (ring_of_num r 2) X)))
             (ring_pow r (ring_add r (ring_mul r (ring_of_num r 2) Y)
                                     (ring_mul r a1 X)) 2) =
            ring_add r
             (ring_add r (ring_pow r X 4)
                         (ring_mul r (ring_of_num r 8) (ring_mul r f0 X)))
             (ring_mul r (ring_add r (ring_pow r a1 2)
                                     (ring_mul r (ring_of_num r 4) c)) f0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;
(* Doubling for a general model over a field.                                *)

let MRA_DOUBLE_GEN = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                               (ring_mul f a1 x0)) a3 = ring_0 f /\
        ring_mul f a1 y0 =
        ring_add f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                     (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))) a4 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y)
                                 (ring_mul f a1 x)) a3 = ring_0 f)
        ==> ?x3 y3.
              ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x3,y3) /\
              ring_mul f (ring_sub f x3 x0)
               (ring_pow f
                 (ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y)
                                         (ring_mul f a1 x)) a3) 2) =
              ring_add f
               (ring_add f (ring_pow f (ring_sub f x x0) 4)
                 (ring_mul f (ring_of_num f 8)
                   (ring_mul f
                     (ring_sub f
                       (ring_add f
                         (ring_add f (ring_pow f y0 2)
                                     (ring_mul f a1 (ring_mul f x0 y0)))
                         (ring_mul f a3 y0))
                       (ring_add f
                         (ring_add f
                           (ring_add f (ring_pow f x0 3)
                                       (ring_mul f a2 (ring_pow f x0 2)))
                           (ring_mul f a4 x0))
                         a6))
                     (ring_sub f x x0))))
               (ring_mul f
                 (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                             (ring_mul f (ring_of_num f 12) x0))
                 (ring_sub f
                   (ring_add f
                     (ring_add f (ring_pow f y0 2)
                                 (ring_mul f a1 (ring_mul f x0 y0)))
                     (ring_mul f a3 y0))
                   (ring_add f
                     (ring_add f
                       (ring_add f (ring_pow f x0 3)
                                   (ring_mul f a2 (ring_pow f x0 2)))
                       (ring_mul f a4 x0))
                     a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `x:A`; `y:A`] EC_ADD_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y)
                               (ring_mul f a1 x)) a3 = ring_0 (f:A ring))` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MRA_EXISTS_SOME_TAC))) THEN
  SUBGOAL_THEN
   `ring_mul f l (ring_add f (ring_mul f (ring_of_num f 2) (ring_sub f y y0))
                             (ring_mul f a1 (ring_sub f x x0))) =
    ring_sub f
     (ring_add f
       (ring_mul f (ring_of_num f 3) (ring_pow f (ring_sub f x x0) 2))
       (ring_mul f (ring_of_num f 2)
         (ring_mul f (ring_add f a2 (ring_mul f (ring_of_num f 3) x0))
                     (ring_sub f x x0))))
     (ring_mul f a1 (ring_sub f y (y0:A)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul f l
       (ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3)) =
      ring_sub f
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x)) a4))
       (ring_mul f a1 (y:A))` THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `x0:A`; `y0:A`]
      MRA_CRIT_SOLVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `x:A`; `y:A`] MRA_CENTRED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A`;
    `ring_sub f
      (ring_add f
        (ring_add f (ring_pow f y0 2) (ring_mul f a1 (ring_mul f x0 y0)))
        (ring_mul f a3 y0))
      (ring_add f
        (ring_add f
          (ring_add f (ring_pow f x0 3) (ring_mul f a2 (ring_pow f x0 2)))
          (ring_mul f a4 x0))
        a6):A`;
    `ring_sub f x x0:A`; `ring_sub f y y0:A`; `l:A`] MRA_DOUBLE_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN BINOP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `x0:A`; `y0:A`]
      MRA_CRIT_SOLVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ZCC_PURE_RING_TAC;
    REWRITE_TAC[ec_b2] THEN ZCC_PURE_RING_TAC]);;

let EC_CENTRE_DOUBLE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 x0 y0 x y.
        field k /\ x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y)) /\
        ~(ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                 (ring_mul k (ring_of_int k A1) x))
                     (ring_of_int k A3) = ring_0 k)
        ==> ?x3 y3.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x,y))
               (SOME(x,y)) = SOME(x3,y3) /\
              ring_mul k (ring_sub k x3 x0)
               (ring_pow k
                 (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                         (ring_mul k (ring_of_int k A1) x))
                             (ring_of_int k A3)) 2) =
              ring_add k
               (ring_add k (ring_pow k (ring_sub k x x0) 4)
                           (ring_mul k (ring_of_num k 8)
                              (ring_mul k (ec_centre_value k (A1,A2,A3,A4,A6)
                                            (x0,y0))
                                (ring_sub k x x0))))
               (ring_mul k (ring_add k (ring_of_int k
                                         (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                             (ring_mul k (ring_of_num k 12) x0))
                 (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x:A`; `y:A`]
    MRA_DOUBLE_GEN) THEN
  ASM_REWRITE_TAC[RING_OF_INT; ec_centre_value; ZCC_INT_INVARIANTS]);;

(* ------------------------------------------------------------------------- *)
(* Shallow points: s = Y / X satisfies s^2 + a1 s - (a2 + 3 x0) =            *)
(* X - F0 / X^2.                                                             *)
(* ------------------------------------------------------------------------- *)

let EC_NODE_SLOPE_SHALLOW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x x0) 2) IN m
        ==> ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
            ring_sub k y y0 IN m /\
            ring_sub k
             (ring_add k
               (ring_pow k (ring_div k (ring_sub k y y0) (ring_sub k x x0)) 2)
               (ring_mul k (ring_of_int k A1)
                  (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
             (ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0))
            IN m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x:A`; `y:A`]
    MRA_CENTRED) THEN
  ASM_REWRITE_TAC[RING_OF_INT; GSYM ec_centre_value] THEN DISCH_TAC THEN
  ABBREV_TAC `F0 = ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)` THEN
  SUBGOAL_THEN `(F0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k x x0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN ring_carrier k /\
                ring_sub k y y0 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP RING_INV_POW (ASSUME
   `ring_sub k x x0 IN ring_carrier (k:A ring)`)]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x x0:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x x0:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `X = ring_sub k x (x0:A)` THEN
  ABBREV_TAC `Y = ring_sub k y (y0:A)` THEN
  ABBREV_TAC `w = ring_inv k (X:A)` THEN
  ABBREV_TAC `a1 = ring_of_int k A1:A` THEN
  ABBREV_TAC
   `c = ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0):A` THEN
  SUBGOAL_THEN `(a1:A) IN v /\ (c:A) IN v /\ (X:A) IN v`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN EXPAND_TAC "c" THEN REPEAT CONJ_TAC THEN
    MRA_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a1:A) IN ring_carrier k /\ (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k (ring_mul k Y w) 2)
                           (ring_mul k a1 (ring_mul k Y w))) c =
    ring_sub k X (ring_mul k F0 (ring_pow k w 2)):A`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k X w = ring_1 k:A` THEN
    UNDISCH_TAC
     `ring_add k
       (ring_sub k
         (ring_sub k (ring_add k (ring_pow k Y 2)
                                 (ring_mul k a1 (ring_mul k X Y)))
                     (ring_mul k c (ring_pow k X 2)))
         (ring_pow k X 3)) F0 = ring_0 k:A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k Y w IN (v:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_MONIC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`; `a1:A`;
      `ring_neg k (ring_add k c (ring_sub k X
                    (ring_mul k F0 (ring_pow k w 2)))):A`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sub k (ring_add k (ring_pow k (ring_mul k Y w) 2)
                             (ring_mul k a1 (ring_mul k Y w))) c =
      ring_sub k X (ring_mul k F0 (ring_pow k w 2)):A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `Y = ring_mul k (ring_mul k Y w) X:A` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul k X w = ring_1 k:A` THEN ZCC_PURE_RING_TAC;
      MRA_MEM_TAC];
    MRA_MEM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Antipodal points (X in m, X^2 / F0 in v) add into E_0.                    *)
(* ------------------------------------------------------------------------- *)

(* At an antipodal point, with f0 i = 1: U = Y - a X and W = Y - b X are     *)
(* in m, U^2 i and W^2 i are units, and U W i is in v.                       *)

let MRA_ANTI_POINT = prove
 (`!(k:A ring) v m a b X Y f0 i.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ b IN v /\ X IN m /\ Y IN ring_carrier k /\
        f0 IN m /\ i IN ring_carrier k /\ ring_mul k f0 i = ring_1 k /\
        ring_mul k (ring_pow k X 2) i IN v /\
        ring_mul k (ring_sub k Y (ring_mul k a X))
                   (ring_sub k Y (ring_mul k b X)) =
        ring_sub k (ring_pow k X 3) f0
        ==> ring_sub k Y (ring_mul k a X) IN m /\
            ring_sub k Y (ring_mul k b X) IN m /\
            ring_mul k (ring_pow k (ring_sub k Y (ring_mul k a X)) 2) i IN v /\
            ~(ring_mul k (ring_pow k (ring_sub k Y (ring_mul k a X)) 2) i
              IN m) /\
            ring_mul k (ring_pow k (ring_sub k Y (ring_mul k b X)) 2) i IN v /\
            ~(ring_mul k (ring_pow k (ring_sub k Y (ring_mul k b X)) 2) i
              IN m) /\
            ring_mul k (ring_mul k (ring_sub k Y (ring_mul k a X))
                                   (ring_sub k Y (ring_mul k b X))) i IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    X IN ring_carrier k /\ f0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `U = ring_sub k Y (ring_mul k a X):A` THEN
  ABBREV_TAC `W = ring_sub k Y (ring_mul k b X):A` THEN
  ABBREV_TAC `e = ring_mul k (ring_pow k X 2) i:A` THEN
  SUBGOAL_THEN `(U:A) IN ring_carrier k /\ (W:A) IN ring_carrier k /\
                (e:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN EXPAND_TAC "W" THEN EXPAND_TAC "e" THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k U W) i IN v /\
    ~(ring_mul k (ring_mul k U W) i IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_mul k U W) i = ring_sub k (ring_mul k X e) (ring_1 k):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul k U W = ring_sub k (ring_pow k X 3) (f0:A)` THEN
      UNDISCH_TAC `ring_mul k f0 i = ring_1 k:A` THEN
      UNDISCH_TAC `ring_mul k (ring_pow k X 2) i = e:A` THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [MRA_MEM_TAC; DISCH_TAC] THEN
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k = ring_sub k (ring_mul k X e)
                             (ring_sub k (ring_mul k X e) (ring_1 k)):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRA_MEM_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `p = ring_mul k (ring_mul k U W) i:A` THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_pow k U 2) i)
               (ring_mul k (ring_pow k W 2) i) =
    ring_pow k p 2 /\
    ring_add k (ring_mul k (ring_pow k U 2) i)
               (ring_mul k (ring_pow k W 2) i) =
    ring_add k (ring_mul k (ring_pow k (ring_sub k b a) 2) e)
               (ring_mul k (ring_of_num k 2) p):A`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k (ring_mul k U W) i = p:A` THEN
    UNDISCH_TAC `ring_mul k (ring_pow k X 2) i = e:A` THEN
    UNDISCH_TAC `ring_sub k Y (ring_mul k b X) = W:A` THEN
    UNDISCH_TAC `ring_sub k Y (ring_mul k a X) = U:A` THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    CONJ_TAC THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul k (ring_pow k U 2) i:A` THEN
  ABBREV_TAC `w = ring_mul k (ring_pow k W 2) i:A` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN EXPAND_TAC "w" THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN v /\ (w:A) IN v` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    (MATCH_MP_TAC ZCC_VAL_MONIC THEN
     MAP_EVERY EXISTS_TAC
      [`k:A ring`; `m:A->bool`; `ring_neg k (ring_add k u w):A`;
       `ring_mul k u w:A`] THEN
     REPEAT CONJ_TAC THENL
      [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
       ASM_REWRITE_TAC[] THEN MRA_MEM_TAC;
       ASM_REWRITE_TAC[] THEN MRA_MEM_TAC;
       ASM_REWRITE_TAC[];
       ZCC_PURE_RING_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `~((u:A) IN m) /\ ~((w:A) IN m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((p:A) IN m)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `2`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `ring_mul k u w = ring_pow k p 2:A` (SUBST1_TAC o SYM) THEN
    MRA_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k U 2 = ring_mul k u f0 /\
                ring_pow k W 2 = ring_mul k w (f0:A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k (ring_pow k W 2) i = w:A` THEN
    UNDISCH_TAC `ring_mul k (ring_pow k U 2) i = u:A` THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN CONJ_TAC THEN
    UNDISCH_TAC `ring_mul k f0 i = ring_1 k:A` THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:A) IN m /\ (W:A) IN m` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `2`] THEN
    ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL [ALL_TAC; MRA_MEM_TAC]) THEN
    MATCH_MP_TAC MRA_VAL_SQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The chord through two antipodal points (slope l):                         *)
(* (l - a)(l - b) - X1 - X2 is not in m.                                     *)

let MRA_ANTI_CHORD = prove
 (`!(k:A ring) v m a b X1 Y1 X2 Y2 f0 i l.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ b IN v /\ ~(ring_sub k a b IN m) /\
        X1 IN m /\ X2 IN m /\ Y1 IN ring_carrier k /\ Y2 IN ring_carrier k /\
        l IN ring_carrier k /\
        f0 IN m /\ i IN ring_carrier k /\ ring_mul k f0 i = ring_1 k /\
        ring_mul k (ring_pow k X1 2) i IN v /\
        ring_mul k (ring_pow k X2 2) i IN v /\
        ring_mul k (ring_sub k Y1 (ring_mul k a X1))
                   (ring_sub k Y1 (ring_mul k b X1)) =
        ring_sub k (ring_pow k X1 3) f0 /\
        ring_mul k (ring_sub k Y2 (ring_mul k a X2))
                   (ring_sub k Y2 (ring_mul k b X2)) =
        ring_sub k (ring_pow k X2 3) f0 /\
        ~(X1 = X2) /\
        ring_mul k l (ring_sub k X2 X1) = ring_sub k Y2 Y1
        ==> ~(ring_sub k (ring_mul k (ring_sub k l a) (ring_sub k l b))
                         (ring_add k X1 X2) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    X1 IN ring_carrier k /\ X2 IN ring_carrier k /\ f0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a:A) IN v`; `(b:A) IN v`; `(X1:A) IN m`; `(X2:A) IN m`;
      `(f0:A) IN m`; `m SUBSET (v:A->bool)`;
      `v SUBSET ring_carrier (k:A ring)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`; `b:A`;
                 `X1:A`; `Y1:A`; `f0:A`; `i:A`] MRA_ANTI_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`; `b:A`;
                 `X2:A`; `Y2:A`; `f0:A`; `i:A`] MRA_ANTI_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_add k
     (ring_mul k (ring_sub k l a) (ring_sub k Y2 (ring_mul k b X2)))
     (ring_mul k (ring_sub k l b) (ring_sub k Y1 (ring_mul k a X1))) =
    ring_add k (ring_pow k X1 2)
     (ring_add k (ring_mul k X1 X2) (ring_pow k X2 2)):A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_sub k X2 X1:A`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul k l (ring_sub k X2 X1) = ring_sub k Y2 (Y1:A)` THEN
    UNDISCH_TAC
     `ring_mul k (ring_sub k Y1 (ring_mul k a X1))
                 (ring_sub k Y1 (ring_mul k b X1)) =
      ring_sub k (ring_pow k X1 3) (f0:A)` THEN
    UNDISCH_TAC
     `ring_mul k (ring_sub k Y2 (ring_mul k a X2))
                 (ring_sub k Y2 (ring_mul k b X2)) =
      ring_sub k (ring_pow k X2 3) (f0:A)` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_add k (ring_pow k X1 2)
     (ring_add k (ring_mul k X1 X2) (ring_pow k X2 2))) i IN (v:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul k (ring_mul k X1 X2) i IN (v:A->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MRA_VAL_SQ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow k (ring_mul k (ring_mul k X1 X2) i) 2 =
        ring_mul k (ring_mul k (ring_pow k X1 2) i)
                   (ring_mul k (ring_pow k X2 2) i):A`
      SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRA_MEM_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_add k (ring_pow k X1 2)
       (ring_add k (ring_mul k X1 X2) (ring_pow k X2 2))) i =
      ring_add k (ring_mul k (ring_pow k X1 2) i)
       (ring_add k (ring_mul k (ring_mul k X1 X2) i)
                   (ring_mul k (ring_pow k X2 2) i)):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRA_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k Y1 (ring_mul k a X1) IN ring_carrier k /\
    ring_sub k Y2 (ring_mul k b X2) IN ring_carrier k /\
    ring_sub k l a IN ring_carrier k /\ ring_sub k l b IN ring_carrier k /\
    ring_add k (ring_pow k X1 2)
     (ring_add k (ring_mul k X1 X2) (ring_pow k X2 2)) IN
    ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC `U1 = ring_sub k Y1 (ring_mul k a X1):A` THEN
  ABBREV_TAC `W2 = ring_sub k Y2 (ring_mul k b X2):A` THEN
  ABBREV_TAC `la = ring_sub k l a:A` THEN
  ABBREV_TAC `lb = ring_sub k l b:A` THEN
  ABBREV_TAC
   `Q = ring_add k (ring_pow k X1 2)
         (ring_add k (ring_mul k X1 X2) (ring_pow k X2 2)):A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul k la lb IN (m:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k la lb =
      ring_add k (ring_sub k (ring_mul k la lb) (ring_add k X1 X2))
                 (ring_add k X1 X2):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRA_MEM_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(la:A) IN v` THENL
   [SUBGOAL_THEN `(lb:A) IN v` ASSUME_TAC THENL
     [SUBGOAL_THEN `lb = ring_add k la (ring_sub k a b):A` SUBST1_TAC THENL
       [EXPAND_TAC "la" THEN EXPAND_TAC "lb" THEN ZCC_PURE_RING_TAC;
        MRA_MEM_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `la:A`; `lb:A`]
      ZCC_VAL_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `~((lb:A) IN m)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(ring_sub k a b IN (m:A->bool))` THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_sub k a b = ring_sub k lb la:A` SUBST1_TAC THENL
         [EXPAND_TAC "la" THEN EXPAND_TAC "lb" THEN ZCC_PURE_RING_TAC;
          MRA_MEM_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_pow k lb 2) (ring_mul k (ring_pow k U1 2) i) =
        ring_add k
         (ring_sub k (ring_mul k (ring_pow k (ring_mul k Q i) 2) f0)
           (ring_mul k (ring_of_num k 2)
             (ring_mul k la (ring_mul k (ring_mul k Q i) W2))))
         (ring_mul k (ring_pow k la 2) (ring_mul k (ring_pow k W2 2) i)):A`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_add k (ring_mul k la W2) (ring_mul k lb U1) = Q:A` THEN
        UNDISCH_TAC `ring_mul k f0 i = ring_1 k:A` THEN ZCC_PURE_RING_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ring_mul k (ring_pow k lb 2) (ring_mul k (ring_pow k U1 2) i) IN
          (m:A->bool))`
      MP_TAC THENL
       [MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
        DISCH_TAC THEN UNDISCH_TAC `~((lb:A) IN m)` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MRA_VAL_POW_M THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `2`] THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN MRA_MEM_TAC];
      SUBGOAL_THEN `~((la:A) IN m)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(ring_sub k a b IN (m:A->bool))` THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_sub k a b = ring_sub k lb la:A` SUBST1_TAC THENL
         [EXPAND_TAC "la" THEN EXPAND_TAC "lb" THEN ZCC_PURE_RING_TAC;
          MRA_MEM_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_pow k la 2) (ring_mul k (ring_pow k W2 2) i) =
        ring_add k
         (ring_sub k (ring_mul k (ring_pow k (ring_mul k Q i) 2) f0)
           (ring_mul k (ring_of_num k 2)
             (ring_mul k lb (ring_mul k (ring_mul k Q i) U1))))
         (ring_mul k (ring_pow k lb 2) (ring_mul k (ring_pow k U1 2) i)):A`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_add k (ring_mul k la W2) (ring_mul k lb U1) = Q:A` THEN
        UNDISCH_TAC `ring_mul k f0 i = ring_1 k:A` THEN ZCC_PURE_RING_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ring_mul k (ring_pow k la 2) (ring_mul k (ring_pow k W2 2) i) IN
          (m:A->bool))`
      MP_TAC THENL
       [MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
        DISCH_TAC THEN UNDISCH_TAC `~((la:A) IN m)` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MRA_VAL_POW_M THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `2`] THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN MRA_MEM_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((lb:A) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((la:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `la = ring_add k lb (ring_sub k b a):A` SUBST1_TAC THENL
     [EXPAND_TAC "la" THEN EXPAND_TAC "lb" THEN ZCC_PURE_RING_TAC;
      MRA_MEM_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `la:A`]
    MRA_VAL_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `lb:A`]
    MRA_VAL_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `la:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `lb:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_1 k = ring_mul k (ring_mul k la lb)
                          (ring_mul k (ring_inv k la) (ring_inv k lb)):A`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `la:A`] RING_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `lb:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC `ring_mul k la (ring_inv k la) = ring_1 k:A` THEN
    UNDISCH_TAC `ring_mul k lb (ring_inv k lb) = ring_1 k:A` THEN
    ZCC_PURE_RING_TAC;
    MRA_MEM_TAC]);;

(* The double of an antipodal point: X(2P) is not in m.                      *)

let MRA_ANTI_DOUBLE = prove
 (`!(k:A ring) v m a b X Y f0 i beta t.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ b IN v /\ X IN m /\ Y IN ring_carrier k /\
        f0 IN m /\ i IN ring_carrier k /\ ring_mul k f0 i = ring_1 k /\
        ring_mul k (ring_pow k X 2) i IN v /\
        ring_mul k (ring_sub k Y (ring_mul k a X))
                   (ring_sub k Y (ring_mul k b X)) =
        ring_sub k (ring_pow k X 3) f0 /\
        beta IN v /\ ~(beta IN m) /\ t IN ring_carrier k /\
        ring_mul k t
         (ring_pow k (ring_add k (ring_sub k Y (ring_mul k a X))
                                 (ring_sub k Y (ring_mul k b X))) 2) =
        ring_add k
         (ring_add k (ring_pow k X 4)
                     (ring_mul k (ring_of_num k 8) (ring_mul k f0 X)))
         (ring_mul k beta f0)
        ==> ~(t IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    X IN ring_carrier k /\ f0 IN ring_carrier k /\ beta IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a:A) IN v`; `(b:A) IN v`; `(X:A) IN m`; `(f0:A) IN m`;
      `(beta:A) IN v`; `m SUBSET (v:A->bool)`;
      `v SUBSET ring_carrier (k:A ring)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`; `b:A`;
                 `X:A`; `Y:A`; `f0:A`; `i:A`] MRA_ANTI_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_pow k (ring_add k (ring_sub k Y (ring_mul k a X))
                             (ring_sub k Y (ring_mul k b X))) 2) i IN
    (v:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k
       (ring_pow k (ring_add k (ring_sub k Y (ring_mul k a X))
                               (ring_sub k Y (ring_mul k b X))) 2) i =
      ring_add k
       (ring_add k
         (ring_mul k (ring_pow k (ring_sub k Y (ring_mul k a X)) 2) i)
         (ring_mul k (ring_of_num k 2)
           (ring_mul k (ring_mul k (ring_sub k Y (ring_mul k a X))
                                   (ring_sub k Y (ring_mul k b X))) i)))
       (ring_mul k (ring_pow k (ring_sub k Y (ring_mul k b X)) 2) i):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRA_MEM_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((beta:A) IN m)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beta =
    ring_sub k
     (ring_mul k t
       (ring_mul k
         (ring_pow k (ring_add k (ring_sub k Y (ring_mul k a X))
                                 (ring_sub k Y (ring_mul k b X))) 2) i))
     (ring_add k (ring_mul k (ring_pow k X 2)
                             (ring_mul k (ring_pow k X 2) i))
                 (ring_mul k (ring_of_num k 8) X)):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul k f0 i = ring_1 k:A` THEN
    UNDISCH_TAC
     `ring_mul k t
       (ring_pow k (ring_add k (ring_sub k Y (ring_mul k a X))
                               (ring_sub k Y (ring_mul k b X))) 2) =
      ring_add k
       (ring_add k (ring_pow k X 4)
                   (ring_mul k (ring_of_num k 8) (ring_mul k f0 X)))
       (ring_mul k beta (f0:A))` THEN
    ZCC_PURE_RING_TAC;
    MRA_MEM_TAC]);;

(* A point not congruent to the critical centre is in E_0                    *)
(* (EC_ZERO_COMPONENT_NODE).                                                 *)

let MRA_ZERO_COMPONENT_CENTRE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ~(ring_sub k x x0 IN m)
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`; `x:A`;
                `y:A`] EC_ZERO_COMPONENT_NODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; ASM_REWRITE_TAC[]]);;

let EC_ZERO_COMPONENT_ADD_ANTIPODAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\
        ring_div k (ring_pow k (ring_sub k x1 x0) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
        ring_sub k x2 x0 IN m /\
        ring_div k (ring_pow k (ring_sub k x2 x0) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(SPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_TANGENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_critical_centre]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [th])) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x0:A) IN v`; `(y0:A) IN v`; `v SUBSET ring_carrier (k:A ring)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ y1 IN ring_carrier k /\
    x2 IN ring_carrier k /\ y2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (SOME(x1:A,y1:A))`;
      `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (SOME(x2:A,y2:A))`] THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x1:A`; `y1:A`]
    MRA_CENTRED) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x2:A`; `y2:A`]
    MRA_CENTRED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN
    UNDISCH_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x2:A,y2:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN
    UNDISCH_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x1:A,y1:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ec_centre_value]) THEN
  ABBREV_TAC `F0 = ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
                F0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a:A) IN v`; `(b:A) IN v`; `(F0:A) IN m`; `m SUBSET (v:A->bool)`;
      `v SUBSET ring_carrier (k:A ring)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k (ring_sub k y1 y0)
                           (ring_mul k a (ring_sub k x1 x0)))
               (ring_sub k (ring_sub k y1 y0)
                           (ring_mul k b (ring_sub k x1 x0))) =
    ring_sub k (ring_pow k (ring_sub k x1 x0) 3) F0 /\
    ring_mul k (ring_sub k (ring_sub k y2 y0)
                           (ring_mul k a (ring_sub k x2 x0)))
               (ring_sub k (ring_sub k y2 y0)
                           (ring_mul k b (ring_sub k x2 x0))) =
    ring_sub k (ring_pow k (ring_sub k x2 x0) 3) (F0:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_add k
         (ring_sub k
           (ring_sub k
             (ring_add k (ring_pow k (ring_sub k y1 y0) 2)
               (ring_mul k (ring_of_int k A1)
                 (ring_mul k (ring_sub k x1 x0) (ring_sub k y1 y0))))
             (ring_mul k
               (ring_add k (ring_of_int k A2)
                           (ring_mul k (ring_of_num k 3) x0))
               (ring_pow k (ring_sub k x1 x0) 2)))
           (ring_pow k (ring_sub k x1 x0) 3))
         F0 = ring_0 (k:A ring)`;
      UNDISCH_TAC
       `ring_add k
         (ring_sub k
           (ring_sub k
             (ring_add k (ring_pow k (ring_sub k y2 y0) 2)
               (ring_mul k (ring_of_int k A1)
                 (ring_mul k (ring_sub k x2 x0) (ring_sub k y2 y0))))
             (ring_mul k
               (ring_add k (ring_of_int k A2)
                           (ring_mul k (ring_of_num k 3) x0))
               (ring_pow k (ring_sub k x2 x0) 2)))
           (ring_pow k (ring_sub k x2 x0) 3))
         F0 = ring_0 (k:A ring)`] THEN
    UNDISCH_TAC `ring_add k a b = ring_neg k (ring_of_int k A1):A` THEN
    UNDISCH_TAC
     `ring_mul k a b =
      ring_neg k (ring_add k (ring_of_int k A2)
                             (ring_mul k (ring_of_num k 3) (x0:A)))` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `F0:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `F0:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  ASM_CASES_TAC `x1:A = x2` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_CASES_TAC
     `ring_add k y1
       (ring_add k y2 (ring_add k (ring_mul k (ring_of_int k A1) x1)
                                  (ring_of_int k A3))) =
      ring_0 (k:A ring)`
    THENL
     [SUBGOAL_THEN
       `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1)) (SOME(x1:A,y2)) = NONE`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; REWRITE_TAC[ec_zero_component]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `x1:A`; `y1:A`; `y2:A`]
      EC_CURVE_SAME_X) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `~(ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y1)
                               (ring_mul k (ring_of_int k A1) x1))
                   (ring_of_int k A3) = ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(ring_add k y1 (ring_add k y1 (ring_add k
           (ring_mul k (ring_of_int k A1) x1) (ring_of_int k A3))) =
          ring_0 (k:A ring))` THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                  `A6:int`; `x0:A`; `y0:A`; `x1:A`; `y1:A`]
      EC_CENTRE_DOUBLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
     (CONJUNCTS_THEN2 (fun th -> SUBST1_TAC th THEN ASSUME_TAC th)
       (ASSUME_TAC o REWRITE_RULE[ASSUME
         `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0) = F0`])))) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x1:A,y1:A)`;
                   `SOME(x1:A,y1:A)`] EC_CURVE_ADD) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
    MATCH_MP_TAC MRA_ZERO_COMPONENT_CENTRE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MRA_ANTI_DOUBLE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->bool`; `a:A`; `b:A`; `ring_sub k x1 x0:A`;
      `ring_sub k y1 y0:A`; `F0:A`; `ring_inv k F0:A`;
      `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                  (ring_mul k (ring_of_num k 12) x0):A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MRA_MEM_TAC;
      UNDISCH_TAC
       `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))` THEN
      REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN RING_CARRIER_TAC;
      SUBGOAL_THEN
       `ring_add k
         (ring_sub k (ring_sub k y1 y0) (ring_mul k a (ring_sub k x1 x0)))
         (ring_sub k (ring_sub k y1 y0) (ring_mul k b (ring_sub k x1 x0))) =
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y1)
                               (ring_mul k (ring_of_int k A1) x1))
                   (ring_of_int k A3):A`
      SUBST1_TAC THENL
       [UNDISCH_TAC `ring_add k a b = ring_neg k (ring_of_int k A1):A` THEN
        UNDISCH_TAC
         `ring_add k
           (ring_add k (ring_mul k (ring_of_num k 2) y0)
                       (ring_mul k (ring_of_int k A1) x0))
           (ring_of_int k A3) = ring_0 (k:A ring)` THEN
        ZCC_PURE_RING_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_ADD_EXPLICIT) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> SUBST1_TAC th THEN
                                           ASSUME_TAC th)))) THEN
    MATCH_MP_TAC MRA_ZERO_COMPONENT_CENTRE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rand(concl th)) &&
        fst(dest_const(rator(rand(concl th)))) = "SOME")) THEN
      MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k
       (ring_sub k
         (ring_add k (ring_pow k l 2) (ring_mul k (ring_of_int k A1) l))
         (ring_add k (ring_of_int k A2) (ring_add k x1 x2))) x0 =
      ring_sub k (ring_mul k (ring_sub k l a) (ring_sub k l b))
                 (ring_add k (ring_sub k x1 x0) (ring_sub k x2 x0)):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_add k a b = ring_neg k (ring_of_int k A1):A` THEN
      UNDISCH_TAC
       `ring_mul k a b =
        ring_neg k (ring_add k (ring_of_int k A2)
                               (ring_mul k (ring_of_num k 3) (x0:A)))` THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MRA_ANTI_CHORD THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->bool`; `ring_sub k y1 y0:A`; `ring_sub k y2 y0:A`; `F0:A`;
      `ring_inv k F0:A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~(x1:A = x2)` THEN REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `ring_add k (ring_sub k x1 x0) (x0:A)` THEN
      CONJ_TAC THENL [ZCC_PURE_RING_TAC; ASM_REWRITE_TAC[]] THEN
      ZCC_PURE_RING_TAC;
      UNDISCH_TAC
       `ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 (y1:A)` THEN
      ZCC_PURE_RING_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Points of the same level: differences, and the level calculus.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1. A small valuation calculus for a valuation subring v of a field   *)
(* k with maximal ideal m: closure rules for v, for m, for the complement    *)
(* of m (with the units as v minus m) and for the complement of v, and a     *)
(* backward-chaining tactic MRC_VAL_TAC using them.                          *)
(* ------------------------------------------------------------------------- *)

let MRC_SUB_IDS = prove
 (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r (ring_add r x y) y = x /\
            ring_sub r (ring_add r x y) x = y /\
            ring_add r (ring_sub r x y) y = x /\
            ring_sub r x (ring_sub r x y) = y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let MRC_VAL_BASIC = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k
        ==> (~(x IN v) <=> ~(x = ring_0 k) /\ ring_inv k x IN m) /\
            (~(x = ring_0 k) /\ ~(x IN m) ==> ring_inv k x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL [MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_inv k x:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_INV]);;

let MRC_VAL_V = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x y. x IN v /\ y IN v ==> ring_add k x y IN v) /\
            (!x y. x IN v /\ y IN v ==> ring_sub k x y IN v) /\
            (!x y. x IN v /\ y IN v ==> ring_mul k x y IN v) /\
            (!x. x IN v ==> ring_neg k x IN v) /\
            (!x n. x IN v ==> ring_pow k x n IN v) /\
            (!n. ring_of_num k n IN v) /\
            (!n. ring_of_int k n IN v) /\
            ring_0 k IN v /\ ring_1 k IN v /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ ~(x IN m)
                 ==> ring_inv k x IN v) /\
            (!x y. x IN v /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   ~(y IN m)
                   ==> ring_div k x y IN v) /\
            (!x. x IN m ==> x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_MUL;
               IN_SUBRING_NEG; IN_SUBRING_POW; IN_SUBRING_NUM;
               IN_SUBRING_INT; IN_SUBRING_0; IN_SUBRING_1] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MRC_VAL_BASIC]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_MESON_TAC[MRC_VAL_BASIC]);;

let MRC_VAL_M = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x y. x IN m /\ y IN m ==> ring_add k x y IN m) /\
            (!x y. x IN m /\ y IN m ==> ring_sub k x y IN m) /\
            (!x. x IN m ==> ring_neg k x IN m) /\
            (!x y. x IN v /\ y IN m ==> ring_mul k x y IN m) /\
            (!x y. x IN m /\ y IN v ==> ring_mul k x y IN m) /\
            (!x n. x IN m /\ ~(n = 0) ==> ring_pow k x n IN m) /\
            (!x y. x IN m /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   ~(y IN m)
                   ==> ring_div k x y IN m) /\
            ring_0 k IN m /\
            (!x. x IN ring_carrier k /\ ~(x IN v) ==> ring_inv k x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; ring_pow] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM SET_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[MRC_VAL_BASIC];
    ASM_MESON_TAC[MRC_VAL_BASIC]]);;

let MRC_VAL_N = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x y. ~(x IN m) /\ y IN m /\ x IN ring_carrier k
                   ==> ~(ring_add k x y IN m)) /\
            (!x y. x IN m /\ ~(y IN m) /\ y IN ring_carrier k
                   ==> ~(ring_add k x y IN m)) /\
            (!x y. ~(x IN m) /\ y IN m /\ x IN ring_carrier k
                   ==> ~(ring_sub k x y IN m)) /\
            (!x y. x IN m /\ ~(y IN m) /\ y IN ring_carrier k
                   ==> ~(ring_sub k x y IN m)) /\
            (!x. ~(x IN m) /\ x IN ring_carrier k ==> ~(ring_neg k x IN m)) /\
            (!x y. x IN v /\ ~(x IN m) /\ y IN v /\ ~(y IN m)
                   ==> ~(ring_mul k x y IN m)) /\
            (!x n. x IN v /\ ~(x IN m) ==> ~(ring_pow k x n IN m)) /\
            (!x. x IN v /\ ~(x = ring_0 k) ==> ~(ring_inv k x IN m)) /\
            (!x y. ~(x IN m) /\ x IN ring_carrier k /\ y IN v /\
                   ~(y = ring_0 k)
                   ==> ~(ring_div k x y IN m)) /\
            ~(ring_1 k IN m) /\
            (!x. ~(x IN v) ==> ~(x IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRC_VAL_M) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN m ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `~((x:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_sub k (ring_add k x y) y:A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((y:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `y = ring_sub k (ring_add k x y) x:A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((x:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_add k (ring_sub k x y) y:A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((y:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `y = ring_sub k x (ring_sub k x y):A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((x:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_neg k (ring_neg k x):A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_NEG]; ASM_SIMP_TAC[]];
    ASM_MESON_TAC[ZCC_VAL_PRIME];
    GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `x:A`; `ring_pow k x n:A`] ZCC_VAL_PRIME) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
      VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((x:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_mul k (ring_div k x y) y:A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ASM_SIMP_TAC[]];
    ASM SET_TAC[]]);;

let MRC_VAL_NV = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x. x IN m /\ ~(x = ring_0 k) ==> ~(ring_inv k x IN v)) /\
            (!x y. ~(x IN v) /\ y IN v /\ x IN ring_carrier k
                   ==> ~(ring_add k x y IN v)) /\
            (!x y. x IN v /\ ~(y IN v) /\ y IN ring_carrier k
                   ==> ~(ring_add k x y IN v)) /\
            (!x y. ~(x IN v) /\ y IN v /\ x IN ring_carrier k
                   ==> ~(ring_sub k x y IN v)) /\
            (!x y. x IN v /\ ~(y IN v) /\ y IN ring_carrier k
                   ==> ~(ring_sub k x y IN v)) /\
            (!x. ~(x IN v) /\ x IN ring_carrier k ==> ~(ring_neg k x IN v)) /\
            (!x y. ~(x IN v) /\ ~(y IN m) /\ ~(y = ring_0 k) /\
                   x IN ring_carrier k /\ y IN ring_carrier k
                   ==> ~(ring_mul k x y IN v)) /\
            (!x y. ~(x IN m) /\ ~(x = ring_0 k) /\ ~(y IN v) /\
                   x IN ring_carrier k /\ y IN ring_carrier k
                   ==> ~(ring_mul k x y IN v)) /\
            (!x n. ~(x IN v) /\ ~(n = 0) /\ x IN ring_carrier k
                   ==> ~(ring_pow k x n IN v)) /\
            (!x y. ~(x IN v) /\ y IN v /\ ~(y = ring_0 k) /\
                   x IN ring_carrier k
                   ==> ~(ring_div k x y IN v)) /\
            (!x y. ~(x IN m) /\ ~(x = ring_0 k) /\ y IN m /\
                   ~(y = ring_0 k) /\ x IN ring_carrier k
                   ==> ~(ring_div k x y IN v))`,
  let nvt t = MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; t]
                MRC_VAL_BASIC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRC_VAL_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRC_VAL_M) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRC_VAL_N) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. ~(x IN v) /\ ~(y IN m) /\ ~(y = ring_0 k) /\
            x IN ring_carrier k /\ y IN ring_carrier k
            ==> ~(ring_mul k x y IN v)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    nvt `x:A` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    nvt `ring_mul k x y:A` THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; RING_INV_MUL] THEN
    DISCH_THEN(K ALL_TAC) THEN FIRST_X_ASSUM(MATCH_MP_TAC o
     check (fun th -> can (term_match [] `!x y. x IN m /\ y IN v
                                        ==> ring_mul k x y IN m`) (concl th)
                      && is_forall (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN nvt `ring_inv k x:A` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_INV; FIELD_INV_EQ_0];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((x:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_sub k (ring_add k x y) y:A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((y:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `y = ring_sub k (ring_add k x y) x:A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((x:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_add k (ring_sub k x y) y:A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((y:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `y = ring_sub k x (ring_sub k x y):A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MRC_SUB_IDS]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((x:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_neg k (ring_neg k x):A` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_NEG]; ASM_SIMP_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul k x y = ring_mul k y x:A` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN nvt `x:A` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN nvt `ring_pow k x n:A` THEN
    ASM_SIMP_TAC[RING_POW; RING_INV_POW; FIELD_IMP_INTEGRAL_DOMAIN;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_mul k x (ring_inv k y) =
                  ring_mul k (ring_inv k y) x:A` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    nvt `ring_inv k y:A` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_INV; FIELD_INV_EQ_0]]);;

let MRC_VAL_NZ = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x. ~(x IN m) ==> ~(x = ring_0 k)) /\
            (!x y. ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
                   x IN ring_carrier k /\ y IN ring_carrier k
                   ==> ~(ring_mul k x y = ring_0 k)) /\
            (!x n. ~(x = ring_0 k) /\ x IN ring_carrier k
                   ==> ~(ring_pow k x n = ring_0 k)) /\
            (!x y. ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
                   x IN ring_carrier k /\ y IN ring_carrier k
                   ==> ~(ring_div k x y = ring_0 k)) /\
            (!x. ~(x = ring_0 k) /\ x IN ring_carrier k
                 ==> ~(ring_inv k x = ring_0 k)) /\
            (!x. x IN v ==> x IN ring_carrier k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_DIV_EQ_0; FIELD_INV_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  ASM SET_TAC[]);;

(* The tactic: backward chaining with the rules above (instantiated at the   *)
(* valuation ring found in the assumptions), the carrier rules and numeral   *)
(* side conditions, with a depth bound.                                      *)

let MRC_VAL_RULES =
  let is_c s t = try fst(dest_const(fst(strip_comb t))) = s
                 with Failure _ -> false in
  fun (asl:(string*thm)list) ->
    let vth = snd(find (fun (_,th) -> is_c "valuation_subring" (concl th))
                       asl) in
    let k,v = match snd(strip_comb(concl vth)) with
                [k;v] -> k,v | _ -> failwith "MRC_VAL_RULES" in
    let mth = snd(find (fun (_,th) ->
                  let t = concl th in
                  is_c "maximal_ideal" t &&
                  (match snd(strip_comb t) with
                     [s;_] -> is_c "subring_generated" s &&
                              snd(strip_comb s) = [k;v]
                   | _ -> false)) asl) in
    let vm = CONJ vth mth in
    let carr = map (ISPEC k)
      [RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_POW; RING_INV; RING_DIV;
       RING_OF_NUM; RING_OF_INT; RING_0; RING_1] in
    let carr' = map (fun th -> try SPEC_ALL th with Failure _ -> th) carr in
    let rules = itlist (fun th l -> CONJUNCTS(MATCH_MP th vm) @ l)
      [MRC_VAL_V; MRC_VAL_M; MRC_VAL_N; MRC_VAL_NV; MRC_VAL_NZ] [] in
    map GEN_ALL carr' @ rules;;

let MRC_VAL_TAC =
  let num_tac = CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN
                REWRITE_TAC[] THEN NO_TAC in
  let rule_tac th =
    if is_imp(snd(strip_forall(concl th))) then MATCH_MP_TAC th
    else MATCH_ACCEPT_TAC th in
  let rec solve rules d g =
    if d <= 0 then failwith "MRC_VAL_TAC: depth" else
    (FIRST_ASSUM ACCEPT_TAC ORELSE num_tac ORELSE
     FIRST (map (fun th -> rule_tac th THEN REPEAT CONJ_TAC THEN
                           solve rules (d - 1)) rules)) g in
  fun (asl,w as g) ->
    let rules = MRC_VAL_RULES asl in
    (REPEAT CONJ_TAC THEN solve rules 12) g;;

(* ------------------------------------------------------------------------- *)
(* Part 2. The setting at a critical centre, and the algebra of chords in    *)
(* coordinates X = x - x0, Y = y - y0 centred there.                         *)
(* ------------------------------------------------------------------------- *)

(* The facts used throughout: the valuation ring, integrality of the model   *)
(* and of the centre, F0 in m and nonzero, beta = a1^2 + 4 (a2 + 3 x0) a     *)
(* unit, and all points of the curve nonsingular.                            *)

let MRC_SETUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0)
        ==> field k /\
            valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
            ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
            ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
            ring_of_int k A6 IN v /\ x0 IN v /\ y0 IN v /\
            x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
            ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                                   (ring_mul k (ring_of_int k A1) x0))
                       (ring_of_int k A3) = ring_0 k /\
            ring_mul k (ring_of_int k A1) y0 =
            ring_add k
             (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                         (ring_mul k (ring_of_num k 2)
                            (ring_mul k (ring_of_int k A2) x0)))
             (ring_of_int k A4) /\
            ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN m /\
            ~(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) = ring_0 k) /\
            ~(ring_add k (ring_pow k (ring_of_int k A1) 2)
                         (ring_mul k (ring_of_num k 4)
                           (ring_add k (ring_of_int k A2)
                                       (ring_mul k (ring_of_num k 3) x0)))
              IN m) /\
            (!P. ec_points (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) P <=>
                 ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ec_critical_centre]) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT] THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `~(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                   (ring_mul k (ring_of_num k 12) x0) IN (m:A->bool))` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL ZCC_INT_INVARIANTS)); ec_b2] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `A2:int`] RING_OF_INT) THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier k` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    GEN_TAC THEN MATCH_MP_TAC EC_POINTS_NONSINGULAR THEN
    REWRITE_TAC[RING_OF_INT; ec_nonsingular; GXA_EC_DISC_INT_EQ;
                RING_OF_INT_EQ_0] THEN
    ASM_REWRITE_TAC[INT_DIVIDES_ZERO]]);;

(* E_0 at a critical centre: a point is outside it iff X is in m.            *)

let MRC_NODE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y))
        ==> (ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) <=>
             ~(ring_sub k x x0 IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ec_critical_centre]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_centre_value]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_ADD THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT; IN_SUBRING_MUL; IN_SUBRING_NUM]);;

(* Negation in centred coordinates: Y(-P) = -Y - a1 X.                       *)

let MRC_NEG_Y = prove
 (`!(k:A ring) A1 A3 x0 y0 x y.
        x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k
        ==> ring_sub k
             (ring_neg k (ring_add k y (ring_add k (ring_mul k
                (ring_of_int k A1) x) (ring_of_int k A3)))) y0 =
            ring_sub k (ring_neg k (ring_sub k y y0))
             (ring_mul k (ring_of_int k A1) (ring_sub k x x0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
  UNDISCH_TAC
   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                           (ring_mul k (ring_of_int k A1) x0))
               (ring_of_int k A3) = ring_0 (k:A ring)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT DISCH_TAC THEN RING_TAC);;

(* The centred equation of the curve: Y^2 + a1 X Y = e X^2 + X^3 - F0,       *)
(* with e = a2 + 3 x0.                                                       *)

let MRC_CENTRED = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 x0 y0 x y.
        x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y))
        ==> ring_add k (ring_pow k (ring_sub k y y0) 2)
             (ring_mul k (ring_of_int k A1)
               (ring_mul k (ring_sub k x x0) (ring_sub k y y0))) =
            ring_add k
             (ring_mul k (ring_add k (ring_of_int k A2)
                                     (ring_mul k (ring_of_num k 3) x0))
                         (ring_pow k (ring_sub k x x0) 2))
             (ring_sub k (ring_pow k (ring_sub k x x0) 3)
                         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve; ec_centre_value] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A2:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A4:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A6:int`] RING_OF_INT) THEN
  REPEAT DISCH_TAC THEN RING_TAC);;

(* The chord identity in centred coordinates, as pure algebra.               *)

let MRC_CHORD_ALG = prove
 (`!(k:A ring) a1 e f X1 Y1 X2 Y2 l.
        a1 IN ring_carrier k /\ e IN ring_carrier k /\ f IN ring_carrier k /\
        X1 IN ring_carrier k /\ Y1 IN ring_carrier k /\
        X2 IN ring_carrier k /\ Y2 IN ring_carrier k /\
        l IN ring_carrier k /\
        ring_add k (ring_pow k Y1 2) (ring_mul k a1 (ring_mul k X1 Y1)) =
        ring_add k (ring_mul k e (ring_pow k X1 2))
                   (ring_sub k (ring_pow k X1 3) f) /\
        ring_add k (ring_pow k Y2 2) (ring_mul k a1 (ring_mul k X2 Y2)) =
        ring_add k (ring_mul k e (ring_pow k X2 2))
                   (ring_sub k (ring_pow k X2 3) f) /\
        ring_mul k l (ring_sub k X1 X2) = ring_sub k Y1 Y2
        ==> ring_mul k (ring_mul k (ring_mul k X1 X2)
              (ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k a1 l))
                          (ring_add k e (ring_add k X1 X2))))
             (ring_pow k (ring_sub k X1 X2) 2) =
            ring_add k (ring_pow k (ring_sub k (ring_mul k Y1 X2)
                                               (ring_mul k Y2 X1)) 2)
                       (ring_mul k f (ring_pow k (ring_sub k X1 X2) 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The chord through P1 and P2 (x1 <> x2): with D = x1 - x2,                 *)
(* X1 X2 X3 D^2 = (Y1 X2 - Y2 X1)^2 + F0 D^2 and                             *)
(* Y3 D = -((Y1 - Y2) + a1 D) X3 - (Y2 X1 - Y1 X2) for P3 = P1 + P2.         *)

let MRC_CHORD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 x0 y0 x1 y1 x2 y2.
        field k /\ x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ~(x1 = x2)
        ==> ?x3 y3.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2)) = SOME(x3,y3) /\
              x3 IN ring_carrier k /\ y3 IN ring_carrier k /\
              ring_mul k (ring_mul k (ring_mul k (ring_sub k x1 x0)
                                                 (ring_sub k x2 x0))
                                     (ring_sub k x3 x0))
               (ring_pow k (ring_sub k x1 x2) 2) =
              ring_add k
               (ring_pow k (ring_sub k (ring_mul k (ring_sub k y1 y0)
                                                   (ring_sub k x2 x0))
                                       (ring_mul k (ring_sub k y2 y0)
                                                   (ring_sub k x1 x0)))
                 2)
               (ring_mul k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                 (ring_pow k (ring_sub k x1 x2) 2)) /\
              ring_mul k (ring_sub k y3 y0) (ring_sub k x1 x2) =
              ring_sub k
               (ring_neg k
                 (ring_mul k
                   (ring_add k (ring_sub k (ring_sub k y1 y0)
                                           (ring_sub k y2 y0))
                     (ring_mul k (ring_of_int k A1) (ring_sub k x1 x2)))
                   (ring_sub k x3 x0)))
               (ring_sub k (ring_mul k (ring_sub k y2 y0) (ring_sub k x1 x0))
                           (ring_mul k (ring_sub k y1 y0)
                                       (ring_sub k x2 x0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x0:A`; `y0:A`; `x1:A`; `y1:A`] MRC_CENTRED) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x0:A`; `y0:A`; `x2:A`; `y2:A`] MRC_CENTRED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve])) THEN
  SUBGOAL_THEN `~(x2:A = x1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ec_add; ASSUME `~(x1:A = x2)`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k y2 y1) (ring_sub k x2 x1) IN ring_carrier k /\
    ring_mul k (ring_div k (ring_sub k y2 y1) (ring_sub k x2 x1))
               (ring_sub k x2 x1) = ring_sub k y2 (y1:A)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_SUB] THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SPEC_TAC(`ring_div k (ring_sub k y2 y1) (ring_sub k x2 x1):A`,`l:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A2:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A4:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `A6:int`] RING_OF_INT) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k l (ring_sub k (ring_sub k x1 x0) (ring_sub k x2 x0)) =
    ring_sub k (ring_sub k y1 y0) (ring_sub k y2 (y0:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 (y1:A)` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`;
                   `ring_add k (ring_of_int k A2)
                               (ring_mul k (ring_of_num k 3) x0):A`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`;
                   `ring_sub k x1 x0:A`; `ring_sub k y1 y0:A`;
                   `ring_sub k x2 x0:A`; `ring_sub k y2 y0:A`; `l:A`]
      MRC_CHORD_ALG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_centre_value] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [ALL_TAC; REWRITE_TAC[ec_centre_value]] THEN
    ZCC_PURE_RING_TAC;
    UNDISCH_TAC `ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 (y1:A)` THEN
    UNDISCH_TAC
     `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                             (ring_mul k (ring_of_int k A1) x0))
                 (ring_of_int k A3) = ring_0 (k:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 3. Tools: cancelling units and nonzero factors, slopes of shallow    *)
(* points (s integral, Q(s) = s^2 + a1 s - e in m, 2 s + a1 a unit), the     *)
(* branch dichotomy, the slope of -P, and P1 + P2 - P2 = P1.                 *)
(* ------------------------------------------------------------------------- *)

(* Multiplying by a unit changes neither membership in v nor in m.           *)

let MRC_VAL_CANCEL = prove
 (`!(k:A ring) v m u z.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        u IN v /\ ~(u IN m) /\ z IN ring_carrier k
        ==> (ring_mul k z u IN v <=> z IN v) /\
            (ring_mul k z u IN m <=> z IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `z = ring_mul k (ring_mul k z u) (ring_inv k u):A`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_RID; RING_INV];
    ALL_TAC] THEN
  CONJ_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN MRC_VAL_TAC;
    MRC_VAL_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN MRC_VAL_TAC;
    MRC_VAL_TAC]);;

(* a / b = e from a = e b, and nonzero numerator and denominator from a      *)
(* quotient outside m.                                                       *)

let MRC_DIV_EQ = prove
 (`!(k:A ring) a b e.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        e IN ring_carrier k /\ ~(b = ring_0 k) /\ a = ring_mul k e b
        ==> ring_div k a b = e`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_RID; RING_INV]);;

let MRC_DIV_NZ = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(ring_div k a b IN m)
        ==> ~(a = ring_0 k) /\ ~(b = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_div k a b IN (m:A->bool))` THEN
  ASM_SIMP_TAC[ring_div; RING_INV_0; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_INV]);;

(* FIELD_TAC after clearing all assumptions other than field, carrier and    *)
(* x <> ring_0 k facts (others can stop it deducing the ring).               *)

let MRC_FIELD_TAC (asl,w) =
  let is_field t = try fst(dest_const(rator t)) = "field"
                   with Failure _ -> false in
  let occ t = can (find_term ((=) t)) w in
  let is_carr t = try let x,r = dest_binary "IN" t in
                      fst(dest_const(rator r)) = "ring_carrier" && occ x
                  with Failure _ -> false in
  let is_neq t = is_neg t && is_eq(dest_neg t) &&
                 (try fst(dest_const(rator(rhs(dest_neg t)))) = "ring_0"
                  with Failure _ -> false) && occ(lhs(dest_neg t)) in
  let ok t = is_field t || is_carr t || is_neq t in
  (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (not o ok o concl))) THEN
   FIELD_TAC) (asl,w);;

(* Field identities over plain variables, used through MATCH_MP_TAC: on      *)
(* compound atoms FIELD_TAC is much slower.                                  *)

let MRC_FID_INV = prove
 (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_div k a b = ring_inv k (ring_div k b a)`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_SQ1 = prove
 (`!(k:A ring) f x l.
        field k /\ f IN ring_carrier k /\ x IN ring_carrier k /\
        l IN ring_carrier k /\ ~(x = ring_0 k) /\ ~(l = ring_0 k)
        ==> ring_div k f (ring_pow k x 2) =
            ring_div k (ring_div k f (ring_pow k l 2))
                       (ring_pow k (ring_div k x l) 2)`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_SQ2 = prove
 (`!(k:A ring) f x l.
        field k /\ f IN ring_carrier k /\ x IN ring_carrier k /\
        l IN ring_carrier k /\ ~(f = ring_0 k) /\ ~(x = ring_0 k) /\
        ~(l = ring_0 k)
        ==> ring_div k f (ring_pow k x 2) =
            ring_div k (ring_div k (ring_pow k l 2) f)
                       (ring_pow k (ring_div k (ring_mul k x l) f) 2)`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_A1 = prove
 (`!(k:A ring) x1 x2 x3.
        field k /\ x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
        x3 IN ring_carrier k /\ ~(x1 = ring_0 k) /\ ~(x2 = ring_0 k) /\
        ~(x3 = ring_0 k)
        ==> ring_div k x1 (ring_mul k x3 x2) =
            ring_inv k (ring_mul k (ring_div k x3 (ring_mul k x1 x2))
                                   (ring_pow k x2 2))`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_A2 = prove
 (`!(k:A ring) f x1 x2 x3.
        field k /\ f IN ring_carrier k /\ x1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ x3 IN ring_carrier k /\
        ~(f = ring_0 k) /\ ~(x1 = ring_0 k) /\ ~(x2 = ring_0 k)
        ==> ring_div k (ring_mul k x1 (ring_mul k x3 x2)) f =
            ring_mul k (ring_div k x3 (ring_mul k x1 x2))
             (ring_inv k (ring_div k f (ring_pow k (ring_mul k x1 x2) 2)))`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_C = prove
 (`!(k:A ring) f l x.
        field k /\ f IN ring_carrier k /\ l IN ring_carrier k /\
        x IN ring_carrier k /\ ~(f = ring_0 k) /\ ~(l = ring_0 k) /\
        ~(x = ring_0 k)
        ==> ring_div k l x =
            ring_div k (ring_div k (ring_pow k l 2) f)
                       (ring_div k (ring_mul k x l) f)`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_D = prove
 (`!(k:A ring) f x1 x2 x3.
        field k /\ f IN ring_carrier k /\ x1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ x3 IN ring_carrier k /\
        ~(f = ring_0 k) /\ ~(x2 = ring_0 k)
        ==> ring_div k (ring_mul k x1 x3) x2 =
            ring_mul k (ring_div k (ring_mul k x3 (ring_mul k x1 x2)) f)
                       (ring_div k f (ring_pow k x2 2))`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_E = prove
 (`!(k:A ring) f x1 x2.
        field k /\ f IN ring_carrier k /\ x1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ ~(x1 = ring_0 k) /\ ~(x2 = ring_0 k)
        ==> ring_pow k (ring_div k f (ring_mul k x1 x2)) 2 =
            ring_mul k (ring_div k f (ring_pow k x1 2))
                       (ring_div k f (ring_pow k x2 2))`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;
let MRC_FID_F = prove
 (`!(k:A ring) x u.
        field k /\ x IN ring_carrier k /\ u IN ring_carrier k /\
        ~(x = ring_0 k)
        ==> ring_div k (ring_pow k (ring_mul k x u) 2) (ring_mul k x x) =
            ring_pow k u 2`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;

let MRC_FID_ML = prove
 (`!(k:A ring) a1 x1 x2 y1 y2.
        field k /\ a1 IN ring_carrier k /\ x1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ y1 IN ring_carrier k /\
        y2 IN ring_carrier k /\ ~(x1 = ring_0 k) /\ ~(x2 = ring_0 k)
        ==> ring_sub k (ring_mul k y1 x2)
             (ring_mul k (ring_sub k (ring_neg k y2) (ring_mul k a1 x2)) x1) =
            ring_mul k (ring_mul k x1 x2)
             (ring_add k (ring_add k (ring_div k y1 x1) (ring_div k y2 x2))
                         a1)`,
  REPEAT STRIP_TAC THEN MRC_FIELD_TAC);;

(* Slopes of shallow points.                                                 *)

let MRC_SLOPE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x x0) 2) IN m
        ==> ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
            ring_sub k
             (ring_add k
               (ring_pow k (ring_div k (ring_sub k y y0) (ring_sub k x x0)) 2)
               (ring_mul k (ring_of_int k A1)
                  (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
             (ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0))
            IN m /\
            ring_add k
             (ring_mul k (ring_of_num k 2)
               (ring_div k (ring_sub k y y0) (ring_sub k x x0)))
             (ring_of_int k A1) IN v /\
            ~(ring_add k
               (ring_mul k (ring_of_num k 2)
                 (ring_div k (ring_sub k y y0) (ring_sub k x x0)))
               (ring_of_int k A1) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_div k (ring_sub k y y0) (ring_sub k x x0):A`,`s:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MRC_VAL_TAC; DISCH_TAC] THEN
  UNDISCH_TAC
   `~(ring_add k (ring_pow k (ring_of_int k A1) 2)
                 (ring_mul k (ring_of_num k 4)
                   (ring_add k (ring_of_int k A2)
                               (ring_mul k (ring_of_num k 3) x0))) IN
      (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add k (ring_pow k (ring_of_int k A1) 2)
     (ring_mul k (ring_of_num k 4)
       (ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0))) =
    ring_sub k
     (ring_mul k
       (ring_add k (ring_mul k (ring_of_num k 2) s) (ring_of_int k A1))
       (ring_add k (ring_mul k (ring_of_num k 2) s) (ring_of_int k A1)))
     (ring_mul k (ring_of_num k 4)
       (ring_sub k (ring_add k (ring_pow k s 2)
                               (ring_mul k (ring_of_int k A1) s))
          (ring_add k (ring_of_int k A2)
                      (ring_mul k (ring_of_num k 3) x0)))):A`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(s:A) IN ring_carrier k` MP_TAC THENL
     [MRC_VAL_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `A2:int`] RING_OF_INT) THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier k` THEN
    ZCC_PURE_RING_TAC;
    MRC_VAL_TAC]);;

(* The branch dichotomy for two slopes with Q(s1), Q(s2) in m:               *)
(* Q(s1) - Q(s2) = (s1 - s2)(s1 + s2 + a1).                                  *)

let MRC_BRANCH = prove
 (`!(k:A ring) v m a1 e s1 s2.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ e IN v /\ s1 IN v /\ s2 IN v /\
        ring_sub k (ring_add k (ring_pow k s1 2) (ring_mul k a1 s1)) e IN m /\
        ring_sub k (ring_add k (ring_pow k s2 2) (ring_mul k a1 s2)) e IN m
        ==> (~(ring_sub k s1 s2 IN m)
             ==> ring_add k (ring_add k s1 s2) a1 IN m) /\
            (ring_sub k s1 s2 IN m /\
             ~(ring_add k (ring_mul k (ring_of_num k 2) s1) a1 IN m)
             ==> ~(ring_add k (ring_add k s1 s2) a1 IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ e IN ring_carrier k /\
    s1 IN ring_carrier k /\ s2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_sub k s1 s2:A`; `ring_add k (ring_add k s1 s2) a1:A`]
      ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k s1 s2) (ring_add k (ring_add k s1 s2) a1) =
      ring_sub k
       (ring_sub k (ring_add k (ring_pow k s1 2) (ring_mul k a1 s1)) e)
       (ring_sub k (ring_add k (ring_pow k s2 2) (ring_mul k a1 s2)) e):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRC_VAL_TAC];
    SUBGOAL_THEN
     `ring_add k (ring_add k s1 s2) a1 =
      ring_sub k (ring_add k (ring_mul k (ring_of_num k 2) s1) a1)
                 (ring_sub k s1 s2):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRC_VAL_TAC]]);;

(* The slope of -P is -s - a1.                                               *)

let MRC_NEG_SLOPE = prove
 (`!(k:A ring) A1 A3 x0 y0 x y.
        field k /\
        x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ~(x = x0)
        ==> ring_div k
             (ring_sub k
               (ring_neg k (ring_add k y (ring_add k (ring_mul k
                  (ring_of_int k A1) x) (ring_of_int k A3)))) y0)
             (ring_sub k x x0) =
            ring_sub k
             (ring_neg k (ring_div k (ring_sub k y y0) (ring_sub k x x0)))
             (ring_of_int k A1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x:A`;
                 `y:A`] MRC_NEG_Y) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
  SUBGOAL_THEN `~(ring_sub k x x0 = ring_0 k:A)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN MRC_FIELD_TAC);;

(* P2 is shallow if P1 is and X1 / X2 is in v.                               *)

let MRC_SHALLOW2 = prove
 (`!(k:A ring) v m f X1 X2.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN ring_carrier k /\ X1 IN ring_carrier k /\ X2 IN ring_carrier k /\
        ~(X1 = ring_0 k) /\ ~(X2 = ring_0 k) /\
        ring_div k f (ring_pow k X1 2) IN m /\ ring_div k X1 X2 IN v
        ==> ring_div k f (ring_pow k X2 2) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div k f (ring_pow k X2 2) =
    ring_mul k (ring_div k f (ring_pow k X1 2))
               (ring_pow k (ring_div k X1 X2) 2):A`
  SUBST1_TAC THENL [MRC_FIELD_TAC; MRC_VAL_TAC]);;

(* P1 + P2 - P2 = P1 on a nonsingular curve.                                 *)

let MRC_ADD_SUB = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) p /\ ec_points(f,a1,a2,a3,a4,a6) q
        ==> ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)
             (ec_neg(f,a1,a2,a3,a4,a6) q) = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `q:(A#A)option`;
                 `ec_neg(f,a1,a2,a3,a4,a6) (q:(A#A)option)`] EC_ADD_ASSOC) THEN
  ASM_SIMP_TAC[EC_POINTS_NEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[EC_ADD_NEG; EC_POINTS_IMP_CURVE; ec_add]);;

(* ------------------------------------------------------------------------- *)
(* Part 4. Same level, same branch: P1 - P2 is in E_0, and the same          *)
(* with different branches for P1 + P2.                                      *)
(* ------------------------------------------------------------------------- *)

(* Cancelling a nonzero factor c from a goal x = y: the remaining c x = c y  *)
(* by RING_TAC from the equational assumptions.                              *)

let MRC_CANCEL_TAC k c =
  MATCH_MP_TAC(ISPEC k INTEGRAL_DOMAIN_MUL_LCANCEL) THEN EXISTS_TAC c THEN
  REPEAT CONJ_TAC THEN
  FIRST [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN NO_TAC;
         RING_CARRIER_TAC THEN NO_TAC;
         ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL; RING_POW; RING_0;
                      FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0] THEN
         NO_TAC;
         RING_TAC];;

(* The chord for P1 and -P2 in the ratios r = X1 / X2, s_i = Y_i / X_i,      *)
(* f1 = F0 / X1^2, t = D / X1: r X3 t^2 = (s1 + s2 + a1)^2 + f1 r^2 t^2.     *)

let MRC_T1_ALG = prove
 (`!(k:A ring) a1 X1 X2 X3 Y1 Y2 F0 D r s1 s2 f1 t.
        field k /\
        a1 IN ring_carrier k /\ X2 IN ring_carrier k /\
        X3 IN ring_carrier k /\ r IN ring_carrier k /\
        s1 IN ring_carrier k /\ s2 IN ring_carrier k /\
        f1 IN ring_carrier k /\ t IN ring_carrier k /\
        ~(r = ring_0 k) /\ ~(X2 = ring_0 k) /\
        X1 = ring_mul k r X2 /\ Y1 = ring_mul k s1 X1 /\
        Y2 = ring_mul k s2 X2 /\ F0 = ring_mul k f1 (ring_pow k X1 2) /\
        D = ring_mul k t X1 /\
        ring_mul k (ring_mul k (ring_mul k X1 X2) X3) (ring_pow k D 2) =
        ring_add k
         (ring_pow k
           (ring_sub k (ring_mul k Y1 X2)
              (ring_mul k (ring_sub k (ring_neg k Y2) (ring_mul k a1 X2)) X1))
           2)
         (ring_mul k F0 (ring_pow k D 2))
        ==> ring_mul k (ring_mul k r X3) (ring_pow k t 2) =
            ring_add k (ring_pow k (ring_add k (ring_add k s1 s2) a1) 2)
             (ring_mul k f1 (ring_mul k (ring_pow k r 2) (ring_pow k t 2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    not(lhs(concl th) = `X1:A`)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `X1:A`)) THEN
  MRC_CANCEL_TAC `k:A ring`
   `ring_mul k (ring_pow k r 2) (ring_pow k X2 4):A`);;

(* The valuation part: r a unit, f1 in m, w = s1 + s2 + a1 a unit, t in v.   *)
(* Then X3 is not in m, and if it is in v then t is a unit.                  *)

let MRC_T1_CORE = prove
 (`!(k:A ring) v m r t f1 w X3.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        X3 IN ring_carrier k /\ r IN v /\ ~(r IN m) /\ t IN v /\
        f1 IN m /\ w IN v /\ ~(w IN m) /\
        ring_mul k (ring_mul k r X3) (ring_pow k t 2) =
        ring_add k (ring_pow k w 2)
         (ring_mul k f1 (ring_mul k (ring_pow k r 2) (ring_pow k t 2)))
        ==> ~(X3 IN m) /\ (X3 IN v ==> ~(t IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(t:A) IN m` THENL
   [SUBGOAL_THEN `~((X3:A) IN v)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul k (ring_mul k r X3) (ring_pow k t 2) IN (m:A->bool)`
      MP_TAC THENL [MRC_VAL_TAC; ASM_REWRITE_TAC[]] THEN
      MRC_VAL_TAC;
      ASM_REWRITE_TAC[] THEN MRC_VAL_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_mul k r (ring_pow k t 2):A`; `X3:A`]
    MRC_VAL_CANCEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k X3 (ring_mul k r (ring_pow k t 2)) =
    ring_mul k (ring_mul k r X3) (ring_pow k t 2):A`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(r:A) IN ring_carrier k /\ t IN ring_carrier k`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(X3:A) IN ring_carrier k` THEN ZCC_PURE_RING_TAC;
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MRC_VAL_TAC);;

(* Carrier membership of the coordinates of the curve points in the          *)
(* assumptions.                                                              *)

let MRC_CURVE_CARRIER_TAC (asl,w) =
  let ths = mapfilter (fun (_,th) ->
    let th' = GEN_REWRITE_RULE I [CONJUNCT2 ec_curve] th in
    CONJ (CONJUNCT1 th') (CONJUNCT1(CONJUNCT2 th'))) asl in
  MAP_EVERY STRIP_ASSUME_TAC ths (asl,w);;

(* P and -P (slopes s and -s - a1) are on different branches.                *)

let MRC_NEG_BRANCH = prove
 (`!(k:A ring) v m a1 s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        s IN ring_carrier k /\ a1 IN ring_carrier k /\
        ~(ring_add k (ring_mul k (ring_of_num k 2) s) a1 IN m)
        ==> ~(ring_sub k s (ring_sub k (ring_neg k s) a1) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k s (ring_sub k (ring_neg k s) a1) =
    ring_add k (ring_mul k (ring_of_num k 2) s) a1:A`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(s:A) IN ring_carrier k` THEN
  UNDISCH_TAC `(a1:A) IN ring_carrier k` THEN ZCC_PURE_RING_TAC);;

(* The first target. If x1 = x2 then P2 = P1; otherwise the chord through    *)
(* P1 and -P2 gives X3 t^2 r = w^2 + f1 r^2 t^2 with t = (x1 - x2) / X1 in   *)
(* v: X3 is a unit if t is, and not in v if t is in m.                       *)

let EC_ZERO_COMPONENT_SUB_BRANCH_EQ = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ring_sub k x2 x0 IN m /\
        ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN v /\
        ~(ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN m) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                 (SOME(x2,y2)))) /\
            !x3 y3. ec_add (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             (SOME(x1,y1))
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x2,y2))) = SOME(x3,y3) /\
                    x3 IN v
                    ==> ring_div k (ring_sub k x1 x2)
                     (ring_sub k x1 x0) IN v /\
                        ~(ring_div k (ring_sub k x1 x2)
                           (ring_sub k x1 x0) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MRC_CURVE_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`] MRC_DIV_NZ) THEN
  ASM_SIMP_TAC[RING_SUB] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x1:A = x0) /\ ~(x2:A = x0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      can (term_match [] `ring_sub k x0 x0 = ring_0 (k:A ring)`)
          (dest_neg(concl th)))) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`;
                 `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`] MRC_SHALLOW2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`; `y2:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`;
                 `ring_add k (ring_of_int k A2)
                             (ring_mul k (ring_of_num k 3) x0):A`;
                 `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
                 `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`]
    MRC_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `x1:A = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `x2:A`; `y1:A`; `y2:A`]
      EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
     [ASM_SIMP_TAC[EC_ADD_NEG; RING_OF_INT; ec_zero_component;
                   option_DISTINCT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y2 = ring_neg k (ring_add k y1 (ring_add k (ring_mul k
             (ring_of_int k A1) x2) (ring_of_int k A3))):A`
    SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
      MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
      UNDISCH_TAC
       `ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k
          (ring_of_int k A1) x2) (ring_of_int k A3))) = ring_0 (k:A ring)` THEN
      MAP_EVERY UNDISCH_TAC
       [`(x2:A) IN ring_carrier k`; `(y1:A) IN ring_carrier k`;
        `(y2:A) IN ring_carrier k`] THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x2:A`;
                   `y1:A`] MRC_NEG_SLOPE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_int k A1:A`;
                   `ring_div k (ring_sub k y1 y0) (ring_sub k x2 x0):A`]
      MRC_NEG_BRANCH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 ec_neg] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x2:A`;
                 `ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                   (ring_of_int k A1) x2) (ring_of_int k A3))):A`]
    MRC_CHORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`] EC_CURVE_NEG) THEN
    ASM_SIMP_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x4:A` (X_CHOOSE_THEN `y4:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `SOME(x1:A,y1:A)`;
                 `SOME(x2:A,ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                   (ring_of_int k A1) x2) (ring_of_int k A3))))`]
    EC_CURVE_ADD) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`] EC_CURVE_NEG) THEN
  ASM_SIMP_TAC[RING_OF_INT; ec_neg] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x4:A`; `y4:A`] MRC_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x2:A`;
                 `y2:A`] MRC_NEG_Y) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_sub k x1 x0:A`;
    `ring_sub k x2 x0:A`; `ring_sub k x4 x0:A`; `ring_sub k y1 y0:A`;
    `ring_sub k y2 y0:A`; `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`;
    `ring_sub k x1 x2:A`;
    `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0):A`;
    `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
    `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`;
    `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k x1 x0) 2):A`;
    `ring_div k (ring_sub k x1 x2) (ring_sub k x1 x0):A`] MRC_T1_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k:A->bool`
    ASSUME_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_SUB; RING_POW] THEN
        NO_TAC) THEN
    TRY(ASM_SIMP_TAC[RING_SUB; RING_OF_INT] THEN NO_TAC) THEN
    TRY(CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
        ASM_SIMP_TAC[RING_SUB; RING_POW; FIELD_IMP_INTEGRAL_DOMAIN;
                     INTEGRAL_DOMAIN_POW_EQ_0] THEN NO_TAC) THEN
    MRC_VAL_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0):A`;
    `ring_div k (ring_sub k x1 x2) (ring_sub k x1 x0):A`;
    `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k x1 x0) 2):A`;
    `ring_add k (ring_add k (ring_div k (ring_sub k y1 y0)
                                        (ring_sub k x1 x0))
                            (ring_div k (ring_sub k y2 y0)
                                        (ring_sub k x2 x0)))
                (ring_of_int k A1):A`;
    `ring_sub k x4 x0:A`] MRC_T1_CORE) THEN
  SUBGOAL_THEN `ring_div k (ring_sub k x1 x2) (ring_sub k x1 x0) IN
                (v:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ring_sub k x1 x2) (ring_sub k x1 x0) =
      ring_sub k (ring_1 k)
       (ring_inv k (ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0))):A`
    SUBST1_TAC THENL [MRC_FIELD_TAC; MRC_VAL_TAC];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `x4:A = x3`)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MRC_VAL_TAC);;

(* -(-P) = P, with -P written out.                                           *)

let MRC_NEG_NEG_SOME = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x y.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_neg(f,a1,a2,a3,a4,a6)
             (SOME(x,ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x)
                                                         a3)))) =
            SOME(x,y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  RING_TAC);;

(* The second target: the first for P1 and -P2, which is on the branch of    *)
(* P1.                                                                       *)

let EC_ZERO_COMPONENT_ADD_BRANCH_NE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ring_sub k x2 x0 IN m /\
        ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN v /\
        ~(ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN m) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN v /\
        ~(ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
           (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m)
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2))) /\
            !x3 y3. ec_add (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             (SOME(x1,y1))
             (SOME(x2,y2)) = SOME(x3,y3) /\ x3 IN v
                    ==> ring_div k (ring_sub k x1 x2)
                     (ring_sub k x1 x0) IN v /\
                        ~(ring_div k (ring_sub k x1 x2)
                           (ring_sub k x1 x0) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MRC_CURVE_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`] MRC_DIV_NZ) THEN
  ASM_SIMP_TAC[RING_SUB] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x1:A = x0) /\ ~(x2:A = x0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      can (term_match [] `ring_sub k x0 x0 = ring_0 (k:A ring)`)
          (dest_neg(concl th)))) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`;
                 `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`] MRC_SHALLOW2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`; `y2:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`;
                 `ring_add k (ring_of_int k A2)
                             (ring_mul k (ring_of_num k 3) x0):A`;
                 `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
                 `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`]
    MRC_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`; `x2:A`;
                 `ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                   (ring_of_int k A1) x2) (ring_of_int k A3))):A`]
    EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x2:A`; `y2:A`] MRC_NEG_NEG_SOME) THEN
  ASM_SIMP_TAC[RING_OF_INT] THEN DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`] EC_CURVE_NEG) THEN
    ASM_SIMP_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x2:A`;
                 `y2:A`] MRC_NEG_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
     (ring_sub k (ring_neg k (ring_div k (ring_sub k y2 y0)
                                         (ring_sub k x2 x0)))
                 (ring_of_int k A1)) =
    ring_add k (ring_add k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
                           (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)))
               (ring_of_int k A1):A`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0) IN ring_carrier k /\
    ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0) IN ring_carrier k /\
    ring_of_int k A1 IN ring_carrier (k:A ring)`
  MP_TAC THENL [MRC_VAL_TAC; ZCC_PURE_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 5. Different branches, P1 deeper than P2:                            *)
(* with r = X1 / X2 in m and                                                 *)
(* G = X3 X2 / X1, the chord gives G (r - 1)^2 = (s1 - s2)^2 + f1 (r - 1)^2, *)
(* so G is a unit, and (s3 - s1) G (r - 1) is a sum of elements of m.        *)
(* ------------------------------------------------------------------------- *)

let MRC_T3_ALGX = prove
 (`!(k:A ring) X1 X2 X3 Y1 Y2 F0 D r s1 s2 f1 G.
        field k /\
        X2 IN ring_carrier k /\ X3 IN ring_carrier k /\
        r IN ring_carrier k /\ s1 IN ring_carrier k /\
        s2 IN ring_carrier k /\ f1 IN ring_carrier k /\
        G IN ring_carrier k /\
        ~(r = ring_0 k) /\ ~(X2 = ring_0 k) /\
        X1 = ring_mul k r X2 /\ Y1 = ring_mul k s1 X1 /\
        Y2 = ring_mul k s2 X2 /\ F0 = ring_mul k f1 (ring_pow k X1 2) /\
        D = ring_sub k X1 X2 /\
        ring_mul k X3 X2 = ring_mul k G X1 /\
        ring_mul k (ring_mul k (ring_mul k X1 X2) X3) (ring_pow k D 2) =
        ring_add k
         (ring_pow k (ring_sub k (ring_mul k Y1 X2) (ring_mul k Y2 X1)) 2)
         (ring_mul k F0 (ring_pow k D 2))
        ==> X3 = ring_mul k G r /\
            ring_mul k G (ring_pow k (ring_sub k r (ring_1 k)) 2) =
            ring_add k (ring_pow k (ring_sub k s1 s2) 2)
             (ring_mul k f1 (ring_pow k (ring_sub k r (ring_1 k)) 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    not(lhs(concl th) = `X1:A`)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `X1:A`)) THEN
  SUBGOAL_THEN `X3 = ring_mul k G r:A` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_mul k X3 X2:A`)) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN
    MRC_CANCEL_TAC `k:A ring` `X2:A`;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `X3:A`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rand(lhs(concl th)) = `X2:A` &&
    rand(rator(lhs(concl th))) = `ring_mul k G r:A`)) THEN
  MRC_CANCEL_TAC `k:A ring`
   `ring_mul k (ring_pow k r 2) (ring_pow k X2 4):A`);;

let MRC_T3_ALGY = prove
 (`!(k:A ring) a1 X1 X2 X3 Y1 Y2 Y3 D r s1 s2 G s3.
        field k /\
        a1 IN ring_carrier k /\ X2 IN ring_carrier k /\
        r IN ring_carrier k /\ s1 IN ring_carrier k /\
        s2 IN ring_carrier k /\ G IN ring_carrier k /\
        s3 IN ring_carrier k /\
        ~(r = ring_0 k) /\ ~(X2 = ring_0 k) /\
        X1 = ring_mul k r X2 /\ Y1 = ring_mul k s1 X1 /\
        Y2 = ring_mul k s2 X2 /\ D = ring_sub k X1 X2 /\
        X3 = ring_mul k G r /\ Y3 = ring_mul k s3 X3 /\
        ring_mul k Y3 D =
        ring_sub k
         (ring_neg k (ring_mul k (ring_add k (ring_sub k Y1 Y2)
                                             (ring_mul k a1 D)) X3))
         (ring_sub k (ring_mul k Y2 X1) (ring_mul k Y1 X2))
        ==> ring_mul k (ring_sub k s3 s1)
             (ring_mul k G (ring_sub k r (ring_1 k))) =
            ring_sub k
             (ring_add k
               (ring_neg k (ring_mul k (ring_mul k G r)
                 (ring_add k (ring_mul k (ring_of_num k 2) s1) a1)))
               (ring_mul k G (ring_add k (ring_add k s1 s2) a1)))
             (ring_mul k X2 (ring_sub k s2 s1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Y3:A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `X3:A`)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    not(lhs(concl th) = `X1:A`)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `X1:A`)) THEN
  MRC_CANCEL_TAC `k:A ring` `ring_mul k X2 r:A`);;

(* The third target.                                                         *)

let EC_LEVEL_ADD_BRANCH_NE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x2 x0 IN m /\ ~(x2 = x0) /\
        ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN m /\
        ~(x1 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN v /\
        ~(ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
           (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m)
        ==> ?x3 y3.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2)) = SOME(x3,y3) /\
              ring_div k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0))
               (ring_sub k x1 x0) IN v /\
              ~(ring_div k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0))
                 (ring_sub k x1 x0) IN m) /\
              ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
               (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MRC_CURVE_CARRIER_TAC THEN
  SUBGOAL_THEN
   `~(ring_sub k x1 x0 = ring_0 k) /\ ~(ring_sub k x2 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x1 x0 =
    ring_mul k (ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0))
               (ring_sub k x2 x0):A`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k x1 x0 IN (m:A->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN MRC_VAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x1:A = x2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_div k (ring_sub k x2 x0) (ring_sub k x2 x0) IN (m:A->bool)` THEN
    ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV; RING_SUB] THEN MRC_VAL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`;
                 `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`] MRC_SHALLOW2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`; `y2:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`;
                 `ring_add k (ring_of_int k A2)
                             (ring_mul k (ring_of_num k 3) x0):A`;
                 `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
                 `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`]
    MRC_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    MRC_CHORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x4:A` (X_CHOOSE_THEN `y4:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x4:A`; `y4:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k:A->bool`
  ASSUME_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`;
    `ring_sub k x4 x0:A`; `ring_sub k y1 y0:A`; `ring_sub k y2 y0:A`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`;
    `ring_sub k x1 x2:A`;
    `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0):A`;
    `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
    `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`;
    `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k x1 x0) 2):A`;
    `ring_div k (ring_mul k (ring_sub k x4 x0) (ring_sub k x2 x0))
                (ring_sub k x1 x0):A`] MRC_T3_ALGX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_SUB; RING_POW;
                                                RING_MUL] THEN NO_TAC) THEN
    TRY(ASM_SIMP_TAC[RING_SUB] THEN NO_TAC) THEN
    TRY(CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
        ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL;
                     FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0] THEN
        NO_TAC) THEN
    TRY(UNDISCH_TAC `(x1:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(x2:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(x0:A) IN ring_carrier k` THEN
        ZCC_PURE_RING_TAC THEN NO_TAC) THEN
    MRC_VAL_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k (ring_sub k x4 x0) (ring_sub k x2 x0))
               (ring_sub k x1 x0) IN v /\
    ~(ring_div k (ring_mul k (ring_sub k x4 x0) (ring_sub k x2 x0))
                 (ring_sub k x1 x0) IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_pow k (ring_sub k
                     (ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0))
                     (ring_1 k)) 2:A`;
                   `ring_div k (ring_mul k (ring_sub k x4 x0)
                                           (ring_sub k x2 x0))
                               (ring_sub k x1 x0):A`] MRC_VAL_CANCEL) THEN
    ANTS_TAC THENL [MRC_VAL_TAC; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN MRC_VAL_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(ring_sub k x4 x0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_mul k (ring_sub k x4 x0) (ring_sub k x2 x0):A`;
                   `ring_sub k x1 x0:A`] MRC_DIV_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_sub k x1 x0:A`;
    `ring_sub k x2 x0:A`; `ring_sub k x4 x0:A`; `ring_sub k y1 y0:A`;
    `ring_sub k y2 y0:A`; `ring_sub k y4 y0:A`; `ring_sub k x1 x2:A`;
    `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0):A`;
    `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
    `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`;
    `ring_div k (ring_mul k (ring_sub k x4 x0) (ring_sub k x2 x0))
                (ring_sub k x1 x0):A`;
    `ring_div k (ring_sub k y4 y0) (ring_sub k x4 x0):A`] MRC_T3_ALGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_SUB; RING_POW;
                                                RING_MUL] THEN NO_TAC) THEN
    TRY(ASM_SIMP_TAC[RING_SUB; RING_OF_INT] THEN NO_TAC) THEN
    TRY(CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
        ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL] THEN NO_TAC) THEN
    TRY(UNDISCH_TAC `(x1:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(x2:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(x0:A) IN ring_carrier k` THEN
        ZCC_PURE_RING_TAC THEN NO_TAC) THEN
    MRC_VAL_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_mul k
                   (ring_div k (ring_mul k (ring_sub k x4 x0)
                                           (ring_sub k x2 x0))
                               (ring_sub k x1 x0))
                   (ring_sub k
                     (ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0))
                     (ring_1 k)):A`;
                 `ring_sub k (ring_div k (ring_sub k y4 y0)
                                         (ring_sub k x4 x0))
                   (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)):A`]
    MRC_VAL_CANCEL) THEN
  ANTS_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)]) THEN
  ASM_REWRITE_TAC[] THEN MRC_VAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 6. Same branch. With L = X1 X2, both the doubling formula and the    *)
(* product formula give                                                      *)
(* X3 M = L^2 + F0 W with M / L and W units; the three regimes for F0 / L^2  *)
(* follow (MRC_REGIME). The branches come by contradiction, from the level   *)
(* part for P3 = P1 + P2 and -P2 (same branch) or from the branch-ne         *)
(* targets for them (different branches).                                    *)
(* ------------------------------------------------------------------------- *)

(* The three regimes, as valuation algebra: X3 M = L^2 + F0 W with M / L     *)
(* and W units.                                                              *)

let MRC_REGIME = prove
 (`!(k:A ring) v m L M W F0 X3.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        L IN ring_carrier k /\ M IN ring_carrier k /\ W IN ring_carrier k /\
        F0 IN ring_carrier k /\ X3 IN ring_carrier k /\
        ~(L = ring_0 k) /\ ~(F0 = ring_0 k) /\ L IN m /\
        ring_div k F0 L IN m /\
        ring_div k M L IN v /\ ~(ring_div k M L IN m) /\
        W IN v /\ ~(W IN m) /\
        ring_mul k X3 M = ring_add k (ring_pow k L 2) (ring_mul k F0 W)
        ==> X3 IN m /\
            (ring_div k F0 (ring_pow k L 2) IN m
             ==> ring_div k X3 L IN v /\ ~(ring_div k X3 L IN m)) /\
            (ring_div k F0 (ring_pow k L 2) IN v /\
             ~(ring_div k F0 (ring_pow k L 2) IN m)
             ==> ring_div k (ring_pow k X3 2) F0 IN v) /\
            (ring_div k (ring_pow k L 2) F0 IN m
             ==> ring_div k (ring_mul k X3 L) F0 IN v /\
                 ~(ring_div k (ring_mul k X3 L) F0 IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `M:A`; `L:A`]
    MRC_DIV_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `X3 = ring_div k (ring_add k (ring_pow k L 2) (ring_mul k F0 W)) M:A`
  (LABEL_TAC "x3") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MRC_DIV_EQ THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k X3 L =
    ring_div k (ring_add k (ring_1 k)
                 (ring_mul k (ring_div k F0 (ring_pow k L 2)) W))
               (ring_div k M L):A`
  (LABEL_TAC "g") THENL
   [USE_THEN "x3" (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
    MRC_FIELD_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k X3 L) F0 =
    ring_div k (ring_add k (ring_div k (ring_pow k L 2) F0) W)
               (ring_div k M L):A`
  (LABEL_TAC "h") THENL
   [USE_THEN "x3" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [th]) THEN
    MRC_FIELD_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "x3" (K ALL_TAC) THEN
  SUBGOAL_THEN `X3 = ring_mul k L (ring_div k X3 L):A` (LABEL_TAC "x3g") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X3 = ring_mul k (ring_div k F0 L) (ring_div k (ring_mul k X3 L) F0):A`
  (LABEL_TAC "x3h") THENL [MRC_FIELD_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_pow k X3 2) F0 =
    ring_div k (ring_pow k (ring_div k X3 L) 2)
               (ring_div k F0 (ring_pow k L 2)):A`
  (LABEL_TAC "z") THENL [MRC_FIELD_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_pow k L 2) F0 =
    ring_inv k (ring_div k F0 (ring_pow k L 2)):A`
  (LABEL_TAC "l") THENL
   [MATCH_MP_TAC MRC_FID_INV THEN MRC_VAL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ring_div k F0 (ring_pow k L 2) IN (v:A->bool)` THENL
   [SUBGOAL_THEN `ring_div k X3 L IN (v:A->bool)` ASSUME_TAC THENL
     [USE_THEN "g" SUBST1_TAC THEN MRC_VAL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "x3g" SUBST1_TAC THEN MRC_VAL_TAC;
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "g" SUBST1_TAC THEN MRC_VAL_TAC;
      STRIP_TAC THEN USE_THEN "z" SUBST1_TAC THEN MRC_VAL_TAC;
      USE_THEN "l" SUBST1_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_1 k IN (m:A->bool)` MP_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `ring_1 k =
        ring_mul k (ring_div k F0 (ring_pow k L 2))
                   (ring_inv k (ring_div k F0 (ring_pow k L 2))):A`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
        ASM_SIMP_TAC[RING_DIV; RING_POW; FIELD_DIV_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0];
        MRC_VAL_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k (ring_pow k L 2) F0 IN (m:A->bool)` ASSUME_TAC
  THENL [USE_THEN "l" SUBST1_TAC THEN MRC_VAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k (ring_mul k X3 L) F0 IN (v:A->bool)` ASSUME_TAC
  THENL [USE_THEN "h" SUBST1_TAC THEN MRC_VAL_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "x3h" SUBST1_TAC THEN MRC_VAL_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_div k F0 (ring_pow k L 2) IN (v:A->bool)` MP_TAC
    THENL [MRC_VAL_TAC; ASM_REWRITE_TAC[]];
    STRIP_TAC THEN
    UNDISCH_TAC `~(ring_div k F0 (ring_pow k L 2) IN (v:A->bool))` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "h" SUBST1_TAC THEN MRC_VAL_TAC]);;

(* M / L from the chord for P1 and -P2, without solving for X4.              *)

let MRC_ML_ID = prove
 (`!(k:A ring) l x4 d w f.
        field k /\ l IN ring_carrier k /\ x4 IN ring_carrier k /\
        d IN ring_carrier k /\ w IN ring_carrier k /\ f IN ring_carrier k /\
        ~(l = ring_0 k) /\
        ring_mul k (ring_mul k l x4) (ring_pow k d 2) =
        ring_add k (ring_pow k (ring_mul k l w) 2)
                   (ring_mul k f (ring_pow k d 2))
        ==> ring_div k (ring_mul k x4 (ring_pow k d 2)) l =
            ring_add k (ring_pow k w 2)
             (ring_div k (ring_mul k f (ring_pow k d 2)) (ring_pow k l 2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MRC_DIV_EQ THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k f (ring_pow k d 2)) (ring_pow k l 2) IN
    ring_carrier k /\
    ring_mul k (ring_div k (ring_mul k f (ring_pow k d 2)) (ring_pow k l 2))
               (ring_pow k l 2) = ring_mul k f (ring_pow k d 2):A`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_MUL; RING_POW] THEN
    MATCH_MP_TAC FIELD_DIV_RMUL THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_IMP_INTEGRAL_DOMAIN;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SPEC_TAC(`ring_div k (ring_mul k f (ring_pow k d 2)) (ring_pow k l 2):A`,
           `t:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  MRC_CANCEL_TAC `k:A ring` `l:A`);;

(* For the chord case: M / L is a unit, M = X4 D^2 with X4 the x of P1 - P2, *)
(* from M / L = (s1 + s2 + a1)^2 + F0 D^2 / L^2.                             *)

let MRC_ML_UNIT = prove
 (`!(k:A ring) v m a1 X1 X2 Y1 Y2 F0 D X4.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN ring_carrier k /\ X1 IN ring_carrier k /\ X2 IN ring_carrier k /\
        Y1 IN ring_carrier k /\ Y2 IN ring_carrier k /\ F0 IN ring_carrier k /\
        X4 IN ring_carrier k /\
        ~(X1 = ring_0 k) /\ ~(X2 = ring_0 k) /\ ~(D = ring_0 k) /\
        D = ring_sub k X1 X2 /\
        ring_div k F0 (ring_pow k X1 2) IN m /\
        ring_div k F0 (ring_pow k X2 2) IN m /\
        ring_add k (ring_add k (ring_div k Y1 X1) (ring_div k Y2 X2)) a1
        IN v /\
        ~(ring_add k (ring_add k (ring_div k Y1 X1) (ring_div k Y2 X2)) a1
          IN m) /\
        ring_mul k (ring_mul k (ring_mul k X1 X2) X4) (ring_pow k D 2) =
        ring_add k
         (ring_pow k
           (ring_sub k (ring_mul k Y1 X2)
              (ring_mul k (ring_sub k (ring_neg k Y2) (ring_mul k a1 X2)) X1))
           2)
         (ring_mul k F0 (ring_pow k D 2))
        ==> ring_div k (ring_mul k X4 (ring_pow k D 2)) (ring_mul k X1 X2)
            IN v /\
            ~(ring_div k (ring_mul k X4 (ring_pow k D 2)) (ring_mul k X1 X2)
              IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `D:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `X1:A`; `X2:A`; `Y1:A`; `Y2:A`]
    MRC_FID_ML) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k X1 X2:A`; `X4:A`;
                 `ring_sub k X1 X2:A`;
                 `ring_add k (ring_add k (ring_div k Y1 X1) (ring_div k Y2 X2))
                             a1:A`;
                 `F0:A`] MRC_ML_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k F0 (ring_pow k (ring_sub k X1 X2) 2))
               (ring_pow k (ring_mul k X1 X2) 2) IN (m:A->bool)`
  ASSUME_TAC THENL [ALL_TAC; MRC_VAL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `ring_div k X1 X2:A` o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ring_mul k F0 (ring_pow k (ring_sub k X1 X2) 2))
                 (ring_pow k (ring_mul k X1 X2) 2) =
      ring_mul k (ring_div k F0 (ring_pow k X1 2))
                 (ring_pow k (ring_sub k (ring_div k X1 X2) (ring_1 k)) 2):A`
    SUBST1_TAC THENL [MRC_FIELD_TAC; MRC_VAL_TAC];
    SUBGOAL_THEN
     `ring_div k (ring_mul k F0 (ring_pow k (ring_sub k X1 X2) 2))
                 (ring_pow k (ring_mul k X1 X2) 2) =
      ring_mul k (ring_div k F0 (ring_pow k X2 2))
                 (ring_pow k (ring_sub k (ring_1 k)
                   (ring_inv k (ring_div k X1 X2))) 2):A`
    SUBST1_TAC THENL [MRC_FIELD_TAC; MRC_VAL_TAC]]);;

(* z^2 in m implies z in m.                                                  *)

let MRC_SQ_M = prove
 (`!(k:A ring) v m z.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN ring_carrier k /\ ring_pow k z 2 IN m
        ==> z IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(z:A) IN v` THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `z:A`]
      ZCC_VAL_PRIME) THEN
    ASM_SIMP_TAC[GSYM RING_POW_2];
    SUBGOAL_THEN `~(ring_pow k z 2 IN (v:A->bool))` MP_TAC THENL
     [MRC_VAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ring_pow k z 2 IN (m:A->bool)` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* The level part of the fourth target, for both P1 = P2 (doubling) and      *)
(* x1 <> x2 (product formula, with M = X(P1 - P2) (x1 - x2)^2).              *)

let MRC_T4_LEVEL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ring_sub k x2 x0 IN m /\
        ~(x1 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ~(x2 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x2 x0) 2) IN m /\
        ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m
        ==> ?x3 y3.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2)) = SOME(x3,y3) /\
              ring_sub k x3 x0 IN m /\
              (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0))
                  2) IN m
               ==> ring_div k (ring_sub k x3 x0)
                (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) IN v /\
                   ~(ring_div k (ring_sub k x3 x0)
                      (ring_mul k (ring_sub k x1 x0)
                        (ring_sub k x2 x0)) IN m)) /\
              (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0))
                  2) IN v /\
               ~(ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                  (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                (ring_sub k x2 x0))
                    2) IN m)
               ==> ring_div k (ring_pow k (ring_sub k x3 x0) 2)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v) /\
              (ring_div k (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                        (ring_sub k x2 x0))
                            2)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m
               ==> ring_div k (ring_mul k (ring_sub k x3 x0)
                                (ring_mul k (ring_sub k x1 x0)
                                  (ring_sub k x2 x0)))
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
                   ~(ring_div k (ring_mul k (ring_sub k x3 x0)
                                  (ring_mul k (ring_sub k x1 x0)
                                    (ring_sub k x2 x0)))
                      (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MRC_CURVE_CARRIER_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_critical_centre] o
    check (fun th -> can (term_match []
      `ec_critical_centre (k:A ring) (v,m) (A1,A2,A3,A4,A6) (x0,y0)`)
      (concl th))) THEN
  SUBGOAL_THEN
   `~(ring_sub k x1 x0 = ring_0 k) /\ ~(ring_sub k x2 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k:A->bool`
  ASSUME_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`; `y2:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`;
                 `ring_add k (ring_of_int k A2)
                             (ring_mul k (ring_of_num k 3) x0):A`;
                 `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
                 `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`]
    MRC_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:A ring` MRC_SQ_M) THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow k (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
        (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0))) 2 =
      ring_mul k (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                    (ring_pow k (ring_sub k x1 x0) 2))
                 (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                    (ring_pow k (ring_sub k x2 x0) 2)):A`
    SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_E THEN MRC_VAL_TAC; MRC_VAL_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:A = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `x2:A`; `y1:A`; `y2:A`]
      EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `y2 = ring_neg k (ring_add k y1 (ring_add k (ring_mul k
               (ring_of_int k A1) x2) (ring_of_int k A3))):A`
      SUBST_ALL_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
        MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
        UNDISCH_TAC
         `ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k
            (ring_of_int k A1) x2) (ring_of_int k A3))) =
          ring_0 (k:A ring)` THEN
        MAP_EVERY UNDISCH_TAC
         [`(x2:A) IN ring_carrier k`; `(y1:A) IN ring_carrier k`;
          `(y2:A) IN ring_carrier k`] THEN
        ZCC_PURE_RING_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`;
                     `x2:A`; `y1:A`] MRC_NEG_SLOPE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                     `ring_of_int k A1:A`;
                     `ring_div k (ring_sub k y1 y0) (ring_sub k x2 x0):A`]
        MRC_NEG_BRANCH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ASM_REWRITE_TAC[]]]
    THEN
    SUBGOAL_THEN
     `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y1)
                             (ring_mul k (ring_of_int k A1) x2))
                 (ring_of_int k A3) =
      ring_mul k (ring_sub k x2 x0)
       (ring_add k (ring_mul k (ring_of_num k 2)
                     (ring_div k (ring_sub k y1 y0) (ring_sub k x2 x0)))
                   (ring_of_int k A1)):A`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_div k (ring_sub k y1 y0) (ring_sub k x2 x0) IN
        ring_carrier k:A->bool`
      MP_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_sub k y1 y0:A`; `ring_sub k x2 x0:A`]
        FIELD_DIV_RMUL) THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      SPEC_TAC(`ring_div k (ring_sub k y1 y0) (ring_sub k x2 x0):A`,`s:A`) THEN
      GEN_TAC THEN
      UNDISCH_TAC
       `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 (k:A ring)` THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
      MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
      MAP_EVERY UNDISCH_TAC
       [`(x2:A) IN ring_carrier k`; `(x0:A) IN ring_carrier k`;
        `(y0:A) IN ring_carrier k`; `(y1:A) IN ring_carrier k`] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REPEAT DISCH_TAC THEN RING_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `x0:A`; `y0:A`; `x2:A`; `y1:A`]
      EC_CENTRE_DOUBLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x4:A` (X_CHOOSE_THEN `y4:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x4:A,y4:A))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `SOME(x4:A,y4:A)`)) THEN
      MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[RING_OF_INT];
      MRC_CURVE_CARRIER_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x4:A`; `y4:A`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MRC_REGIME THEN
    EXISTS_TAC
     `ring_pow k (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y1)
                             (ring_mul k (ring_of_int k A1) x2))
                 (ring_of_int k A3)) 2:A` THEN
    EXISTS_TAC
     `ring_add k (ring_mul k (ring_of_num k 8) (ring_sub k x2 x0))
       (ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                   (ring_mul k (ring_of_num k 12) x0)):A` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_div k
      (ring_pow k (ring_mul k (ring_sub k x2 x0)
         (ring_add k (ring_mul k (ring_of_num k 2)
                       (ring_div k (ring_sub k y1 y0) (ring_sub k x2 x0)))
                     (ring_of_int k A1))) 2)
      (ring_mul k (ring_sub k x2 x0) (ring_sub k x2 x0)) =
      ring_pow k (ring_add k (ring_mul k (ring_of_num k 2)
                   (ring_div k (ring_sub k y1 y0) (ring_sub k x2 x0)))
                 (ring_of_int k A1)) 2:A` SUBST1_TAC THENL
     [MATCH_MP_TAC MRC_FID_F THEN MRC_VAL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(MRC_VAL_TAC THEN NO_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `ec_b2(integer_ring,A1,A2,A3,A4,A6)`]
      RING_OF_INT) THEN
    MAP_EVERY UNDISCH_TAC
     [`(x2:A) IN ring_carrier k`; `(x0:A) IN ring_carrier k`;
      `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k:A->bool`]
    THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    EC_CENTRE_ADD_PRODUCT) THEN
  ASM_REWRITE_TAC[CONJUNCT2 ec_neg] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A` (X_CHOOSE_THEN
    `x4:A` (X_CHOOSE_THEN `y4:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x3:A,y3:A)`)) THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[RING_OF_INT];
    MRC_CURVE_CARRIER_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x2:A`;
                 `ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                   (ring_of_int k A1) x2) (ring_of_int k A3))):A`]
    MRC_CHORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`] EC_CURVE_NEG) THEN
    ASM_SIMP_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x5:A` (X_CHOOSE_THEN `y5:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `x4:A = x5`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `y4:A = y5`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x2:A`;
                 `y2:A`] MRC_NEG_Y) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MRC_REGIME THEN
  EXISTS_TAC
   `ring_mul k (ring_sub k x4 x0) (ring_pow k (ring_sub k x1 x2) 2):A` THEN
  EXISTS_TAC
   `ring_add k
     (ring_add k (ring_mul k (ring_of_num k 4) (ring_sub k x1 x0))
                 (ring_mul k (ring_of_num k 4) (ring_sub k x2 x0)))
     (ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                 (ring_mul k (ring_of_num k 12) x0)):A` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_int k A1:A`;
                 `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`;
                 `ring_sub k y1 y0:A`; `ring_sub k y2 y0:A`;
                 `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`;
                 `ring_sub k x1 x2:A`; `ring_sub k x4 x0:A`] MRC_ML_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[RING_SUB; RING_OF_INT] THEN
                            NO_TAC) THEN
    TRY(ASM_SIMP_TAC[RING_SUB_EQ_0] THEN NO_TAC) THEN
    TRY(MRC_VAL_TAC THEN NO_TAC) THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1:A) IN ring_carrier k`; `(x2:A) IN ring_carrier k`;
      `(x0:A) IN ring_carrier k`] THEN
    ZCC_PURE_RING_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THEN TRY(MRC_VAL_TAC THEN NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (term_match []
     `ring_mul (k:A ring) (ring_mul k (ring_sub k x x0) (ring_sub k y x0))
        (ring_pow k z 2)`)
     (lhs(concl th)))) THEN
  MAP_EVERY UNDISCH_TAC
   [`(x1:A) IN ring_carrier k`; `(x2:A) IN ring_carrier k`;
    `(x0:A) IN ring_carrier k`; `(x3:A) IN ring_carrier k`;
    `(x4:A) IN ring_carrier k`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN
     ring_carrier k:A->bool`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_b2(integer_ring,A1,A2,A3,A4,A6)`]
    RING_OF_INT) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT DISCH_TAC THEN RING_TAC);;

(* P3 = P1 + P2 gives P3 + (-P2) = P1 and (-P2) + P3 = P1.                   *)

let MRC_SUM_BACK = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 x1 y1 x2 y2 x3 y3.
        field k /\
        (!P. ec_points (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) P <=>
             ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,
                       ring_of_int k A6) P) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (SOME(x3,y3))
             (SOME(x2,ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                (ring_of_int k A1) x2) (ring_of_int k A3))))) =
            SOME(x1,y1) /\
            ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (SOME(x2,ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                (ring_of_int k A1) x2) (ring_of_int k A3)))))
             (SOME(x3,y3)) =
            SOME(x1,y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]
    MRC_ADD_SUB) THEN
  ASM_SIMP_TAC[RING_OF_INT; CONJUNCT2 ec_neg] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC EC_ADD_SYM THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`] EC_CURVE_NEG) THEN
    ASM_SIMP_TAC[RING_OF_INT; ec_neg];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x3:A,y3:A)`)) THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[RING_OF_INT]]);;

(* Regime F0 / L^2 in m: P1 + P2 stays on the branch, since otherwise        *)
(* P3 = P1 + P2 and -P2 would be on one branch and the level part for them   *)
(* would contradict the level of P1 = P3 + (-P2).                            *)

let MRC_T4_BR1 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2 x3 y3.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ring_sub k x2 x0 IN m /\
        ~(x1 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ~(x2 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x2 x0) 2) IN m /\
        ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m /\
        ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3) /\
        ring_sub k x3 x0 IN m /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) 2)
        IN m /\
        ring_div k (ring_sub k x3 x0)
         (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) IN v /\
        ~(ring_div k (ring_sub k x3 x0)
           (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) IN m)
        ==> ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
             (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x3:A,y3:A)`)) THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[RING_OF_INT];
    MRC_CURVE_CARRIER_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k x1 x0 = ring_0 k) /\ ~(ring_sub k x2 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k:A->bool`
  ASSUME_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_sub k x3 x0:A`;
                 `ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0):A`]
    MRC_DIV_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `~(x3:A = x0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_sub k x0 x0 = ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x3 x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
       (ring_pow k (ring_sub k x3 x0) 2) =
      ring_div k
       (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) 2))
       (ring_pow k (ring_div k (ring_sub k x3 x0)
         (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0))) 2):A`
    SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_SQ1 THEN MRC_VAL_TAC; MRC_VAL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`; `y2:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x3:A`; `y3:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
     (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN (m:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
      (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN (m:A->bool))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
       (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) =
      ring_add k
       (ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
         (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)))
       (ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))):A`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0) IN ring_carrier k /\
        ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0) IN ring_carrier k /\
        ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0) IN
        ring_carrier (k:A ring)`
      MP_TAC THENL [MRC_VAL_TAC; ZCC_PURE_RING_TAC];
      MRC_VAL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`;
                 `ring_add k (ring_of_int k A2)
                             (ring_mul k (ring_of_num k 3) x0):A`;
                 `ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0):A`;
                 `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`]
    MRC_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x3:A`; `y3:A`; `x2:A`;
                 `ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                   (ring_of_int k A1) x2) (ring_of_int k A3))):A`]
    MRC_T4_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`]
        EC_CURVE_NEG) THEN
      ASM_SIMP_TAC[RING_OF_INT; ec_neg];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x2:A`;
                   `y2:A`] MRC_NEG_SLOPE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
       (ring_sub k (ring_neg k (ring_div k (ring_sub k y2 y0)
                                           (ring_sub k x2 x0)))
                   (ring_of_int k A1)) =
      ring_add k (ring_add k (ring_div k (ring_sub k y3 y0)
                                         (ring_sub k x3 x0))
                             (ring_div k (ring_sub k y2 y0)
                                         (ring_sub k x2 x0)))
                 (ring_of_int k A1):A`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0) IN ring_carrier k /\
      ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0) IN ring_carrier k /\
      ring_of_int k A1 IN ring_carrier (k:A ring)`
    MP_TAC THENL [MRC_VAL_TAC; ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`]
    MRC_SUM_BACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "i2")
    (CONJUNCTS_THEN2 (LABEL_TAC "ii2") (LABEL_TAC "iii2")))) THEN
  ASM_CASES_TAC
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)) 2)
    IN (v:A->bool)` THENL
   [ASM_CASES_TAC
     `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
       (ring_pow k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)) 2)
      IN (m:A->bool)` THENL
     [REMOVE_THEN "i2" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_div k (ring_sub k x1 x0)
         (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)) =
        ring_inv k (ring_mul k (ring_div k (ring_sub k x3 x0)
                                 (ring_mul k (ring_sub k x1 x0)
                                             (ring_sub k x2 x0)))
                               (ring_pow k (ring_sub k x2 x0) 2)):A`
      SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_A1 THEN MRC_VAL_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN MRC_VAL_TAC;
      REMOVE_THEN "ii2" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_div k (ring_pow k (ring_sub k x1 x0) 2)
          (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
        ring_inv k (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                      (ring_pow k (ring_sub k x1 x0) 2)):A`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MRC_FID_INV THEN MRC_VAL_TAC; ALL_TAC] THEN
      MRC_VAL_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "iii2" MP_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ring_pow k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0))
                 2)
      (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
    ring_inv k (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
      (ring_pow k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)) 2)):A`
  SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_INV THEN MRC_VAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k (ring_sub k x1 x0)
                 (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)))
      (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
    ring_mul k (ring_div k (ring_sub k x3 x0)
                 (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)))
     (ring_inv k (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
       (ring_pow k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) 2))):A`
  SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_A2 THEN MRC_VAL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q /\ r) ==> F`) THEN
  CONJ_TAC THEN MRC_VAL_TAC);;

(* Regime L^2 / F0 in m: P1 + P2 changes branch, since otherwise             *)
(* P3 = P1 + P2 and -P2 would be on different branches and the branch-ne     *)
(* results for them would contradict the level of P1 = P3 + (-P2).           *)

let MRC_T4_BR3 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2 x3 y3.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ring_sub k x2 x0 IN m /\
        ~(x1 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ~(x2 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x2 x0) 2) IN m /\
        ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m /\
        ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3) /\
        ring_sub k x3 x0 IN m /\
        ring_div k (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                          (ring_sub k x2 x0)) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m /\
        ring_div k (ring_mul k (ring_sub k x3 x0)
                     (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)))
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
        ~(ring_div k (ring_mul k (ring_sub k x3 x0)
                       (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)))
           (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m)
        ==> ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
             (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN v /\
            ~(ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
               (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x3:A,y3:A)`)) THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[RING_OF_INT];
    MRC_CURVE_CARRIER_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k x1 x0 = ring_0 k) /\ ~(ring_sub k x2 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k:A->bool`
  ASSUME_TAC THENL [MRC_VAL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_mul k (ring_sub k x3 x0)
                   (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)):A`;
                 `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0):A`]
    MRC_DIV_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_MUL; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(x3:A = x0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_sub k x0 x0 = ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x3 x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
       (ring_pow k (ring_sub k x3 x0) 2) =
      ring_div k
       (ring_div k (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                          (ring_sub k x2 x0)) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))
       (ring_pow k (ring_div k (ring_mul k (ring_sub k x3 x0)
                     (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)))
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))) 2):A`
    SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_SQ2 THEN MRC_VAL_TAC; MRC_VAL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`; `y2:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x3:A`; `y3:A`] MRC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [MRC_VAL_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
     (ring_sub k (ring_neg k (ring_div k (ring_sub k y2 y0)
                                         (ring_sub k x2 x0)))
                 (ring_of_int k A1)) =
    ring_add k
     (ring_add k
       (ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
         (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)))
       (ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))))
     (ring_add k (ring_mul k (ring_of_num k 2)
                   (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)))
                 (ring_of_int k A1)) /\
    ring_sub k
     (ring_sub k (ring_neg k (ring_div k (ring_sub k y2 y0)
                                         (ring_sub k x2 x0)))
                 (ring_of_int k A1))
     (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0)) =
    ring_neg k
     (ring_add k
       (ring_add k
         (ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
           (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)))
         (ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
           (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))))
       (ring_add k (ring_mul k (ring_of_num k 2)
                     (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)))
                   (ring_of_int k A1))):A`
  (LABEL_TAC "sid") THENL
   [SUBGOAL_THEN
     `ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0) IN ring_carrier k /\
      ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0) IN ring_carrier k /\
      ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0) IN ring_carrier k /\
      ring_of_int k A1 IN ring_carrier (k:A ring)`
    MP_TAC THENL [MRC_VAL_TAC; ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x2:A`;
                 `y2:A`] MRC_NEG_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ns") THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`]
    MRC_SUM_BACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
     (SOME(x2:A,ring_neg k (ring_add k y2 (ring_add k (ring_mul k
        (ring_of_int k A1) x2) (ring_of_int k A3)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`] EC_CURVE_NEG) THEN
    ASM_SIMP_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN (v:A->bool)` THENL
   [ASM_CASES_TAC
     `ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN (m:A->bool)` THENL
     [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                     `y0:A`; `x3:A`; `y3:A`; `x2:A`;
                     `ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                       (ring_of_int k A1) x2) (ring_of_int k A3))):A`]
        EC_LEVEL_ADD_BRANCH_NE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[option_INJ; PAIR_EQ; GSYM CONJ_ASSOC] THEN
      REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
      SUBGOAL_THEN
       `ring_div k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0))
                   (ring_sub k x3 x0) =
        ring_div k
         (ring_div k (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                            (ring_sub k x2 x0)) 2)
           (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))
         (ring_div k (ring_mul k (ring_sub k x3 x0)
                       (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)))
           (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))):A`
      SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_C THEN MRC_VAL_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p ==> ~(q /\ ~p /\ r)`) THEN MRC_VAL_TAC;
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                     `y0:A`; `x3:A`; `y3:A`; `x2:A`;
                     `ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                       (ring_of_int k A1) x2) (ring_of_int k A3))):A`]
        EC_ZERO_COMPONENT_ADD_BRANCH_NE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRC_VAL_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                     `y0:A`; `x1:A`; `y1:A`] MRC_NODE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`;
                 `ring_neg k (ring_add k y2 (ring_add k (ring_mul k
                   (ring_of_int k A1) x2) (ring_of_int k A3))):A`;
                 `x3:A`; `y3:A`]
    EC_LEVEL_ADD_BRANCH_NE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MRC_VAL_TAC THEN NO_TAC) THEN
    SUBGOAL_THEN
     `ring_div k (ring_sub k x2 x0) (ring_sub k x3 x0) =
      ring_inv k (ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0)):A`
    SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_INV THEN MRC_VAL_TAC; MRC_VAL_TAC];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k (ring_sub k x1 x0) (ring_sub k x3 x0))
               (ring_sub k x2 x0) =
    ring_mul k
     (ring_div k (ring_mul k (ring_sub k x3 x0)
                   (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)))
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))
     (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
       (ring_pow k (ring_sub k x2 x0) 2)):A`
  SUBST1_TAC THENL [MATCH_MP_TAC MRC_FID_D THEN MRC_VAL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p ==> ~(q /\ ~p /\ r)`) THEN MRC_VAL_TAC);;

(* The target: level and branch of P1 + P2 for P1, P2 on one branch.         *)

let EC_LEVEL_ADD_BRANCH_EQ = prove
 ( `!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ring_sub k x2 x0 IN m /\
        ~(x1 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ~(x2 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x2 x0) 2) IN m /\
        ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
         (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m
        ==> ?x3 y3.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2)) = SOME(x3,y3) /\
              ring_sub k x3 x0 IN m /\
              (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0))
                  2) IN m
               ==> ring_div k (ring_sub k x3 x0)
                (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0)) IN v /\
                   ~(ring_div k (ring_sub k x3 x0)
                      (ring_mul k (ring_sub k x1 x0)
                        (ring_sub k x2 x0)) IN m) /\
                   ring_sub k (ring_div k (ring_sub k y3 y0)
                                (ring_sub k x3 x0))
                    (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m) /\
              (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_mul k (ring_sub k x1 x0) (ring_sub k x2 x0))
                  2) IN v /\
               ~(ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                  (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                (ring_sub k x2 x0))
                    2) IN m)
               ==> ring_div k (ring_pow k (ring_sub k x3 x0) 2)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v) /\
              (ring_div k (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                        (ring_sub k x2 x0))
                            2)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m
               ==> ring_div k (ring_mul k (ring_sub k x3 x0)
                                (ring_mul k (ring_sub k x1 x0)
                                  (ring_sub k x2 x0)))
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
                   ~(ring_div k (ring_mul k (ring_sub k x3 x0)
                                  (ring_mul k (ring_sub k x1 x0)
                                    (ring_sub k x2 x0)))
                      (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m) /\
                   ring_sub k (ring_div k (ring_sub k y3 y0)
                                (ring_sub k x3 x0))
                    (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN v /\
                   ~(ring_sub k (ring_div k (ring_sub k y3 y0)
                                  (ring_sub k x3 x0))
                      (ring_div k (ring_sub k y1 y0)
                        (ring_sub k x1 x0)) IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`] MRC_T4_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "i")
    (CONJUNCTS_THEN2 (LABEL_TAC "ii") (LABEL_TAC "iii"))))))) THEN
  MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    REMOVE_THEN "i" (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`]
      MRC_T4_BR1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "ii" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  REMOVE_THEN "iii" (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`]
    MRC_T4_BR3) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level calculus with E_0 and antipodal points.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1. Group identities in an abelian group, transferred to the          *)
(* points of a nonsingular Weierstrass curve.                                *)
(* ------------------------------------------------------------------------- *)

let MRD_ABELIAN = prove
 (`!G r p:A.
        abelian_group G /\ r IN group_carrier G /\ p IN group_carrier G
        ==> group_mul G (group_inv G r) (group_mul G r p) = p /\
            group_mul G (group_mul G (group_mul G r p) (group_mul G r p))
             (group_inv G (group_mul G r r)) = group_mul G p p /\
            group_mul G (group_mul G r p) (group_inv G p) = r /\
            group_mul G p (group_inv G (group_mul G r p)) = group_inv G r /\
            group_mul G (group_inv G r) (group_mul G (group_mul G r p) p) =
            group_mul G p p /\
            group_mul G (group_mul G r p) (group_mul G r p) =
            group_mul G (group_mul G r r) (group_mul G p p) /\
            group_mul G (group_mul G r p) (group_inv G r) = p /\
            group_mul G (group_mul G r r) (group_inv G (group_mul G r p)) =
            group_mul G r (group_inv G p)`,
  REWRITE_TAC[abelian_group] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G r p = group_mul G p (r:A)` (LABEL_TAC "c1")
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G r r) (group_mul G p p) =
    group_mul G (group_mul G p p) (group_mul G r (r:A))`
  (LABEL_TAC "c2") THENL [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G r p) (group_mul G r p) =
    group_mul G (group_mul G r r) (group_mul G p (p:A))`
  (LABEL_TAC "c3") THENL [USE_THEN "c1" MP_TAC THEN GROUP_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GROUP_TAC;
    USE_THEN "c3" SUBST1_TAC THEN USE_THEN "c2" MP_TAC THEN GROUP_TAC;
    GROUP_TAC;
    GROUP_TAC;
    GROUP_TAC;
    USE_THEN "c3" ACCEPT_TAC;
    USE_THEN "c1" MP_TAC THEN GROUP_TAC;
    USE_THEN "c1" MP_TAC THEN GROUP_TAC]);;

let MRD_EC_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> abelian_group(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_carrier(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_curve(f,a1,a2,a3,a4,a6) /\
            group_inv(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_neg(f,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_add(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  ASM_SIMP_TAC[EC_GROUP]);;

let MRD_EC_IDS = prove
 (`!f a1 a2 a3 a4 a6 r p:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) r /\ ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) r)
             (ec_add(f,a1,a2,a3,a4,a6) r p) = p /\
            ec_add(f,a1,a2,a3,a4,a6)
             (ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r p)
               (ec_add(f,a1,a2,a3,a4,a6) r p))
             (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r r)) =
            ec_add(f,a1,a2,a3,a4,a6) p p /\
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r p)
             (ec_neg(f,a1,a2,a3,a4,a6) p) = r /\
            ec_add(f,a1,a2,a3,a4,a6) p
             (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r p)) =
            ec_neg(f,a1,a2,a3,a4,a6) r /\
            ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) r)
             (ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r p) p) =
            ec_add(f,a1,a2,a3,a4,a6) p p /\
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r p)
             (ec_add(f,a1,a2,a3,a4,a6) r p) =
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r r)
             (ec_add(f,a1,a2,a3,a4,a6) p p) /\
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r p)
             (ec_neg(f,a1,a2,a3,a4,a6) r) = p /\
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r r)
             (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r p)) =
            ec_add(f,a1,a2,a3,a4,a6) r (ec_neg(f,a1,a2,a3,a4,a6) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    MRD_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `r:(A#A)option`; `p:(A#A)option`] MRD_ABELIAN) THEN
  ASM_REWRITE_TAC[IN]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. Field identities (over f, for FIELD_TAC) and valuation-ring       *)
(* facts: reciprocal pairs, shallow-or-antipodal, levels.                    *)
(* ------------------------------------------------------------------------- *)

let MRD_DIV_RECIP = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f)
        ==> ring_mul f (ring_div f a b) (ring_div f b a) = ring_1 f`,
  FIELD_TAC);;

let MRD_DIV_LEVEL = prove
 (`!f a b c:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(b = ring_0 f) /\ ~(c = ring_0 f)
        ==> a = ring_mul f (ring_div f (ring_mul f a b) c) (ring_div f c b)`,
  FIELD_TAC);;

let MRD_DIV_SQ = prove
 (`!f a b c:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(b = ring_0 f) /\ ~(c = ring_0 f)
        ==> ring_pow f (ring_div f a b) 2 =
            ring_mul f (ring_div f (ring_pow f a 2) c)
                       (ring_div f c (ring_pow f b 2))`,
  FIELD_TAC);;

let MRD_DIV_SHIFT = prove
 (`!f x0 x1 x2:A.
        field f /\ x0 IN ring_carrier f /\ x1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ ~(x2 = x0)
        ==> ring_div f (ring_sub f x1 x2) (ring_sub f x2 x0) =
            ring_sub f (ring_div f (ring_sub f x1 x0) (ring_sub f x2 x0))
                       (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_sub f x2 x0 = ring_0 f:A)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN FIELD_TAC);;

let MRD_DIV_PRODUCT = prove
 (`!f x1 x2 x3 x4 d c e:A.
        field f /\ x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\ x4 IN ring_carrier f /\
        d IN ring_carrier f /\ c IN ring_carrier f /\ e IN ring_carrier f /\
        ~(c = ring_0 f) /\ ~(x2 = ring_0 f) /\ ~(x3 = ring_0 f) /\
        ring_mul f (ring_mul f x3 x4) (ring_pow f d 2) =
        ring_add f (ring_pow f (ring_mul f x1 x2) 2) (ring_mul f c e)
        ==> ring_mul f (ring_div f (ring_pow f (ring_mul f x3 x2) 2) c)
             (ring_mul f (ring_div f x4 x3) (ring_pow f (ring_div f d x2) 2)) =
            ring_add f (ring_mul f (ring_div f (ring_pow f x1 2) c)
                                   (ring_pow f x2 2))
                       e`,
  FIELD_TAC);;

(* Valuation facts.                                                          *)

let MRD_VAL_RECIP_M = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_mul k a b = ring_1 k /\ ~(a IN v)
        ==> b IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k a = b:A` (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]);;

let MRD_VAL_RECIP_NOT = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_mul k a b = ring_1 k /\ a IN m /\ b IN v
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`] o el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let MRD_VAL_RECIP_UNIT = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_mul k a b = ring_1 k /\ b IN v /\ ~(b IN m)
        ==> a IN v /\ ~(a IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_DIV THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `b:A`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul k b a = ring_1 k:A` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM]; ASM_MESON_TAC[IN_SUBRING_1]];
    DISCH_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MRD_VAL_RECIP_NOT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `m:A->bool`;
                          `a:A`; `b:A`] THEN
    ASM_REWRITE_TAC[]]);;

let MRD_VAL_UNIT_CANCEL = prove
 (`!(k:A ring) v m z u.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN ring_carrier k /\ u IN v /\ ~(u IN m) /\
        ring_mul k z u IN v /\ ~(ring_mul k z u IN m)
        ==> z IN v /\ ~(z IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_DIV THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `u:A`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul k u z = ring_mul k z u:A` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM SET_TAC[]; ASM_REWRITE_TAC[]];
    DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul k z u IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[]]);;

let MRD_VAL_UNIT_ADD = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN m /\ b IN v /\ ~(b IN m)
        ==> ring_add k a b IN v /\ ~(ring_add k a b IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM SET_TAC[];
    DISCH_TAC THEN UNDISCH_TAC `~((b:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `b = ring_sub k (ring_add k a b) (a:A)` SUBST1_TAC THENL
     [SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k`
      MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      CONV_TAC RING_RULE;
      USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]]]);;

(* A point near the node is shallow (X <> 0, F0 / X^2 in m) or antipodal     *)
(* (X^2 / F0 in v), and not both.                                            *)

let MRD_VAL_DICHOTOMY = prove
 (`!(k:A ring) v m c x x0.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        x IN ring_carrier k /\ x0 IN ring_carrier k
        ==> (~(x = x0) /\
             ring_div k c (ring_pow k (ring_sub k x x0) 2) IN m) \/
            ring_div k (ring_pow k (ring_sub k x x0) 2) c IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:A = x0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_sub k x x0) 2 IN ring_carrier k /\
    ~(ring_pow k (ring_sub k x x0) 2 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_SUB; FIELD_POW_EQ_0; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_div k (ring_pow k (ring_sub k x x0) 2) c IN (v:A->bool)`
  THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MRD_VAL_RECIP_M THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->bool`;
    `ring_div k (ring_pow k (ring_sub k x x0) 2) c:A`] THEN
  ASM_SIMP_TAC[RING_DIV; MRD_DIV_RECIP]);;

let MRD_VAL_NOT_BOTH = prove
 (`!(k:A ring) v m c x x0.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        x IN ring_carrier k /\ x0 IN ring_carrier k /\ ~(x = x0) /\
        ring_div k c (ring_pow k (ring_sub k x x0) 2) IN m /\
        ring_div k (ring_pow k (ring_sub k x x0) 2) c IN v
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (ring_sub k x x0) 2 IN ring_carrier k /\
    ~(ring_pow k (ring_sub k x x0) 2 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_SUB; FIELD_POW_EQ_0; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC MRD_VAL_RECIP_NOT THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_div k c (ring_pow k (ring_sub k x x0) 2):A`;
    `ring_div k (ring_pow k (ring_sub k x x0) 2) c:A`] THEN
  ASM_SIMP_TAC[MRD_DIV_RECIP]);;

let MRD_VAL_TRICHOTOMY = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_div k a b IN m \/ ring_div k b a IN m \/
            ring_div k a b IN v /\ ~(ring_div k a b IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_div k a b IN (m:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_div k a b IN (v:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MRD_VAL_RECIP_M THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `ring_div k a b:A`] THEN
  ASM_SIMP_TAC[RING_DIV; MRD_DIV_RECIP]);;

(* The valuation part of the antipodal-plus-shallow case: from the product   *)
(* formula X3 X4 (x1 - x2)^2 = (X1 X2)^2 + c (4 X1 + 4 X2 + b), with X4 / X3 *)
(* and b units, X1 / X2 in m and X1^2 / c in v, (X3 X2)^2 / c is a unit.     *)

let MRD_PRODUCT_UNIT = prove
 (`!(k:A ring) v m c b x0 x1 x2 x3 x4.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ b IN v /\ ~(b IN m) /\
        x0 IN ring_carrier k /\ x1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ x3 IN ring_carrier k /\
        x4 IN ring_carrier k /\
        ring_sub k x1 x0 IN m /\
        ring_div k (ring_pow k (ring_sub k x1 x0) 2) c IN v /\
        ring_sub k x2 x0 IN m /\ ~(x2 = x0) /\ ~(x3 = x0) /\
        ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN m /\
        ring_div k (ring_sub k x4 x0) (ring_sub k x3 x0) IN v /\
        ~(ring_div k (ring_sub k x4 x0) (ring_sub k x3 x0) IN m) /\
        ring_mul k (ring_mul k (ring_sub k x3 x0) (ring_sub k x4 x0))
                   (ring_pow k (ring_sub k x1 x2) 2) =
        ring_add k (ring_pow k (ring_mul k (ring_sub k x1 x0)
                                 (ring_sub k x2 x0)) 2)
         (ring_mul k c
           (ring_add k
             (ring_add k (ring_mul k (ring_of_num k 4) (ring_sub k x1 x0))
                         (ring_mul k (ring_of_num k 4) (ring_sub k x2 x0)))
             b))
        ==> ring_div k (ring_pow k (ring_mul k (ring_sub k x3 x0)
                                     (ring_sub k x2 x0)) 2) c IN v /\
            ~(ring_div k (ring_pow k (ring_mul k (ring_sub k x3 x0)
                                       (ring_sub k x2 x0)) 2) c IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k x2 x0 = ring_0 k) /\ ~(ring_sub k x3 x0 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ring_add k
         (ring_add k (ring_mul k (ring_of_num k 4) (ring_sub k x1 x0))
                     (ring_mul k (ring_of_num k 4) (ring_sub k x2 x0)))
         (b:A)` THEN
  SUBGOAL_THEN `(e:A) IN v /\ ~(e IN m)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN MATCH_MP_TAC MRD_VAL_UNIT_ADD THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN CONJ_TAC THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_div k (ring_pow k (ring_sub k x1 x0) 2) c)
                           (ring_pow k (ring_sub k x2 x0) 2)) e IN v /\
    ~(ring_add k (ring_mul k (ring_div k (ring_pow k (ring_sub k x1 x0) 2) c)
                             (ring_pow k (ring_sub k x2 x0) 2)) e IN
      (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC MRD_VAL_UNIT_ADD THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_2; RING_SUB] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`;
                 `ring_sub k x3 x0:A`; `ring_sub k x4 x0:A`;
                 `ring_sub k x1 x2:A`; `c:A`; `e:A`] MRD_DIV_PRODUCT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
  ABBREV_TAC `w = ring_div k (ring_sub k x1 x2) (ring_sub k x2 x0):A` THEN
  SUBGOAL_THEN `(w:A) IN v /\ ~(w IN m)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MP_TAC(ISPECL [`k:A ring`; `x0:A`; `x1:A`; `x2:A`] MRD_DIV_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[IN_SUBRING_1] THEN
      ASM SET_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sub k (ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0))
         (ring_sub k (ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0))
                     (ring_1 k)) = ring_1 k:A`
      (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r a (ring_sub r a (ring_1 r)) = ring_1 r:A`) THEN
        RING_CARRIER_TAC;
        USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k w 2 IN v /\ ~(ring_pow k w 2 IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~((w:A) IN m)` THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A`]
        MRC_SQ_M) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_div k (ring_pow k (ring_mul k (ring_sub k x3 x0)
                                        (ring_sub k x2 x0)) 2) c:A`;
    `ring_mul k (ring_div k (ring_sub k x4 x0) (ring_sub k x3 x0))
                (ring_pow k w 2):A`] MRD_VAL_UNIT_CANCEL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3. E_0 is closed under negation and addition; the node               *)
(* criterion at a critical centre; sums of shallow points on the same        *)
(* branch, or of a deeper shallow point and another, are outside E_0.        *)
(* ------------------------------------------------------------------------- *)

let MRD_ZERO_FACTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R1 R2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R1 /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R2 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R1 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R2
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R1) /\
            ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R1 R2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (NONE:(A#A)option)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) R)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `NONE:(A#A)option`; `R:(A#A)option`]
      EC_ZERO_COMPONENT_SUB) THEN
    ASM_REWRITE_TAC[ec_curve; ec_add];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `R1:(A#A)option`;
                 `ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6) R2`]
    EC_ZERO_COMPONENT_SUB) THEN
  SUBGOAL_THEN
   `ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R2) = R2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EC_NEG_NEG THEN ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[EC_CURVE_NEG; RING_OF_INT]);;

let MRD_CLOSURE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q
        ==> (!P Q. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) P /\
                   ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) Q
                   ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                        (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) P Q)) /\
            (!P. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) P
                 ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                      (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) P)) /\
            (!P Q. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) P /\
                   ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) Q /\
                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6) P /\
                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
                   ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                        (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) P Q)) /\
            (!P. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) P /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6) P
                 ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                      (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG; RING_OF_INT] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `P:(A#A)option`; `Q:(A#A)option`] MRD_ZERO_FACTS);
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `P:(A#A)option`; `P:(A#A)option`] MRD_ZERO_FACTS)] THEN
  ASM_SIMP_TAC[]);;

(* Closure goals: ec_curve and ec_zero_component of sums and negatives,      *)
(* from the labelled facts "cadd", "cneg", "zadd" and "zneg" (instances      *)
(* of MRD_CLOSURE) and atomic assumptions.                                   *)

let MRD_CLOSURE_TAC =
  let rec tac g =
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (CONJ_TAC THEN tac) ORELSE
     (FIRST(map (fun s -> USE_THEN s MATCH_MP_TAC)
                ["zadd"; "zneg"; "cadd"; "cneg"]) THEN tac)) g in
  tac;;

let MRD_NODE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y))
        ==> (~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) <=>
             ring_sub k x x0 IN m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ZCC_VIN_TAC);;

let MRD_SHALLOW_ADD_NOTZ = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ~(x1 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ring_sub k x2 x0 IN m /\ ~(x2 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x2 x0) 2) IN m
        ==> ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
             (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m \/
            ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN m
            ==> ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (SOME(x1,y1)) (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x3 y3. ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3) /\
            ring_sub k x3 x0 IN m
            ==> ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (SOME(x1,y1)) (SOME(x2:A,y2)))`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x3:A`; `y3:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
     (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN (m:A->bool)`
  THENL
   [DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_LEVEL_ADD_BRANCH_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "key" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x1:A`; `y1:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x2:A`; `y2:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    EC_LEVEL_ADD_BRANCH_NE) THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
    STRIP_ASSUME_TAC)) THEN
  USE_THEN "key" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]
      EC_CURVE_ADD) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ x1 IN ring_carrier k /\ x2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve; ec_critical_centre]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x3 x0:A`; `ring_sub k x2 x0:A`;
                 `ring_sub k x1 x0:A`] MRD_DIV_LEVEL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

let MRD_SHALLOW_DOUBLE_NOTZ = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x x0) 2) IN m
        ==> ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
              (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                (SOME(x,y)) (SOME(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x:A`; `y:A`; `x:A`; `y:A`]
    MRD_SHALLOW_ADD_NOTZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN DISJ1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k /\
    x IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve; ec_critical_centre]) THEN
    ASM SET_TAC[];
    ASM_SIMP_TAC[RING_SUB_REFL; RING_DIV; RING_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4. Adding a point of E_0 to a point near the node.                   *)
(* ------------------------------------------------------------------------- *)

let EC_LEVEL_ADD_ZERO_COMPONENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 R x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x2 x0 IN m
        ==> ?x3 y3.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               R
               (SOME(x2,y2)) = SOME(x3,y3) /\
              ring_sub k x3 x0 IN m /\
              (~(x2 = x0) /\
               ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k x2 x0) 2) IN m
               ==> ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN v /\
                   ~(ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN m) /\
                   ring_sub k (ring_div k (ring_sub k y3 y0)
                                (ring_sub k x3 x0))
                    (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m) /\
              (ring_div k (ring_pow k (ring_sub k x2 x0) 2)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v
               ==> ring_div k (ring_pow k (ring_sub k x3 x0) 2)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`] MRD_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cadd") (CONJUNCTS_THEN2
   (LABEL_TAC "cneg") (CONJUNCTS_THEN2 (LABEL_TAC "zadd")
   (LABEL_TAC "zneg")))) THEN
  MP_TAC(GEN `r:(A#A)option` (GEN `p:(A#A)option`
   (ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
            `ring_of_int k A3:A`; `ring_of_int k A4:A`;
            `ring_of_int k A6:A`; `r:(A#A)option`; `p:(A#A)option`]
    MRD_EC_IDS))) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN(LABEL_TAC "ids") THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ (y0:A) IN ring_carrier k /\
    (x2:A) IN ring_carrier k /\ (y2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve; ec_critical_centre]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`] EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_centre_value] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x2:A`; `y2:A`] MRD_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_zero_component (k:A ring) (v,m) (A1,A2,A3,A4,A6)
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R)`
  ASSUME_TAC THENL [MRD_CLOSURE_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~ec_zero_component (k:A ring) (v,m) (A1,A2,A3,A4,A6)
      (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R (SOME(x2,y2)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x2:A,y2:A))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "ids" (MP_TAC o SPECL [`R:(A#A)option`; `SOME(x2:A,y2:A)`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o el 0 o CONJUNCTS) THEN
    MRD_CLOSURE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3. ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) R (SOME(x2,y2)) =
            SOME(x3:A,y3:A) /\
            ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x3,y3))`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN
    SPEC_TAC(`ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R (SOME(x2:A,y2:A))`,
             `P:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_INJ; PAIR_EQ] THEN
    REWRITE_TAC[ec_zero_component] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MRD_CLOSURE_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x3:A`; `y3:A`] MRD_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k /\ (y3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x2:A`; `y2:A`]
      MRD_SHALLOW_DOUBLE_NOTZ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~(x3:A = x0) /\
      ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
       (ring_pow k (ring_sub k x3 x0) 2) IN m`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                     `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)`;
                     `x3:A`; `x0:A`] MRD_VAL_DICHOTOMY) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                     `x0:A`; `y0:A`; `x3:A`; `y3:A`; `x3:A`; `y3:A`]
        EC_ZERO_COMPONENT_ADD_ANTIPODAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
          (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6)
            (SOME(x2:A,y2:A)) (SOME(x2,y2)))` THEN
      REWRITE_TAC[] THEN
      USE_THEN "ids" (MP_TAC o SPECL [`R:(A#A)option`; `SOME(x2:A,y2:A)`]) THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o el 1 o CONJUNCTS) THEN
      MRD_CLOSURE_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN v /\
      ~(ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN (m:A->bool))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                     `ring_sub k x3 x0:A`; `ring_sub k x2 x0:A`]
        MRD_VAL_TRICHOTOMY) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
      MATCH_MP_TAC(TAUT `~a /\ ~b ==> a \/ b \/ c ==> c`) THEN
      CONJ_TAC THEN DISCH_TAC THENL
       [USE_THEN "cneg" (MP_TAC o SPEC `SOME(x2:A,y2:A)`) THEN
        ANTS_TAC THEN ASM_REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
        USE_THEN "ids"
         (MP_TAC o SPECL [`R:(A#A)option`; `SOME(x2:A,y2:A)`]) THEN
        ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
        REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                       `x0:A`; `y0:A`; `x3:A`; `y3:A`; `x2:A`;
                       `ring_neg k (ring_add k y2
                          (ring_add k (ring_mul k (ring_of_int k A1) x2)
                                      (ring_of_int k A3))):A`]
          MRD_SHALLOW_ADD_NOTZ) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "cneg" (MP_TAC o SPEC `SOME(x3:A,y3:A)`) THEN
        ANTS_TAC THEN ASM_REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
        USE_THEN "ids"
         (MP_TAC o SPECL [`R:(A#A)option`; `SOME(x2:A,y2:A)`]) THEN
        ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
        REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                       `x0:A`; `y0:A`; `x2:A`; `y2:A`; `x3:A`;
                       `ring_neg k (ring_add k y3
                          (ring_add k (ring_mul k (ring_of_int k A1) x3)
                                      (ring_of_int k A3))):A`]
          MRD_SHALLOW_ADD_NOTZ) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x3:A`; `y3:A`] EC_NODE_SLOPE_SHALLOW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x2:A`; `y2:A`] EC_NODE_SLOPE_SHALLOW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x3:A`; `y3:A`; `x2:A`; `y2:A`]
      EC_ZERO_COMPONENT_ADD_BRANCH_NE) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
        (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
          (SOME(x2:A,y2:A)) (SOME(x2,y2)))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "ids" (MP_TAC o SPECL [`R:(A#A)option`; `SOME(x2:A,y2:A)`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o el 4 o CONJUNCTS) THEN
    MRD_CLOSURE_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)`;
                   `x3:A`; `x0:A`] MRD_VAL_DICHOTOMY) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x3:A`; `y3:A`]
      MRD_SHALLOW_DOUBLE_NOTZ) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ids" (MP_TAC o SPECL [`R:(A#A)option`; `SOME(x2:A,y2:A)`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o el 5 o CONJUNCTS) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x2:A`; `y2:A`; `x2:A`; `y2:A`]
      EC_ZERO_COMPONENT_ADD_ANTIPODAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MRD_CLOSURE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 5. EC_LEVEL_ADD_ZERO_COMPONENT with the sum given.                   *)
(* ------------------------------------------------------------------------- *)

let MRD_LEVEL_ADD_ZC_EQ = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 R x2 y2 x3 y3.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x2 x0 IN m /\
        ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
         R (SOME(x2,y2)) = SOME(x3,y3)
        ==> ring_sub k x3 x0 IN m /\
            (~(x2 = x0) /\
             ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
              (ring_pow k (ring_sub k x2 x0) 2) IN m
             ==> ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN v /\
                 ~(ring_div k (ring_sub k x3 x0) (ring_sub k x2 x0) IN m) /\
                 ring_sub k (ring_div k (ring_sub k y3 y0)
                              (ring_sub k x3 x0))
                  (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m) /\
            (ring_div k (ring_pow k (ring_sub k x2 x0) 2)
              (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v
             ==> ring_div k (ring_pow k (ring_sub k x3 x0) 2)
              (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `R:(A#A)option`; `x2:A`; `y2:A`]
    EC_LEVEL_ADD_ZERO_COMPONENT) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x4:A` (X_CHOOSE_THEN `y4:A` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* Part 6. An antipodal point plus a shallow one.                            *)
(* ------------------------------------------------------------------------- *)

let EC_LEVEL_ADD_ANTIPODAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\
        ring_div k (ring_pow k (ring_sub k x1 x0) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
        ring_sub k x2 x0 IN m /\ ~(x2 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x2 x0) 2) IN m
        ==> ?x3 y3.
              ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (SOME(x2,y2)) = SOME(x3,y3) /\
              ring_div k (ring_pow k (ring_mul k (ring_sub k x3 x0)
                                       (ring_sub k x2 x0))
                           2)
               (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
              ~(ring_div k (ring_pow k (ring_mul k (ring_sub k x3 x0)
                                         (ring_sub k x2 x0))
                             2)
                 (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN m) /\
              ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
               (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN v /\
              ~(ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
                 (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`] MRD_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cadd") (CONJUNCTS_THEN2
   (LABEL_TAC "cneg") (CONJUNCTS_THEN2 (LABEL_TAC "zadd")
   (LABEL_TAC "zneg")))) THEN
  MP_TAC(GEN `r:(A#A)option` (GEN `p:(A#A)option`
   (ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
            `ring_of_int k A3:A`; `ring_of_int k A4:A`;
            `ring_of_int k A6:A`; `r:(A#A)option`; `p:(A#A)option`]
    MRD_EC_IDS))) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN(LABEL_TAC "ids") THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ (y0:A) IN ring_carrier k /\
    (x1:A) IN ring_carrier k /\ (y1:A) IN ring_carrier k /\
    (x2:A) IN ring_carrier k /\ (y2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve; ec_critical_centre]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
     (ring_mul k (ring_of_num k 12) x0) IN v /\
    ~(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
       (ring_mul k (ring_of_num k 12) x0) IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [ec_critical_centre]) THEN
    ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`] EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_centre_value] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x2:A`; `y2:A`] MRD_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x2:A`; `y2:A`]
    MRD_SHALLOW_DOUBLE_NOTZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "cneg" (MP_TAC o SPEC `SOME(x1:A,y1:A)`) THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0):A`]
      MRC_SQ_M) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)`]
      MRD_DIV_SQ) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x1:A = x2)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN (m:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div k (ring_sub k x2 x0) (ring_sub k x2 x0) = ring_1 k:A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    EC_CENTRE_ADD_PRODUCT) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_critical_centre]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
   (X_CHOOSE_THEN `x4:A` (X_CHOOSE_THEN `y4:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
       (SOME(x1:A,y1:A)) (SOME(x2,y2)) = SOME(x3,y3)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MRD_CLOSURE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x3:A,y3:A))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "ids"
     (MP_TAC o SPECL [`SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o el 6 o CONJUNCTS) THEN REWRITE_TAC[ec_neg] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `SOME(x3:A,y3:A)`; `x1:A`;
                   `ring_neg k (ring_add k y1
                      (ring_add k (ring_mul k (ring_of_int k A1) x1)
                                  (ring_of_int k A3))):A`;
                   `x2:A`; `y2:A`] MRD_LEVEL_ADD_ZC_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC MRD_VAL_NOT_BOTH THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)`; `x2:A`; `x0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x3:A`; `y3:A`] MRD_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k /\ (y3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x3:A,y3:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(x3:A = x0) /\
    ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x3 x0) 2) IN m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)`;
                   `x3:A`; `x0:A`] MRD_VAL_DICHOTOMY) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x2:A,y2:A))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "ids"
     (MP_TAC o SPECL [`SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o el 6 o CONJUNCTS) THEN
    REWRITE_TAC[ec_neg] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x3:A`; `y3:A`; `x1:A`;
                   `ring_neg k (ring_add k y1
                      (ring_add k (ring_mul k (ring_of_int k A1) x1)
                                  (ring_of_int k A3))):A`]
      EC_ZERO_COMPONENT_ADD_ANTIPODAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k x4 x0) (ring_sub k x3 x0) IN v /\
    ~(ring_div k (ring_sub k x4 x0) (ring_sub k x3 x0) IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cneg" (MP_TAC o SPEC `SOME(x3:A,y3:A)`) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
    USE_THEN "ids"
     (MP_TAC o SPECL [`SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o el 7 o CONJUNCTS) THEN REWRITE_TAC[ec_neg] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`; `x1:A`; `y1:A`; `x1:A`; `y1:A`]
      EC_ZERO_COMPONENT_ADD_ANTIPODAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `x0:A`; `y0:A`;
                   `ec_add (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)
                     (SOME(x1:A,y1:A)) (SOME(x1,y1))`;
                   `x3:A`;
                   `ring_neg k (ring_add k y3
                      (ring_add k (ring_mul k (ring_of_int k A1) x3)
                                  (ring_of_int k A3))):A`;
                   `x4:A`; `y4:A`] MRD_LEVEL_ADD_ZC_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MRD_CLOSURE_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x4:A) IN ring_carrier k` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x4:A,y4:A))`
    MP_TAC THENL
     [UNDISCH_TAC
       `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x1:A,y1:A))
         (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x2,y2))) =
        SOME(x4,y4)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MRD_CLOSURE_TAC;
      SIMP_TAC[ec_curve]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)`;
                 `ring_add k
                   (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                   (ring_mul k (ring_of_num k 12) x0):A`;
                 `x0:A`; `x1:A`; `x2:A`; `x3:A`; `x4:A`] MRD_PRODUCT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)) 2)
    IN v /\
    ~(ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
       (ring_pow k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)) 2)
      IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC MRD_VAL_RECIP_UNIT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_div k
        (ring_pow k (ring_mul k (ring_sub k x3 x0) (ring_sub k x2 x0)) 2)
        (ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0))`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MRD_DIV_RECIP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_MUL; RING_SUB; ARITH_EQ] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
                 RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x3:A`; `y3:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x2:A`; `y2:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x3:A`; `y3:A`; `x2:A`; `y2:A`]
    EC_LEVEL_ADD_BRANCH_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x5:A` (X_CHOOSE_THEN `y5:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o CONJUNCT1 o CONJUNCT2))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x5:A,y5:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
       (SOME(x3:A,y3:A)) (SOME(x2,y2)) = SOME(x5,y5)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MRD_CLOSURE_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x1:A`;
                 `ring_neg k (ring_add k y1
                    (ring_add k (ring_mul k (ring_of_int k A1) x1)
                                (ring_of_int k A3))):A`;
                 `x5:A`; `y5:A`] EC_ZERO_COMPONENT_ADD_ANTIPODAL) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ids" (MP_TAC o SPECL [`SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]) THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN REWRITE_TAC[ec_neg] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inertia at a multiplicative prime.                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An element of the decomposition group preserves valuations: g z / z is a  *)
(* unit of v (QBAR_DECOMPOSITION_GROUP_VALUATION at m INTER O_k).            *)
(* ------------------------------------------------------------------------- *)

let EC_DECOMPOSITION_RATIO_UNIT = prove
 (`!(k:A ring) q v m g z.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m) /\
        z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> ring_div k (g z) z IN v /\ ~(ring_div k (g z) z IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
     (decomposition_group(subfield_generated k {},k) I
       (m INTER ring_carrier(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                 `z:A`] QBAR_DECOMPOSITION_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inertia elements fixing the centre keep the level and the branch of a     *)
(* shallow point.                                                            *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_LEVEL_BRANCH = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 g x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        g IN
        group_carrier (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v)
                        m) /\
        g x0 = x0 /\ g y0 = y0 /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x x0) 2) IN m
        ==> ring_div k (ring_sub k (g x) x0) (ring_sub k x x0) IN v /\
            ~(ring_div k (ring_sub k (g x) x0) (ring_sub k x x0) IN m) /\
            ring_sub k (ring_div k (ring_sub k (g y) y0) (ring_sub k (g x) x0))
                       (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_critical_centre]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x0 = g(ring_sub k x x0) /\
    ring_sub k ((g:A->A) y) y0 = g(ring_sub k y y0)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\ ~(ring_sub k x x0 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                 `ring_sub k x x0:A`] EC_DECOMPOSITION_RATIO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_sub k y y0:A`; `ring_sub k x x0:A`]) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helpers: inertia elements fixing the centre fix F0; the valuation         *)
(* dichotomy a / b in m or b / a in v; homomorphisms and quotients.          *)
(* ------------------------------------------------------------------------- *)

let MRB_CENTRE_VALUE_FIXED = prove
 (`!(k:A ring) g A1 A2 A3 A4 A6 x0 y0.
        ring_homomorphism(k,k) g /\
        x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        g x0 = x0 /\ g y0 = y0
        ==> g(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
            ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_centre_value] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `ring_of_int k A1:A`;
                 `ring_of_int k A2:A`; `ring_of_int k A3:A`;
                 `ring_of_int k A4:A`; `ring_of_int k A6:A`; `x0:A`;
                 `y0:A`] ZCC_HOM_F) THEN
  ASM_REWRITE_TAC[RING_OF_INT; MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    (ASSUME `ring_homomorphism(k,k) (g:A->A)`)]);;

let MRB_VAL_DICHOTOMY = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_div k a b IN m \/ ring_div k b a IN v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_div k b a:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
  SUBGOAL_THEN `ring_inv k (ring_div k b a) = ring_div k a (b:A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_INV_MUL; RING_INV; FIELD_INV_INV] THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_INV];
    MESON_TAC[]]);;

let MRB_HOM_DIV_POW = prove
 (`!(k:A ring) g a b n.
        field k /\ ring_homomorphism(k,k) g /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ g a = a
        ==> ring_div k a (ring_pow k (g b) n) =
            g(ring_div k a (ring_pow k b n)) /\
            ring_div k (ring_pow k (g b) n) a =
            g(ring_div k (ring_pow k b n) a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime, inertia acts trivially on E / E_0. For R       *)
(* outside E_0, near the inertia-fixed centre: shallow points keep level and *)
(* branch (EC_ZERO_COMPONENT_SUB_BRANCH_EQ), antipodal ones stay antipodal   *)
(* (EC_ZERO_COMPONENT_ADD_ANTIPODAL with -R).                                *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_ZERO_COMPONENT_SUB = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        g IN
        group_carrier (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v)
                        m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         R
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (ec_map g R)
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                 R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\ ring_of_int k A2 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier k /\ ring_of_int k A4 IN ring_carrier k /\
    ring_of_int (k:A ring) A6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
     (ec_map (g:A->A) R)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `ring_of_int k A1:A`;
                   `ring_of_int k A2:A`; `ring_of_int k A3:A`;
                   `ring_of_int k A4:A`; `ring_of_int k A6:A`;
                   `R:(A#A)option`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
   [MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_DECOMPOSITION THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; ALL_TAC] THEN
  SUBGOAL_THEN `?x y. R = SOME(x:A,y:A)`
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
    SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_INJ;
                option_DISTINCT; PAIR_EQ] THEN
    REWRITE_TAC[ec_zero_component] THEN MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_map]) THEN REWRITE_TAC[ec_map] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve] o
    check (fun th -> concl th =
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x,y))`)) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k /\
    (g:A->A)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
    ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ec_centre_value] THEN RING_CARRIER_TAC;
      MATCH_MP_TAC MRB_CENTRE_VALUE_FIXED THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x0 IN m /\
    (ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
      (ring_pow k (ring_sub k x x0) 2) IN m
     ==> ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
          (ring_pow k (ring_sub k (g x) x0) 2) IN m) /\
    (ring_div k (ring_pow k (ring_sub k x x0) 2)
      (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v
     ==> ring_div k (ring_pow k (ring_sub k (g x) x0) 2)
          (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 = g(ring_sub k x x0)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->A`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
                   `ring_sub k x x0:A`; `2`] MRB_HOM_DIV_POW) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `~(x:A = x0) /\
    ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN m` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `g:A->A`; `x:A`; `y:A`]
      EC_INERTIA_LEVEL_BRANCH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `(g:A->A) x`; `(g:A->A) y`; `x:A`; `y:A`]
      EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_sub k x x0) 2 IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_pow k (ring_sub k x x0) 2)
     (ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)) IN v`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `x:A = x0` THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                   RING_MUL_LZERO; RING_INV] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A))
         (ring_pow k (ring_sub k x x0) 2) IN m)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(~(x:A = x0) /\
          ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
           (ring_pow k (ring_sub k x x0) 2) IN m)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A) = ring_0 k` THENL
     [UNDISCH_TAC
       `~(ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A))
           (ring_pow k (ring_sub k x x0) 2) IN m)` THEN
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
                   `ring_pow k (ring_sub k x x0) 2:A`]
      MRB_VAL_DICHOTOMY) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB_EQ_0; RING_SUB; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `(g:A->A) x`; `(g:A->A) y`; `x:A`;
                 `ring_neg k (ring_add k y (ring_add k
                   (ring_mul k (ring_of_int k A1) x)
                   (ring_of_int k A3))):A`]
    EC_ZERO_COMPONENT_ADD_ANTIPODAL) THEN
  REWRITE_TAC[ec_neg] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
  ASM_REWRITE_TAC[ec_neg]);;

(* ------------------------------------------------------------------------- *)
(* E[n] is closed under differences, and the reduction is injective on the   *)
(* n-torsion of E_0 for q not dividing n: R1 - R2 is in E_0 and reduces to   *)
(* O, so it is O or not integral; being n-torsion, it is integral.           *)
(* ------------------------------------------------------------------------- *)

let MRB_TORS_SUB = prove
 (`!f a1 a2 a3 a4 a6 (n:num) P Q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_tors(f,a1,a2,a3,a4,a6) n /\ Q IN ec_tors(f,a1,a2,a3,a4,a6) n
        ==> ec_add(f,a1,a2,a3,a4,a6) P (ec_neg(f,a1,a2,a3,a4,a6) Q) IN
            ec_tors(f,a1,a2,a3,a4,a6) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`] EC_TORS_SUBGROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_tors(f:A ring,a1,a2,a3,a4,a6) n`;
                 `P:(A#A)option`;
                 `group_inv (ec_group(f:A ring,a1,a2,a3,a4,a6)) Q`]
    IN_SUBGROUP_MUL) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_tors(f:A ring,a1,a2,a3,a4,a6) n`;
                 `Q:(A#A)option`] IN_SUBGROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MRB_VREDUCE_TORS_INJ = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n v m R1 R2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\ ~(q divides n) /\
        R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) n /\
        R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) n /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R1 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R2 /\
        ec_vreduce k v m R1 = ec_vreduce k v m R2
        ==> R1 = R2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\ ring_of_int k A2 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier k /\ ring_of_int k A4 IN ring_carrier k /\
    ring_of_int (k:A ring) A6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R1 /\
    ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R2`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_tors; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (NONE:(A#A)option)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `NONE:(A#A)option`; `R2:(A#A)option`]
    EC_ZERO_COMPONENT_SUB) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `R1:(A#A)option`; `R2:(A#A)option`]
    EC_ZERO_COMPONENT_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`; `R1:(A#A)option`;
                 `R2:(A#A)option`] MRB_TORS_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dt") THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R2) /\
    ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
     (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
      USE_THEN "dt" MP_TAC THEN SIMP_TAC[ec_tors; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_vreduce k v m
     (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R2)) = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `R1:(A#A)option`;
                   `ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) R2`]
      EC_ZERO_COMPONENT_REDUCTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `R2:(A#A)option`;
                   `ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) R2`]
      EC_ZERO_COMPONENT_REDUCTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[EC_ADD_NEG; ec_vreduce];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6) R1
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6) R2)`;
                 `ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6) R1
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6) R2)`]
    EC_ZERO_COMPONENT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `R1:(A#A)option`;
                   `R2:(A#A)option`] EC_ADD_NEG_EQ_NONE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `n:num`; `v:A->bool`; `m:A->bool`;
                   `x:A`; `y:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
    REMOVE_THEN "dt" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Inertia fixes the n-torsion of E_0 for q not dividing n (any reduction    *)
(* type).                                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_TORSION_INERTIA = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ~(q divides n) /\
        g IN
        group_carrier (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v)
                        m) /\
        R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
         n /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `R:(A#A)option`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC MRB_VREDUCE_TORS_INJ THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `q:num`; `n:num`; `v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_ZERO_COMPONENT_DECOMPOSITION THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_VREDUCE_INERTIA_ALL THEN
    MAP_EVERY EXISTS_TAC
     [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime, h (g R - R) = g R - R for inertia elements g,  *)
(* h and R in E[n], q not dividing n: g R - R is in E_0 and in E[n].         *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_UNIPOTENT_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n v m g h R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        ~(q divides n) /\
        g IN
        group_carrier (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v)
                        m) /\
        h IN
        group_carrier (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v)
                        m) /\
        R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
         n
        ==> ec_map h
         (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
           (ec_map g R)
           (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             R))
         =
            ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (ec_map g R)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `R:(A#A)option`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `n:num`; `v:A->bool`; `m:A->bool`;
                 `h:A->A`;
                 `ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6) (ec_map g R)
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6) R)`]
    EC_ZERO_COMPONENT_TORSION_INERTIA) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MRB_TORS_SUB THEN
    ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT];
    MATCH_MP_TAC EC_INERTIA_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The reduced centre is a node of the reduced curve; E_0 is closed under    *)
(* addition and the reduction commutes with multiples on E_0.                *)
(* ------------------------------------------------------------------------- *)

let MRB_NODE_POINT = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                               (ring_mul f a1 x0)) a3 = ring_0 f /\
        ring_mul f a1 y0 =
        ring_add f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                     (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))) a4 /\
        ring_sub f
         (ring_add f
           (ring_add f (ring_pow f y0 2) (ring_mul f a1 (ring_mul f x0 y0)))
           (ring_mul f a3 y0))
         (ring_add f
           (ring_add f
             (ring_add f (ring_pow f x0 3) (ring_mul f a2 (ring_pow f x0 2)))
             (ring_mul f a4 x0))
           a6) = ring_0 f
        ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
            ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_points; ec_curve] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ r ==> p /\ ~(p /\ ~(q /\ r))`) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_sub f
       (ring_add f
         (ring_add f (ring_pow f y0 2) (ring_mul f a1 (ring_mul f x0 y0)))
         (ring_mul f a3 y0))
       (ring_add f
         (ring_add f
           (ring_add f (ring_pow f x0 3) (ring_mul f a2 (ring_pow f x0 2)))
           (ring_mul f a4 x0))
         a6) = ring_0 f:A`;
    UNDISCH_TAC
     `ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                             (ring_mul f a1 x0)) a3 = ring_0 f:A`;
    UNDISCH_TAC
     `ring_mul f a1 y0 =
      ring_add f
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                   (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0)))
       (a4:A)`] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let MRB_REDUCED_NODE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 v m x0 y0.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0)
        ==> ec_curve
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (SOME(ring_coset (subring_generated k v) m x0,
                   ring_coset (subring_generated k v) m y0)) /\
            ~ec_points
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (SOME(ring_coset (subring_generated k v) m x0,
                   ring_coset (subring_generated k v) m y0)) /\
            ~(ring_add (quotient_ring (subring_generated k v) m)
               (ec_b2
                 (quotient_ring (subring_generated k v) m,
                  ring_of_int (quotient_ring (subring_generated k v) m) A1,
                  ring_of_int (quotient_ring (subring_generated k v) m) A2,
                  ring_of_int (quotient_ring (subring_generated k v) m) A3,
                  ring_of_int (quotient_ring (subring_generated k v) m) A4,
                  ring_of_int (quotient_ring (subring_generated k v) m) A6))
               (ring_mul (quotient_ring (subring_generated k v) m)
                 (ring_of_num (quotient_ring (subring_generated k v) m) 12)
                 (ring_coset (subring_generated k v) m x0)) =
              ring_0 (quotient_ring (subring_generated k v) m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
    ring_of_int (k:A ring) A6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rint") (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
     (CONJUNCTS_THEN2 (LABEL_TAC "rzero") (LABEL_TAC "req")))))) THEN
  REWRITE_TAC[ZCC_INT_INVARIANTS] THEN
  ABBREV_TAC `kk = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  ABBREV_TAC `rho = ring_coset (subring_generated k v) (m:A->bool)` THEN
  SUBGOAL_THEN
   `ring_add kk
     (ring_add kk (ring_mul kk (ring_of_num kk 2) (rho y0))
                  (ring_mul kk (ring_of_int kk A1) (rho x0)))
     (ring_of_int kk A3) = ring_0 (kk:(A->bool)ring) /\
    ring_mul kk (ring_of_int kk A1) (rho y0) =
    ring_add kk
     (ring_add kk (ring_mul kk (ring_of_num kk 3) (ring_pow kk (rho x0) 2))
       (ring_mul kk (ring_of_num kk 2)
         (ring_mul kk (ring_of_int kk A2) ((rho:A->A->bool) x0))))
     (ring_of_int kk A4)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
      `rho:A->A->bool`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `x0:A`; `y0:A`]
     ZCC_HOM_CRIT) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kk
     (ring_add kk
       (ring_add kk (ring_pow kk ((rho:A->A->bool) y0) 2)
         (ring_mul kk (ring_of_int kk A1) (ring_mul kk (rho x0) (rho y0))))
       (ring_mul kk (ring_of_int kk A3) (rho y0)))
     (ring_add kk
       (ring_add kk
         (ring_add kk (ring_pow kk (rho x0) 3)
           (ring_mul kk (ring_of_int kk A2) (ring_pow kk (rho x0) 2)))
         (ring_mul kk (ring_of_int kk A4) (rho x0)))
       (ring_of_int kk A6)) = ring_0 (kk:(A->bool)ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
      `rho:A->A->bool`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
      `x0:A`; `y0:A`] ZCC_HOM_F) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "rzero" (MP_TAC o SPEC
     `ring_sub k
       (ring_add k
         (ring_add k (ring_pow k y0 2)
           (ring_mul k (ring_of_int k A1) (ring_mul k x0 y0)))
         (ring_mul k (ring_of_int k A3) y0))
       (ring_add k
         (ring_add k
           (ring_add k (ring_pow k x0 3)
             (ring_mul k (ring_of_int k A2) (ring_pow k x0 2)))
           (ring_mul k (ring_of_int k A4) x0))
         (ring_of_int k A6)):A`) THEN
    ANTS_TAC THENL
     [ZCC_VIN_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
                   ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kk:(A->bool)ring`; `ring_of_int kk A1:A->bool`;
                 `ring_of_int kk A2:A->bool`; `ring_of_int kk A3:A->bool`;
                 `ring_of_int kk A4:A->bool`; `ring_of_int kk A6:A->bool`;
                 `(rho:A->A->bool) x0`; `(rho:A->A->bool) y0`]
    MRB_NODE_POINT) THEN
  ASM_SIMP_TAC[RING_OF_INT] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_add kk (ring_of_int kk (ec_b2 (integer_ring,A1,A2,A3,A4,A6)))
     (ring_mul kk (ring_of_num kk 12) ((rho:A->A->bool) x0)) =
    rho (ring_add k (ring_of_int k (ec_b2 (integer_ring,A1,A2,A3,A4,A6)))
          (ring_mul k (ring_of_num k 12) x0))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
                   `rho:A->A->bool`] RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
                   `rho:A->A->bool`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
                   `rho:A->A->bool`] RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED] THEN
    REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_INT; IN_SUBRING_NUM];
    ALL_TAC] THEN
  USE_THEN "rzero" (MP_TAC o SPEC
   `ring_add k (ring_of_int k (ec_b2 (integer_ring,A1,A2,A3,A4,A6)))
     (ring_mul k (ring_of_num k 12) x0):A`) THEN
  ANTS_TAC THENL [ZCC_VIN_TAC; ASM_REWRITE_TAC[]]);;

let MRB_ZC_ADD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R1 R2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R1 /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R2 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R1 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R2
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R1 R2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\ ring_of_int k A2 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier k /\ ring_of_int k A4 IN ring_carrier k /\
    ring_of_int (k:A ring) A6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (NONE:(A#A)option)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `NONE:(A#A)option`; `R2:(A#A)option`]
    EC_ZERO_COMPONENT_SUB) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `R1:(A#A)option`;
                 `ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6) R2`]
    EC_ZERO_COMPONENT_SUB) THEN
  ASM_SIMP_TAC[EC_CURVE_NEG; EC_NEG_NEG]);;

let MRB_VREDUCE_POW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> !j. ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                 (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) R j) /\
                ec_vreduce k v m
                 (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) R j) =
                group_pow
                 (ec_group
                   (quotient_ring (subring_generated k v) m,
                    ring_of_int (quotient_ring (subring_generated k v) m) A1,
                    ring_of_int (quotient_ring (subring_generated k v) m) A2,
                    ring_of_int (quotient_ring (subring_generated k v) m) A3,
                    ring_of_int (quotient_ring (subring_generated k v) m) A4,
                    ring_of_int (quotient_ring (subring_generated k v) m) A6))
                 (ec_vreduce k v m R) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] VME_EC_GROUP) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[ec_zero_component; ec_vreduce]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) R j)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6)`;
                   `R:(A#A)option`; `j:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MRB_ZC_ADD THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `R:(A#A)option`;
                 `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int (k:A ring) A6)) R j`]
    EC_ZERO_COMPONENT_REDUCTION) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime the n-torsion of E_0 has at most n points for   *)
(* q not dividing n: the reduction embeds it into the n-torsion of the       *)
(* nodal group (EC_NODE_TORSION_CARD_LE).                                    *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_TORSION_CARD_LE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        ~(n = 0) /\ ~(q divides n)
        ==> FINITE {R | R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
         n /\
                        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
            CARD {R | R IN
            ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
             n /\
                      ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRB_REDUCED_NODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`;
    `ring_coset (subring_generated k v) m (x0:A)`;
    `ring_coset (subring_generated k v) m (y0:A)`; `n:num`]
    EC_NODE_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  ABBREV_TAC
   `t = {R | R IN
             group_carrier
              (ec_group
                (quotient_ring (subring_generated k v) m,
                 ring_of_int (quotient_ring (subring_generated k v) m) A1,
                 ring_of_int (quotient_ring (subring_generated k v) m) A2,
                 ring_of_int (quotient_ring (subring_generated k v) m) A3,
                 ring_of_int (quotient_ring (subring_generated k v) m) A4,
                 ring_of_int (quotient_ring (subring_generated k v) m) A6)) /\
             group_pow
              (ec_group
                (quotient_ring (subring_generated k v) m,
                 ring_of_int (quotient_ring (subring_generated k v) m) A1,
                 ring_of_int (quotient_ring (subring_generated k v) m) A2,
                 ring_of_int (quotient_ring (subring_generated k v) m) A3,
                 ring_of_int (quotient_ring (subring_generated k v) m) A4,
                 ring_of_int (quotient_ring (subring_generated k v)
                                (m:A->bool)) A6))
              R n = NONE}` THEN
  ABBREV_TAC
   `s = {R | R IN
             ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) n /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}` THEN
  SUBGOAL_THEN `IMAGE (ec_vreduce (k:A ring) v m) s SUBSET t`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R /\
      group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) R n = NONE`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`quotient_ring (subring_generated k v) (m:A->bool)`;
        `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
        `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
        `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
        `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
        `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`]
        EC_GROUP) THEN
      ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                     `R:(A#A)option`; `R:(A#A)option`]
        EC_ZERO_COMPONENT_REDUCTION) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                     `R:(A#A)option`] MRB_VREDUCE_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[ec_vreduce] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN s /\ y IN s /\ ec_vreduce (k:A ring) v m x = ec_vreduce k v m y
          ==> x = y`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MRB_VREDUCE_TORS_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `q:num`; `n:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:(A#A)option->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_vreduce (k:A ring) v m`; `s:(A#A)option->bool`]
      FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_vreduce (k:A ring) v m`; `s:(A#A)option->bool`]
    CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC LE_TRANS `CARD(t:((A->bool)#(A->bool))option->bool)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q, some l-torsion point is outside E_0 (l <>    *)
(* q): E[l] has l^2 points (EC_TORSION_CARD), E_0[l] at most l.              *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_NOT_ZERO_COMPONENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\ ~(l = q)
        ==> ?R. R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
         l /\
                ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0) /\ 2 <= l /\ ~(q divides l)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_GE_2; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!P Q. ~(!R:(A#A)option. P R ==> Q R) ==> ?R. P R /\ ~Q R`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `{R | R IN
         ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) l /\
         ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) l`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
    EC_ZERO_COMPONENT_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `l:num`] EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[GSYM ec_tors]) THEN
  REWRITE_TAC[EXP_2; NOT_LE] THEN
  MATCH_MP_TAC(ARITH_RULE `2 <= l /\ 2 * l <= l * l ==> l < l * l`) THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* Torsion near the node, and E[l] unramified when l divides                 *)
(* v_q(Delta).                                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A real valuation w attached to a place (v,m) of Q-bar over q: additive on *)
(* products, nonnegative exactly on v, positive exactly on m, w(q) = 1; then *)
(* its values on powers and quotients and the membership of quotients in v   *)
(* and in m.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MRE_VAL = prove
 (`!(k:A ring) q v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q
        ==> ?w:A->real.
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                    ~(x = ring_0 k) /\ ~(y = ring_0 k)
                    ==> w(ring_mul k x y) = w x + w y) /\
             (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                  ==> (x IN v <=> &0 <= w x)) /\
             (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                  ==> (x IN m <=> &0 < w x)) /\
             w(ring_of_num k q) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    ALGEBRAIC_VALUATION_SUBRING_RANK_ONE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "inv")
    (CONJUNCTS_THEN2 (LABEL_TAC "q") (K ALL_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k x IN ring_carrier k /\ ~(ring_inv k (x:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real)(ring_inv k x) = --(w x)` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_inv k x:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

let MRE_VAL_RULES = prove
 (`!(k:A ring) v m (w:A->real).
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x))
        ==> (!x n. x IN ring_carrier k /\ ~(x = ring_0 k)
                   ==> w(ring_pow k x n) = &n * w x) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = ring_0 k) /\ ~(y = ring_0 k)
                   ==> w(ring_div k x y) = w x - w y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = ring_0 k) /\ ~(y = ring_0 k)
                   ==> (ring_div k x y IN v <=> w y <= w x)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = ring_0 k) /\ ~(y = ring_0 k)
                   ==> (ring_div k x y IN m <=> w y < w x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "m")))) THEN
  SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> (w:A->real)(ring_inv k x) = --(w x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_inv k x:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN ring_carrier k /\ ~(x = ring_0 k)
          ==> (w:A->real)(ring_pow k x n) = &n * w x`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; REAL_MUL_LZERO] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_pow k x n:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
          ~(x = ring_0 k) /\ ~(y = ring_0 k)
          ==> ring_div k x y IN ring_carrier k /\
              ~(ring_div k x y = ring_0 k) /\
              (w:A->real)(ring_div k x y) = w x - w y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv k y IN ring_carrier k /\ ~(ring_inv k (y:A) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_inv k y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group of the integral model, and E_0 is closed under negation,        *)
(* addition and multiples; a multiple n R of an l-torsion point with n prime *)
(* to l is in E_0 only if R is.                                              *)
(* ------------------------------------------------------------------------- *)

let MRE_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)
        ==> ring_of_int k A1 IN ring_carrier k /\
            ring_of_int k A2 IN ring_carrier k /\
            ring_of_int k A3 IN ring_carrier k /\
            ring_of_int k A4 IN ring_carrier k /\
            ring_of_int k A6 IN ring_carrier k /\
            ~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) = ring_0 k) /\
            group_carrier
             (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)) =
            ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) /\
            group_id
             (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)) = NONE /\
            group_inv
             (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)) =
            ec_neg(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) /\
            group_mul
             (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)) =
            ec_add(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_INT; EC_GROUP_CURVE]);;

let MRE_ZERO_COMPONENT_ADD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R1 R2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R1 /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R2 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R1 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R2
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R2) /\
            ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R1 R2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `NONE:(A#A)option`; `R2:(A#A)option`]
      EC_ZERO_COMPONENT_SUB) THEN
    ASM_REWRITE_TAC[ec_curve; ec_add] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ec_zero_component];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `R2:(A#A)option`] EC_NEG_NEG) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_CURVE_NEG THEN
  ASM_REWRITE_TAC[RING_OF_INT]);;

let MRE_ZERO_COMPONENT_POW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (group_pow
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
               R n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ec_zero_component] THEN
  REWRITE_TAC[GSYM ec_zero_component] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `R:(A#A)option`;
                 `group_pow
                   (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) R n`]
    MRE_ZERO_COMPONENT_ADD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) R n IN
      group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN];
    SIMP_TAC[]]);;

let MRE_ZERO_COMPONENT_COPRIME = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m l n R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) l /\
        coprime(n,l) /\ ~(l = 1) /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           R n)
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(R:(A#A)option) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `l:num`] COPRIME_BEZOUT_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_TAC `b:num`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `group_pow
                   (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) R n`;
                 `a:num`] MRE_ZERO_COMPONENT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) R n IN
      group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6))`
    MP_TAC THENL [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)) NONE c = NONE`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ec_add]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_MUL; GROUP_POW_1] THEN
  ASM_REWRITE_TAC[ec_add]);;

(* ------------------------------------------------------------------------- *)
(* Standard facts at a critical centre; E_0 is the set of points not         *)
(* congruent to the centre; the multiples t R, 0 < t < l, of an l-torsion    *)
(* point outside E_0 are shallow points near the node.                       *)
(* ------------------------------------------------------------------------- *)

let MRE_SETUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0)
        ==> field k /\ valuation_subring k v /\
            maximal_ideal (subring_generated k v) m /\
            (!n. ring_of_int k n IN m <=> &q divides n) /\
            v subring_of k /\ m SUBSET v /\ v SUBSET ring_carrier k /\
            ring_0 k IN m /\ x0 IN v /\ y0 IN v /\
            x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
            ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k /\
            ~(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) = ring_0 k) /\
            ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ec_critical_centre]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ (y0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[ec_centre_value] THEN RING_CARRIER_TAC);;

let MRE_TORSION_SHALLOW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l R t.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime l /\ ~(l = 2) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) l /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R /\
        0 < t /\ t < l
        ==> ?x y. group_pow
                   (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) R t = SOME(x,y) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (SOME(x,y)) /\
                  ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) /\
                  ring_sub k x x0 IN m /\ ~(x = x0) /\
                  &0 < w(ring_sub k x x0) /\
                  &2 * w(ring_sub k x x0) <
                  w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 1) /\ 3 <= l` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(l = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM] o
    check (fun th -> can (term_match []
      `(R:(A#A)option) IN ec_tors (E:A ring#A#A#A#A#A) (l:num)`)
      (concl th))) THEN
  ABBREV_TAC
   `P = group_pow
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,
                   ring_of_int (k:A ring) A6)) R t` THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(P:(A#A)option) IN
      group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6))`
    MP_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN];
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P:(A#A)option)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (R:(A#A)option)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MRE_ZERO_COMPONENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `l:num`; `t:num`] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_LT];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P:(A#A)option)` THEN
  UNDISCH_TAC
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) P` THEN
  UNDISCH_TAC
   `group_pow
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,
               ring_of_int k A3,ring_of_int k A4,
               ring_of_int (k:A ring) A6)) R t = P` THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_div k (ring_pow k (ring_sub k x x0) 2)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (R:(A#A)option)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MRE_ZERO_COMPONENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `l:num`; `t * 2`] THEN
    ASM_SIMP_TAC[COPRIME_LMUL; PRIME_COPRIME_LT; ARITH_RULE `0 < 2`;
                 ARITH_RULE `3 <= l ==> 2 < l`] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; IN] THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`] GROUP_POW_2) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_ADD_ANTIPODAL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = x0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_div k (ring_pow k (ring_sub k x0 x0) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (K ALL_TAC)))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "m" (MP_TAC o SPEC `ring_sub k x x0:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_div k (ring_pow k (ring_sub k x x0) 2)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))` THEN
  REMOVE_THEN "divv" (MP_TAC o SPECL
   [`ring_pow k (ring_sub k x x0) 2:A`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* One step of the induction on multiples: for shallow P1, P2 near the node  *)
(* whose sum P3 is shallow and outside E_0, the level of P3 and its branch   *)
(* relative to P1, in terms of the valuation w.                              *)
(* ------------------------------------------------------------------------- *)

let MRE_CURVE_CARRIER = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x y.
        ec_curve (f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> x IN ring_carrier f /\ y IN ring_carrier f`,
  SIMP_TAC[ec_curve]);;

let MRE_M_TRANS = prove
 (`!(k:A ring) v m a b c.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> (ring_sub k a b IN m <=> ring_sub k b a IN m) /\
            (ring_sub k a b IN m /\ ring_sub k b c IN m
             ==> ring_sub k a c IN m) /\
            (ring_sub k c a IN m /\ ring_sub k c b IN m
             ==> ring_sub k b a IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] RING_NEG_SUB);
      MP_TAC(ISPECL [`k:A ring`; `b:A`; `a:A`] RING_NEG_SUB)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k a c = ring_add k (ring_sub k a b) (ring_sub k b (c:A))`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ASM_SIMP_TAC[]];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k b a = ring_sub k (ring_sub k c a) (ring_sub k c (b:A))`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ASM_SIMP_TAC[]]]);;

let MRE_REG_EQ = prove
 (`!a b c N S P Q.
        &2 * c < N
        ==> Q /\
            (&2 * (a + b) < N ==> a + b <= c /\ ~(a + b < c) /\ S) /\
            (&2 * (a + b) <= N /\ ~(&2 * (a + b) < N) ==> N <= &2 * c) /\
            (N < &2 * (a + b)
             ==> N <= c + a + b /\ ~(N < c + a + b) /\ P /\ ~S)
            ==> c = a + b /\ S \/ c = N - (a + b) /\ ~S`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC
   [`&2 * (a + b) < N`; `N < &2 * (a + b)`; `S:bool`; `P:bool`; `Q:bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The simplifications that turn valuation conditions into conditions on w. *)

let MRE_W_SIMPS =
  [RING_POW; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];;

let MRE_STEP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) x1 y1 x2 y2 x3 y3.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ~(x1 = x0) /\
        &2 * w(ring_sub k x1 x0) <
        w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
        ring_sub k x2 x0 IN m /\ ~(x2 = x0) /\
        &2 * w(ring_sub k x2 x0) <
        w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
        ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
         (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3) /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x3,y3)) /\
        ~(x3 = x0) /\
        &2 * w(ring_sub k x3 x0) <
        w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
        ==> (ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                        (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
             IN m
             ==> w(ring_sub k x3 x0) =
                 w(ring_sub k x1 x0) + w(ring_sub k x2 x0) /\
                 ring_sub k
                  (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
                  (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m \/
                 w(ring_sub k x3 x0) =
                 w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) -
                 (w(ring_sub k x1 x0) + w(ring_sub k x2 x0)) /\
                 ~(ring_sub k
                    (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
                    (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
                   IN m)) /\
            (~(ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m)
             ==> w(ring_sub k x2 x0) < w(ring_sub k x1 x0) /\
                 w(ring_sub k x3 x0) =
                 w(ring_sub k x1 x0) - w(ring_sub k x2 x0) /\
                 ring_sub k
                  (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
                  (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m \/
                 w(ring_sub k x1 x0) < w(ring_sub k x2 x0) /\
                 w(ring_sub k x3 x0) =
                 w(ring_sub k x2 x0) - w(ring_sub k x1 x0) /\
                 ~(ring_sub k
                    (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
                    (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN m))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (LABEL_TAC "div") (CONJUNCTS_THEN2 (LABEL_TAC "divv")
    (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x3,y3))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `ec_add E P Q = SOME(x3:A,y3:A)`) (concl th))) THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x1:A,y1:A)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x2:A,y2:A)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x3:A,y3:A)`)) THEN
  SUBGOAL_THEN
   `ring_sub k x1 x0 IN ring_carrier k /\ ~(ring_sub k x1 x0 = ring_0 k) /\
    ring_sub k x2 x0 IN ring_carrier k /\ ~(ring_sub k x2 x0 = ring_0 k) /\
    ring_sub k x3 x0 IN ring_carrier k /\
    ~(ring_sub k x3 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (w:A->real)(ring_sub k x1 x0) /\ &0 < w(ring_sub k x2 x0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    (USE_THEN "m" (fun th -> W(fun (_,gl) ->
      MP_TAC(SPEC (rand(rand gl)) th))) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
     ASM_REWRITE_TAC[]);
    REMOVE_THEN "m" (K ALL_TAC) THEN REMOVE_THEN "v" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x1:A`; `y1:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_SIMP_TAC MRE_W_SIMPS THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x2:A`; `y2:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_SIMP_TAC MRE_W_SIMPS THEN STRIP_TAC THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
                 (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN
      (m:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC
       `ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                 (ring_div k (ring_sub k y1 y0) (ring_sub k (x1:A) x0))` o
       el 2 o CONJUNCTS) THEN
      ASM_SIMP_TAC[RING_NEG_SUB; RING_DIV; RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_LEVEL_ADD_BRANCH_EQ) THEN
    ASM_SIMP_TAC(MRE_W_SIMPS @ [option_INJ; PAIR_EQ]) THEN
    REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    ASM_SIMP_TAC MRE_W_SIMPS THEN
    MATCH_MP_TAC MRE_REG_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0) IN ring_carrier k /\
    ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0) IN ring_carrier k /\
    ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0) IN
    ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
               (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN v /\
    ~(ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
                 (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) IN m) /\
    ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
               (ring_div k (ring_sub k y1 y0) (ring_sub k (x1:A) x0)) IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
      `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`;
      `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`] MRE_M_TRANS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (REAL_ARITH `(w:A->real)(ring_sub k x1 x0) = w(ring_sub k x2 x0) \/
                w(ring_sub k x2 x0) < w(ring_sub k x1 x0) \/
                w(ring_sub k x1 x0) < w(ring_sub k x2 x0)`) THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_ZERO_COMPONENT_ADD_BRANCH_NE) THEN
    ASM_SIMP_TAC(MRE_W_SIMPS @ [REAL_LE_REFL; REAL_LT_REFL]);
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_LEVEL_ADD_BRANCH_NE) THEN
    ASM_SIMP_TAC(MRE_W_SIMPS @ [option_INJ; PAIR_EQ]) THEN
    REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    ASM_SIMP_TAC MRE_W_SIMPS THEN
    MATCH_MP_TAC(TAUT `(a /\ b ==> c) ==> a /\ b /\ d ==> c`) THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
       (SOME(x2,y2)) (SOME(x1,y1)) = SOME(x3,y3)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `SOME(x2:A,y2:A)`;
                     `SOME(x1:A,y1:A)`] EC_ADD_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x2:A`; `y2:A`; `x1:A`; `y1:A`]
      EC_LEVEL_ADD_BRANCH_NE) THEN
    ASM_SIMP_TAC(MRE_W_SIMPS @ [option_INJ; PAIR_EQ]) THEN
    REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    ASM_SIMP_TAC MRE_W_SIMPS THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(ring_sub k (ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0))
         (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) IN (m:A->bool))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
        `ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0):A`;
        `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`;
        `ring_div k (ring_sub k y3 y0) (ring_sub k x3 x0):A`]
        MRE_M_TRANS) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The branch of -P, and the induction on the multiples t R of an l-torsion  *)
(* point outside E_0: with Z_t = X_t on the branch of R and Z_t = F0 / X_t   *)
(* on the other one, w(Z_t) = t w(X) - e w(F0); at t = l - 1 this gives j    *)
(* with 1 <= j, 2 j < l and l w(X) = j w(F0).                                *)
(* ------------------------------------------------------------------------- *)

let MRE_NEG_SLOPE = prove
 (`!(k:A ring) a1 a3 x0 y0 x y.
        field k /\ a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = x0) /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k a1 x0)) a3 = ring_0 k
        ==> ring_sub k
             (ring_div k
               (ring_sub k
                 (ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x) a3)))
                 y0)
               (ring_sub k x x0))
             (ring_div k (ring_sub k y y0) (ring_sub k x x0)) =
            ring_neg k
             (ring_add k
               (ring_mul k (ring_of_num k 2)
                 (ring_div k (ring_sub k y y0) (ring_sub k x x0)))
               a1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x x0:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x x0:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_div] THEN
  SPEC_TAC(`ring_inv k (ring_sub k x x0):A`,`u:A`) THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ring_mul k (ring_sub k x x0) u = ring_1 (k:A ring)` THEN
  UNDISCH_TAC
   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                           (ring_mul k a1 x0)) a3 = ring_0 (k:A ring)` THEN
  ZCC_PURE_RING_TAC);;

let MRE_BETA_ID = prove
 (`!(k:A ring) a1 a2 x0 s.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        x0 IN ring_carrier k /\ s IN ring_carrier k
        ==> ring_add k (ring_add k (ring_pow k a1 2)
                                   (ring_mul k (ring_of_num k 4) a2))
                       (ring_mul k (ring_of_num k 12) x0) =
            ring_sub k
             (ring_mul k (ring_add k (ring_mul k (ring_of_num k 2) s) a1)
                         (ring_add k (ring_mul k (ring_of_num k 2) s) a1))
             (ring_mul k (ring_of_num k 4)
               (ring_sub k (ring_add k (ring_pow k s 2) (ring_mul k a1 s))
                 (ring_add k a2 (ring_mul k (ring_of_num k 3) x0))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let MRE_NEG_BRANCH = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x x0) 2) IN m
        ==> ~(ring_sub k
               (ring_div k
                 (ring_sub k
                   (ring_neg k
                     (ring_add k y
                       (ring_add k (ring_mul k (ring_of_int k A1) x)
                                   (ring_of_int k A3))))
                   y0)
                 (ring_sub k x x0))
               (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_critical_centre] o
   check (fun th -> can (term_match [] `ec_critical_centre (k:A ring)
     (v,m) (A1,A2,A3,A4,A6) (x0,y0)`) (concl th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A3:A`;
                 `x0:A`; `y0:A`; `x:A`; `y:A`] MRE_NEG_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `s = ring_div k (ring_sub k y y0) (ring_sub k x (x0:A))` THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_DIV; RING_SUB]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_of_num k 2) s) (ring_of_int k A1) IN
    (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
      `ring_add k (ring_mul k (ring_of_num k 2) s) (ring_of_int k A1):A`]
      RING_NEG_NEG) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_OF_INT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                 (ring_mul k (ring_of_num k 12) x0) IN (m:A->bool))` THEN
  REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL ZCC_INT_INVARIANTS)); ec_b2] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `x0:A`; `s:A`] MRE_BETA_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
    `!x y. x IN (m:A->bool) /\ y IN m ==> ring_sub k x y IN m`)
    (concl th))) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
     `!x y. x IN (m:A->bool) /\ y IN v ==> ring_mul k x y IN m`)
     (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
     `!x y. x IN (v:A->bool) /\ y IN m ==> ring_mul k x y IN m`)
     (concl th))) THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM]]);;

let MRE_LEVEL_BOUND = prove
 (`!a N l j. &0 < a /\ &2 * a < N /\ &1 <= j /\ l * a = j * N
             ==> &2 * j < l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&2 * j) * a < l * a` MP_TAC THENL
   [SUBGOAL_THEN `j * (&2 * a) < j * N` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LT_RMUL_EQ]]);;

let MRE_TORSION_W = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime l /\ ~(l = 2) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                      l /\ ring_sub k x x0 IN m
        ==> ~(x = x0) /\ &0 < w(ring_sub k x x0) /\
            &2 * w(ring_sub k x x0) <
            w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
            ?j. 1 <= j /\ 2 * j < l /\
                &l * w(ring_sub k x x0) =
                &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM] o
    check (fun th -> can (term_match []
      `SOME(x:A,y:A) IN ec_tors (E:A ring#A#A#A#A#A) (l:num)`)
      (concl th))) THEN
  SUBGOAL_THEN `~(l = 1) /\ 3 <= l` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(l = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. 0 < t /\ t < l
        ==> ?x' y'. group_pow
                     (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) (SOME(x,y)) t =
                    SOME(x',y') /\
                    ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) (SOME(x',y')) /\
                    ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                      (SOME(x',y')) /\
                    ring_sub k x' x0 IN m /\ ~(x' = x0) /\
                    &0 < w(ring_sub k x' x0) /\
                    &2 * w(ring_sub k x' x0) <
                    (w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  (LABEL_TAC "sh") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MRE_TORSION_SHALLOW THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `l:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x,y)) /\
    SOME(x,y) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
  USE_THEN "sh" (MP_TAC o SPEC `1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)`;
                 `SOME(x:A,y:A)`] GROUP_POW_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t. 1 <= t /\ t < l
        ==> ?x' y' e.
              group_pow
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)) (SOME(x,y)) t = SOME(x',y') /\
              (if ring_sub k
                   (ring_div k (ring_sub k y' y0) (ring_sub k x' x0))
                   (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN m
               then w(ring_sub k x' x0)
               else w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) -
                    w(ring_sub k x' x0)) =
              &t * (w:A->real)(ring_sub k x x0) -
              &e * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  (LABEL_TAC "ind") THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ARITH_RULE `~(1 <= 0)`]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    ASM_CASES_TAC `t = 0` THENL
     [MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `0`] THEN
      ASM_REWRITE_TAC[group_pow; ec_add] THEN
      SUBGOAL_THEN
       `ring_div k (ring_sub k y y0) (ring_sub k x x0) IN
        ring_carrier (k:A ring)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; ARITH_RULE `SUC 0 = 1`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (term_match [] `1 <= t /\ t < l`) (lhand(concl th)))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN UNDISCH_TAC `~(t = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
      (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "ih"))))) THEN
    USE_THEN "sh" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN UNDISCH_TAC `~(t = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]) THEN
    USE_THEN "sh" (MP_TAC o SPEC `SUC t`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
       (SOME(x,y)) (SOME(x2,y2)) = SOME(x3,y3)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (term_match [] `group_pow G P (SUC t) = SOME(x3:A,y3:A)`)
        (concl th))) THEN
      ASM_REWRITE_TAC[group_pow];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `w:A->real`; `x:A`; `y:A`; `x2:A`; `y2:A`;
                   `x3:A`; `y3:A`] MRE_STEP) THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "ih" MP_TAC THEN
    ASM_CASES_TAC
     `ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                 (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN
      (m:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `SUC e`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`]] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ind" (MP_TAC o SPEC `l - 1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
    (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN
   `ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x,y)) =
    SOME(x2,y2)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `group_pow G P (l - 1) = SOME(x2:A,y2:A)`)
      (concl th))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `group_inv G = ec_neg (E:A ring#A#A#A#A#A)`)
      (concl th))) THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`;
                   `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) (SOME(x,y)) (l - 1)`]
      GROUP_RINV_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`; `l - 1`; `1`] GROUP_POW_ADD) THEN
    ASM_SIMP_TAC[GROUP_POW_1; ARITH_RULE `3 <= l ==> l - 1 + 1 = l`];
    ALL_TAC] THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] MRE_NEG_BRANCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
      MRE_VAL_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "divm")))) THEN
    SUBGOAL_THEN
     `ring_sub k x x0 IN ring_carrier k /\
      ~(ring_sub k x x0 = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
    REMOVE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `3 <= l ==> 1 <= l`] THEN
  DISCH_TAC THEN EXISTS_TAC `e + 1` THEN
  SUBGOAL_THEN
   `&l * (w:A->real)(ring_sub k x x0) =
    &(e + 1) * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `1 <= e + 1`]] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC MRE_LEVEL_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`(w:A->real)(ring_sub k x x0)`;
    `(w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= e + 1`]);;

(* ------------------------------------------------------------------------- *)
(* The target EC_MULT_TORSION_LEVEL.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_MULT_TORSION_LEVEL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 l x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        prime l /\ ~(l = 2) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                      l /\ ring_sub k x x0 IN m
        ==> ~(x = x0) /\
            ring_div k (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
             (ring_pow k (ring_sub k x x0) 2)
            IN m /\
            ?j. 1 <= j /\ 2 * j < l /\
                ring_div k (ring_pow k (ring_sub k x x0) l)
                           (ring_pow k
                             (ring_of_int k
                               (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                             j) IN v /\
                ~(ring_div k (ring_pow k (ring_sub k x x0) l)
                             (ring_pow k
                               (ring_of_int k
                                 (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                               j) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `l:num`; `x:A`; `y:A`] MRE_TORSION_W) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D"))) o last o CONJUNCTS) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) u = &0` ASSUME_TAC THENL
   [USE_THEN "v" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "m" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN ring_carrier k /\
    ~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) = ring_0 k) /\
    (w:A->real)(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
    w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
    USE_THEN "D" SUBST1_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`; `u:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REMOVE_THEN "D" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (LABEL_TAC "divm")))) THEN
  REMOVE_THEN "v" (K ALL_TAC) THEN REMOVE_THEN "m" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> can (term_match []
      `SOME(x:A,y:A) IN ec_tors (E:A ring#A#A#A#A#A) (l:num)`)
      (concl th))) THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(j = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `1 <= j` THEN UNDISCH_TAC `2 * j < l` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The valuation of a nonzero integer is its q-adic index; the target        *)
(* EC_INERTIA_TORSION_FIXED_OF_DVD: if l divides v_q(Delta), then X = q^n u  *)
(* with u a unit, so g x - x is X times an element of m, while integrality   *)
(* of g R - R would make (g x - x) / (g x - x0) a unit.                      *)
(* ------------------------------------------------------------------------- *)

let MRE_VAL_INT = prove
 (`!(k:A ring) v m q (w:A->real) z.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime q /\ (!n. ring_of_int k n IN m <=> &q divides n) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        w(ring_of_num k q) = &1 /\ ~(z = &0)
        ==> ~(ring_of_int k z = ring_0 k) /\
            w(ring_of_int k z) = &(index q (num_of_int(abs z)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "int")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "v")
   (CONJUNCTS_THEN2 (LABEL_TAC "m") STRIP_ASSUME_TAC)))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pow" o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
  SUBGOAL_THEN
   `!c. ~(&q divides c)
        ==> ring_of_int k c IN ring_carrier k /\
            ~(ring_of_int k c = ring_0 k) /\
            (w:A->real)(ring_of_int k c) = &0`
  (LABEL_TAC "unit") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_of_int k c IN (v:A->bool) /\ ~(ring_of_int k c IN m)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_int k c = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
      DISCH_TAC THEN UNDISCH_TAC `~((&q:int) divides c)` THEN
      ASM_REWRITE_TAC[INT_DIVIDES_0];
      ASM_REWRITE_TAC[RING_OF_INT]] THEN
    USE_THEN "v" (MP_TAC o SPEC `ring_of_int k c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
    USE_THEN "m" (MP_TAC o SPEC `ring_of_int k c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`num_of_int(abs z)`; `q:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `&(num_of_int(abs z)) = abs(z:int)` ASSUME_TAC THENL
   [SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(num_of_int(abs z) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&(num_of_int(abs z)) = abs(z:int)` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(z:int = &0)` THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC] THEN
  ABBREV_TAC `e = index q (num_of_int(abs z))` THEN
  SUBGOAL_THEN
   `?c. z = c * &(q EXP e) /\ ~((&q:int) divides c)`
  (X_CHOOSE_THEN `c:int` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
   [UNDISCH_TAC `&(num_of_int(abs z)) = abs(z:int)` THEN
    UNDISCH_TAC `q EXP e * d = num_of_int(abs z)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
    DISJ_CASES_TAC(INT_ARITH `abs(z:int) = z \/ abs z = --z`) THENL
     [EXISTS_TAC `&d:int` THEN
      ASM_REWRITE_TAC[GSYM num_divides] THEN
      UNDISCH_TAC `&(q EXP e) * &d = abs(z:int)` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      EXISTS_TAC `--(&d):int` THEN
      ASM_REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
      UNDISCH_TAC `&(q EXP e) * &d = abs(z:int)` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "unit" (MP_TAC o SPEC `c:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k q IN ring_carrier k /\
    ~(ring_of_num k q = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM; RING_OF_NUM_EXP] THEN
  USE_THEN "mul" (MP_TAC o SPECL
   [`ring_of_int k c:A`; `ring_pow k (ring_of_num k q) e:A`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pow" (MP_TAC o SPECL [`ring_of_num k q:A`; `e:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let EC_INERTIA_TORSION_FIXED_OF_DVD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\ ~(l = 2) /\ ~(l = q) /\
        l divides index q
         (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))) /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v)
                             m) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
              l /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `g:A->A`)))))))))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM] o
    check (fun th -> can (term_match []
      `(R:(A#A)option) IN ec_tors (E:A ring#A#A#A#A#A) (l:num)`)
      (concl th))) THEN
  SUBGOAL_THEN `?x y. R = SOME(x:A,y:A)`
  (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (R:(A#A)option)` THEN
    SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_zero_component] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `l:num`; `x:A`; `y:A`] MRE_TORSION_W) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D"))) o last o CONJUNCTS) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) u = &0` ASSUME_TAC THENL
   [USE_THEN "v" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "m" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A->real)(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
    w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  ASSUME_TAC THENL
   [USE_THEN "D" SUBST1_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`; `u:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REMOVE_THEN "D" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `w:A->real`;
                 `ec_disc(integer_ring,A1,A2,A3,A4,A6)`] MRE_VAL_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `n0:num` o REWRITE_RULE[divides] o
    check (fun th -> can (term_match [] `(l:num) divides n`) (concl th))) THEN
  SUBGOAL_THEN `(w:A->real)(ring_sub k x x0) = &(j * n0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&l * (w:A->real)(ring_sub k x x0) = &l * &(j * n0)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_MUL] THEN AP_TERM_TAC THEN
      REWRITE_TAC[MULT_AC];
      ASM_SIMP_TAC[REAL_EQ_MUL_LCANCEL; REAL_OF_NUM_EQ; PRIME_IMP_NZ]];
    ALL_TAC] THEN
  ABBREV_TAC `nn = (j:num) * n0` THEN
  ABBREV_TAC `Q = ring_pow k (ring_of_num k q) nn:A` THEN
  SUBGOAL_THEN
   `ring_of_num k q IN ring_carrier k /\
    ~(ring_of_num k q = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (LABEL_TAC "div") (CONJUNCTS_THEN2 (LABEL_TAC "divv")
    (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN
   `(Q:A) IN ring_carrier k /\ ~(Q = ring_0 k) /\ (w:A->real) Q = &nn`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k x x0) Q IN ring_carrier k /\
    ~(ring_div k (ring_sub k x x0) (Q:A) = ring_0 k) /\
    ring_mul k Q (ring_div k (ring_sub k x x0) Q) = ring_sub k x x0 /\
    (w:A->real)(ring_div k (ring_sub k x x0) Q) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_DIV_LMUL; RING_DIV] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ring_div; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; RING_INV; FIELD_INV_EQ_0];
      USE_THEN "div" (MP_TAC o SPECL [`ring_sub k x x0:A`; `Q:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k x x0) Q IN v /\
    ~(ring_div k (ring_sub k x x0) (Q:A) IN m)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "v" (MP_TAC o SPEC `ring_div k (ring_sub k x x0) (Q:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "m" (MP_TAC o SPEC `ring_div k (ring_sub k x x0) (Q:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QGD_INERTIA_GALOIS) THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gv")) THEN
  SUBGOAL_THEN `(g:A->A) Q = Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->A) x IN ring_carrier k /\ g y IN ring_carrier k /\
    g(ring_div k (ring_sub k x x0) Q) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x0 =
    ring_mul k Q (g(ring_div k (ring_sub k x x0) Q))`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM `g:A->A` (ASSUME
     `ring_mul k Q (ring_div k (ring_sub k x x0) Q) =
      ring_sub k x (x0:A)`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`);
      MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(k,k) (g:A->A)`)] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x =
    ring_mul k Q (ring_sub k (g(ring_div k (ring_sub k x x0) Q))
                             (ring_div k (ring_sub k x x0) Q))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub k ((g:A->A) x) x0 =
      ring_mul k Q (g(ring_div k (ring_sub k x x0) Q))` THEN
    UNDISCH_TAC
     `ring_mul k Q (ring_div k (ring_sub k x x0) Q) = ring_sub k x (x0:A)` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
              (ring_div k (ring_sub k x x0) Q) IN m`
  ASSUME_TAC THENL
   [USE_THEN "gv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_sub k ((g:A->A) x) x0 =
    ring_mul k Q (g(ring_div k (ring_sub k x x0) Q))` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [USE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `g:A->A`; `x:A`; `y:A`] EC_INERTIA_LEVEL_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x0 IN ring_carrier k /\
    ~(ring_sub k ((g:A->A) x) x0 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_div k (ring_sub k ((g:A->A) x) x0) (ring_sub k x x0) IN m)` THEN
    ASM_REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A->real)(ring_sub k ((g:A->A) x) x0) = w(ring_sub k x x0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_div k (ring_sub k ((g:A->A) x) x0) (ring_sub k x x0) IN v` THEN
    UNDISCH_TAC
     `~(ring_div k (ring_sub k ((g:A->A) x) x0) (ring_sub k x x0) IN m)` THEN
    USE_THEN "divv" (MP_TAC o SPECL
     [`ring_sub k ((g:A->A) x) x0`; `ring_sub k x (x0:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "divm" (MP_TAC o SPECL
     [`ring_sub k ((g:A->A) x) x0`; `ring_sub k x (x0:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x0 IN m /\
    ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k ((g:A->A) x) x0) 2) IN m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "m" (MP_TAC o SPEC `ring_sub k ((g:A->A) x) x0`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBST1_TAC(ASSUME
       `(w:A->real)(ring_sub k ((g:A->A) x) x0) = w(ring_sub k x x0)`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "divm" (MP_TAC o SPECL
       [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
        `ring_pow k (ring_sub k ((g:A->A) x) x0) 2`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "pow" (MP_TAC o SPECL
       [`ring_sub k ((g:A->A) x) x0`; `2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBST1_TAC(ASSUME
       `(w:A->real)(ring_sub k ((g:A->A) x) x0) = w(ring_sub k x x0)`) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num`; `SOME(x:A,y:A)`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME((g:A->A) x,g y))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> can (term_match []
      `SOME((g:A->A) x,g y) IN ec_tors (E:A ring#A#A#A#A#A) (l:num)`)
      (concl th))) THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `(g:A->A) x`; `(g:A->A) y`; `x:A`; `y:A`]
    EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sb" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6)
     (SOME((g:A->A) x,g y))
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) l`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `l:num`] EC_TORS_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6)
     (SOME((g:A->A) x,g y))
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) = NONE` THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME((g:A->A) x,g y)`;
                   `SOME(x:A,y:A)`] EC_ADD_NEG_EQ_NONE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3. ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6)
             (SOME((g:A->A) x,g y))
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) =
            SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)
         (SOME((g:A->A) x,g y))
         (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) = NONE)` THEN
    SPEC_TAC
     (`ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6)
        (SOME((g:A->A) x,g y))
        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (SOME(x,y)))`,
      `D:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `x3:A`; `y3:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; STRIP_TAC] THEN
  REMOVE_THEN "sb" (MP_TAC o SPECL [`x3:A`; `y3:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> q /\ ~p ==> r`) THEN
  ASM_CASES_TAC
   `ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
               (ring_div k (ring_sub k x x0) Q) = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; ring_div; RING_MUL_LZERO; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
               (ring_div k (ring_sub k x x0) Q) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (w:A->real)(ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
                                (ring_div k (ring_sub k x x0) Q))`
  ASSUME_TAC THENL
   [USE_THEN "m" (MP_TAC o SPEC
     `ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
                 (ring_div k (ring_sub k x x0) Q)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "divm" (MP_TAC o SPECL
   [`ring_mul k Q (ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
                              (ring_div k (ring_sub k x x0) Q))`;
    `ring_sub k ((g:A->A) x) x0`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL
   [`Q:A`;
    `ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
                (ring_div k (ring_sub k x x0) Q)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC
   `&0 < (w:A->real)(ring_sub k ((g:A->A)(ring_div k (ring_sub k x x0) Q))
                                (ring_div k (ring_sub k x x0) Q))` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* E[l] is unramified at a multiplicative prime q with l dividing            *)
(* v_q(Delta); the rational form; the Frey curve.                            *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        prime l /\ ~(l = 2) /\ ~(l = q) /\
        l divides index q
         (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))))
        ==> ec_galois_unramified_at (subfield_generated k {},k) I
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) l q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_galois_unramified_at] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `g:A->A`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`; `R:(A#A)option`]
      EC_ZERO_COMPONENT_TORSION_INERTIA) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`; `R:(A#A)option`]
      EC_INERTIA_TORSION_FIXED_OF_DVD) THEN
    ASM_REWRITE_TAC[]]);;

let EC_GALOIS_REP_UNRAMIFIED_MULTIPLICATIVE_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 q l P Q.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        prime l /\ ~(l = 2) /\ ~(l = q) /\
        l divides index q
         (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))) /\
        ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) l (P,Q)
        ==> galois_rep_unramified_at (subfield_generated k {},k) I
             (general_linear_group(integer_mod_ring l))
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) l (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `l:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] QGC_GALOIS_TRANSPORT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P':(A#A)option` (X_CHOOSE_THEN `Q':(A#A)option`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `galois_rep_unramified_at (subfield_generated k {},k) I
     (general_linear_group(integer_mod_ring l))
     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int (k:A ring) A6) l (P',Q')) q`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `l:num`; `P':(A#A)option`;
                   `Q':(A#A)option`; `q:num`] EC_GALOIS_UNRAMIFIED_AT_REP) THEN
    ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
    MATCH_MP_TAC QGC_UNRAMIFIED_EQ THEN ASM_REWRITE_TAC[]]);;

let FREY_GALOIS_UNRAMIFIED = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        prime q /\ ~(q = 2) /\ ~(q = p)
        ==> ec_galois_unramified_at (subfield_generated k {},k) I
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package] o
    check (fun th -> can (term_match [] `frey_package (a,b,c,p)`)
      (concl th))) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `q:num`]
    FREY_CURVE_INT_DISC_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(&q:int) divides a * b * c` THENL
   [MATCH_MP_TAC EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FREY_CURVE_INT_C4 THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `p:num`] THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
      MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                    `A3:int`; `A4:int`; `A6:int`; `q:num`]
        FREY_CURVE_INT_DISC_INDEX) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[ec_galois_unramified_at] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->bool`; `m:A->bool`; `g:A->A`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `g:A->A`; `R:(A#A)option`]
    EC_ZERO_COMPONENT_TORSION_INERTIA) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
  MATCH_MP_TAC EC_ZERO_COMPONENT_GOOD THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
    `(R:(A#A)option) IN ec_tors (E:A ring#A#A#A#A#A) (p:num)`)
    (concl th))) THEN
  SIMP_TAC[ec_tors; IN_ELIM_THM]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecmultred_iface;;
type_invention_error := ellport_ecmultred_tie;;
