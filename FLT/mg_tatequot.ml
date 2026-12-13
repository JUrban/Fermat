(* ========================================================================= *)
(* The quotient of the Tate curve by a group of toric points.                *)
(*                                                                           *)
(* For a field k, a level m <> 0 and an element w of k of order d <> 0, the  *)
(* toric points T_m(w^i) = modular_toricpoint k m (w^i), 0 < i < d, with the *)
(* origin are a subgroup G of d elements of the Tate curve                   *)
(* E_m = modular_tatebase k m over the field of Laurent series over k. The   *)
(* quotient of E_m by G (Velu's curve ec_velu E_m G with the map             *)
(* ec_velu_map E_m G) is the Tate curve at the level m d after the change    *)
(* of variables                                                              *)
(*   modular_tatequot_cov k w d = (d, -sig2, binom(d,2)/d, -sig3),           *)
(*   sig2 = sum over 0 < j < d of w^j/(1 - w^j)^2,                           *)
(*   sig3 = sum over 0 < j < d of w^(2j)/(1 - w^j)^3                         *)
(* (constants of k), and the image of the toric point of c goes to the       *)
(* toric point of c^d at the level m d, for every c <> 0 with c^d <> 1:      *)
(*                                                                           *)
(*   MODULAR_TATEQUOT_COV_POINT        the images of the toric points;       *)
(*   MODULAR_TATEQUOT_COV_CURVE        the curve;                            *)
(*   MODULAR_TATEBASE_VELU_TORIC_GEN   both, for every d and every c;        *)
(*   MODULAR_TATEBASE_VELU_TORIC       the same for c a power of an element  *)
(*                                     of which w is a power;                *)
(*   MODULAR_VELU_JINV_TATELAURENT     over a field L under the Laurent      *)
(*     series, the quotient of the Tate curve by a subgroup of d elements    *)
(*     of the multiples of a point of exact order M with toric multiples     *)
(*     has the invariant j(q^d).                                             *)
(*                                                                           *)
(* The way. The toric points add as their parameters multiply (the theorem   *)
(* of the Tate curve at the cusps, FLT/modcurve_tatecusps.ml), so G is       *)
(* a subgroup and Velu's coordinates of T_m(c) are the orbit sums            *)
(*   sum over j < d of T_m(c w^j) - sum over 0 < j < d of T_m(w^j),          *)
(* which FLT/mg_tatevelu_orbit.ml evaluates for every order d. The           *)
(* coefficients a1 = 1, a2 = 0, a3 = 0 of the new curve are three relations  *)
(* of the constants: 1 + 2 s = d for s = binom(d,2)/d; sig2 + 2 sig3 = 0     *)
(* (the terms of j and d - j cancel); and 3 sig2 + s + s^2 = 0 (from         *)
(* 12 sig2 = 1 - d^2; in characteristic 2, where d is odd, sig2 = -2 sig3    *)
(* = 0 and s^2 = s). The coefficients a4, a6 come from two points: Velu      *)
(* images lie on the quotient, and two curves with the same a1, a2, a3       *)
(* through two points with different first coordinates are equal. Two such   *)
(* points exist over an algebraically closed field (the toric points of y    *)
(* and y^2 for y of a large prime order); the curve identity over k follows  *)
(* along the coefficient map of the Laurent series fields of k and of an     *)
(* algebraic closure, which is one to one and commutes with Velu's curve.    *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface and the type invention flag of the caller are  *)
(* restored at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 36 theorems of this file are kept.  *)

let mg_tatequot_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tatevelu_orbit.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatecusps.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatecoeffmap.ml";;
type_invention_error := false;;
needs "Elliptic/veluquot.ml";;

let mg_tatequot_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* A ring identity between atoms whose carrier conditions are among the     *)
(* assumptions: the equations to use are put into the goal first.           *)

let TATEQUOT_RING_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* Section 1. General lemmas.                                                *)
(* ------------------------------------------------------------------------- *)

(* An element of order greater than 3: u, u^2 are not 1, not equal and not   *)
(* inverse to each other.                                                    *)

let RING_ORDER_GT_3_POWERS = prove
 (`!(r:A ring) u.
     u IN ring_carrier r /\ 3 < ring_order r u
     ==> ~(u = ring_1 r) /\ ~(ring_pow r u 2 = ring_1 r) /\
         ~(u = ring_pow r u 2) /\
         ~(ring_mul r u (ring_pow r u 2) = ring_1 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= 3 ==> ~(ring_pow r (u:A) j = ring_1 r)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_EQ_1] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `3 < ring_order r (u:A)` THEN UNDISCH_TAC `1 <= j` THEN
    UNDISCH_TAC `j <= 3` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r u (ring_pow r u 2):A = ring_pow r u 3`
  ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`; `1`; `2`] RING_POW_EQ_LT_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `3 < ring_order r (u:A)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
    MP_TAC(SPEC `3` th)) THEN
  ASM_SIMP_TAC[RING_POW_1; ARITH] THEN MESON_TAC[]);;

(* A change of variables (u,r,s,t) with 1 + 2 s = u, 3 r = s + s^2 and      *)
(* r + 2 t = 0 keeps a1 = 1, a2 = 0, a3 = 0.                                 *)

let EC_COV_UNIT_FORM = prove
 (`!f (a4:A) a6 u r s t.
     field f /\
     u IN ring_carrier f /\ r IN ring_carrier f /\
     s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
     ring_add f (ring_1 f) (ring_mul f (ring_of_num f 2) s) = u /\
     ring_mul f (ring_of_num f 3) r = ring_add f s (ring_pow f s 2) /\
     ring_add f r (ring_mul f (ring_of_num f 2) t) = ring_0 f
     ==> ?b4 b6. ec_cov (f,ring_1 f,ring_0 f,ring_0 f,a4,a6) (u,r,s,t) =
                 (f,ring_1 f,ring_0 f,ring_0 f,b4,b6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  MATCH_MP_TAC(MESON[]
   `p /\ q /\ r ==> ?b4:A b6:A. p /\ q /\ r /\ x4 = b4 /\ x6 = b6`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV];
    ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC(MESON[RING_MUL_LZERO; RING_INV]
   `x = ring_0 f /\ y IN ring_carrier f
    ==> ring_mul f x (ring_inv f y) = ring_0 (f:A ring)`) THEN
  (CONJ_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_POW]]));;

(* The inverse of the change of variables in coordinates: the point with    *)
(* x = u^2 x' + r and y = u^3 y' + s u^2 x' - t goes to (x',y') under       *)
(* (u,r,s,-t).                                                              *)

let EC_COV_POINT_UNCOV_COORDS = prove
 (`!f (u:A) r s t x y p.
     field f /\
     u IN ring_carrier f /\ r IN ring_carrier f /\
     s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
     FST p IN ring_carrier f /\ SND p IN ring_carrier f /\
     x = ring_add f (ring_mul f (ring_pow f u 2) (FST p)) r /\
     y = ring_sub f
           (ring_add f (ring_mul f (ring_pow f u 3) (SND p))
              (ring_mul f (ring_mul f s (ring_pow f u 2)) (FST p)))
           t
     ==> ec_cov_point f (u,r,s,ring_neg f t) (SOME(x,y)) = SOME p`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `r:A`; `s:A`; `ring_neg f t:A`;
                 `p1:A`; `p2:A`] EC_COV_UNCOV) THEN
  ASM_SIMP_TAC[RING_NEG; ec_uncov_point] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  TATEQUOT_RING_TAC);;

(* A subgroup of size d inside the cyclic group generated by an element x    *)
(* of order M <> 0 is generated by x^(M DIV d).                              *)

let CYCLIC_SUBGROUP_EQ_GENERATED_POW = prove
 (`!G (x:A) M d h.
        x IN group_carrier G /\ group_element_order G x = M /\ ~(M = 0) /\
        d divides M /\ h subgroup_of G /\
        h SUBSET group_carrier(subgroup_generated G {x}) /\ h HAS_SIZE d
        ==> h = group_carrier
                 (subgroup_generated G {group_pow G x (M DIV d)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?e. M = d * e` (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[GSYM divides]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0) /\ ~(e = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(d * e = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  ABBREV_TAC `y = group_pow G (x:A) e` THEN
  SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {x:A}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN group_carrier(subgroup_generated G {x})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `{x} SUBSET s ==> (x:A) IN s`) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN group_carrier(subgroup_generated G {x})`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {y:A}) SUBSET
    group_carrier(subgroup_generated G {x})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC CYCLIC_GROUP_SUBGROUP_UNIQUE_CARD THEN
  EXISTS_TAC `subgroup_generated G {x:A}` THEN
  ASM_REWRITE_TAC[CYCLIC_GROUP_GENERATED; SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                  SUBGROUP_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN `CARD(h:A->bool) = d` SUBST1_TAC THENL
   [ASM_MESON_TAC[HAS_SIZE]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_CYCLIC_SUBGROUP_ORDER o
    lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET];
      EXPAND_TAC "y" THEN ASM_SIMP_TAC[GROUP_POW]];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "y" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_ELEMENT_ORDER_POW o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN EXISTS_TAC `d:num` THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ]);;

(* In a field the divisors of the order M <> 0 of an element are not 0 (the  *)
(* characteristic does not divide the order of a root of unity).             *)

let FIELD_RING_ORDER_DIVISOR_OF_NUM_NONZERO = prove
 (`!k (z:A) M d.
        field k /\ z IN ring_carrier k /\ ring_order k z = M /\ ~(M = 0) /\
        d divides M
        ==> ~(ring_of_num k d = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_char(k:A ring) divides M` MP_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_TAC THEN UNDISCH_TAC `~(M = 0)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) e = ring_1 k` MP_TAC THENL
   [MATCH_MP_TAC FIELD_CHAR_POW_EQ_1 THEN EXISTS_TAC `1` THEN
    ASM_SIMP_TAC[RING_POW; EXP_1; RING_POW_POW] THEN
    ASM_SIMP_TAC[RING_POW_EQ_1] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_EQ_1] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  SUBGOAL_THEN `2 * e <= ring_char(k:A ring) * e /\ ~(e = 0)` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_SIMP_TAC[PRIME_GE_2] THEN
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(M = 0)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ARITH_TAC]);;

(* The divisors of the order of an element of k are not 0 in the Laurent    *)
(* series field either.                                                     *)

let LAURENT_FIELD_RING_ORDER_DIVISOR_OF_NUM_NONZERO = prove
 (`!(k:A ring) w M d.
     field k /\ w IN ring_carrier k /\ ring_order k w = M /\ ~(M = 0) /\
     d divides M
     ==> ~(ring_of_num (laurent_field k) d = ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_SIMP_TAC[RING_CHAR_LAURENT_FIELD] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  MATCH_MP_TAC FIELD_RING_ORDER_DIVISOR_OF_NUM_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`w:A`; `M:num`] THEN ASM_REWRITE_TAC[]);;

(* A sum over 0 < j < d may be read backwards.                               *)

let RING_SUM_REFLECT_LT = prove
 (`!(r:A ring) d (f:num->A).
     ring_sum r {j | 1 <= j /\ j < d} (\j. f (d - j)) =
     ring_sum r {j | 1 <= j /\ j < d} f`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\j:num. d - j`; `\j:num. d - j`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC);;

(* Descent along a one-to-one homomorphism of fields: an identity between   *)
(* a change of variables of Velu's curve and a curve holds over f if it     *)
(* holds for the images over f'.                                            *)

let EC_COV_VELU_MONOMORPHIC_DESCENT = prove
 (`!f f' (h:A->B) a1 a2 a3 a4 a6 g u r s t b1 b2 b3 b4 b6.
     field f /\ field f' /\ ring_monomorphism(f,f') h /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
     a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
     a6 IN ring_carrier f /\
     b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
     b3 IN ring_carrier f /\ b4 IN ring_carrier f /\
     b6 IN ring_carrier f /\
     (u,r,s,t) IN ec_covs f /\
     g SUBSET group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
     ec_cov
      (ec_velu (f',h a1,h a2,h a3,h a4,h a6) (IMAGE (ec_map h) g))
      (h u,h r,h s,h t) =
     (f',h b1,h b2,h b3,h b4,h b6)
     ==> ec_cov (ec_velu (f,a1,a2,a3,a4,a6) g) (u,r,s,t) =
         (f,b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `f':B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`] VELU_CURVE_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ec_velu] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4 (f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_a6 (f:A ring,a1,a2,a3,a4,a6) g`;
    `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:A` (X_CHOOSE_THEN `d2:A`
   (X_CHOOSE_THEN `d3:A` (X_CHOOSE_THEN `d4:A` (X_CHOOSE_THEN `d6:A`
     STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `f':B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4 (f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_a6 (f:A ring,a1,a2,a3,a4,a6) g`;
    `u:A`; `r:A`; `s:A`; `t:A`;
    `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] EC_COV_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SMT_TAC[]);;

(* The powers of an element w of order d <> 0 of a field.                    *)

let FIELD_RING_ORDER_POWERS = prove
 (`!(k:A ring) d w.
     field k /\ ~(d = 0) /\ w IN ring_carrier k /\ ring_order k w = d
     ==> ~(w = ring_0 k) /\
         (!n. ring_pow k w n = ring_1 k <=> d divides n) /\
         (!n. ring_pow k w n IN ring_carrier k) /\
         (!n. ~(ring_pow k w n = ring_0 k)) /\
         (!j. 1 <= j /\ j < d ==> ~(ring_pow k w j = ring_1 k)) /\
         (!j. j <= d
              ==> ring_pow k w (d - j) = ring_inv k (ring_pow k w j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_pow k (w:A) n = ring_1 k <=> d divides n`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_ORDER_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN `~((w:A) = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; RING_POW_ZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `1 <= j` THEN UNDISCH_TAC `j < d` THEN ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD] THEN
    SUBGOAL_THEN `j + (d - j) = d` SUBST1_TAC THENL
     [UNDISCH_TAC `j <= d` THEN ARITH_TAC;
      ASM_REWRITE_TAC[DIVIDES_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* Section 2: the constants of the change of variables.                      *)
(* ------------------------------------------------------------------------- *)

(* The two root sums of an element w of order d: sig2 + 2 sig3 = 0, since    *)
(* the reflection j -> d - j takes w^j to its inverse.                       *)

let MODULAR_TORIC_ROOT_SUMS_REFLECT = prove
 (`!(k:A ring) w d.
     field k /\ ~(d = 0) /\ w IN ring_carrier k /\ ring_order k w = d
     ==> ring_add k
           (ring_sum k {j | 1 <= j /\ j < d}
             (\j. ring_div k (ring_pow k w j)
                    (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 2)))
           (ring_mul k (ring_of_num k 2)
             (ring_sum k {j | 1 <= j /\ j < d}
               (\j. ring_div k (ring_pow k (ring_pow k w j) 2)
                      (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                         3)))) =
         ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`; `w:A`] FIELD_RING_ORDER_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `gg = \j. ring_div k (ring_pow k (w:A) j)
               (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 2)` THEN
  ABBREV_TAC
   `hh = \j. ring_div k (ring_pow k (ring_pow k (w:A) j) 2)
               (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 3)` THEN
  SUBGOAL_THEN
   `(!j. (gg:num->A) j IN ring_carrier k) /\
    (!j. (hh:num->A) j IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gg"; "hh"] THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < d}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < d}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j < d
        ==> (hh:num->A) (d - j) = ring_neg k (ring_add k (hh j) (gg j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow k w (d - j):A = ring_inv k (ring_pow k w j)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `j < d` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (w:A) j`]
      MODULAR_TORIC_INV_CONST) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `1 <= j` THEN UNDISCH_TAC `j < d` THEN ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["gg"; "hh"] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k {j | 1 <= j /\ j < d} (hh:num->A) =
    ring_neg k (ring_add k (ring_sum k {j | 1 <= j /\ j < d} hh)
                           (ring_sum k {j | 1 <= j /\ j < d} gg))`
  MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM RING_SUM_REFLECT_LT] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {j | 1 <= j /\ j < d}
        (\j. ring_neg k (ring_add k ((hh:num->A) j) (gg j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_NEG o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | 1 <= j /\ j < d}`; `gg:num->A`]
    RING_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | 1 <= j /\ j < d}`; `hh:num->A`]
    RING_SUM) THEN
  SPEC_TAC(`ring_sum k {j | 1 <= j /\ j < d} (gg:num->A)`,`s2:A`) THEN
  SPEC_TAC(`ring_sum k {j | 1 <= j /\ j < d} (hh:num->A)`,`s3:A`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN TATEQUOT_RING_TAC);;

(* The three relations of the constants, for every order d, with             *)
(* s = binom(d,2)/d: 1 + 2 s = d, 3 (-sig2) = s + s^2 and                    *)
(* -sig2 + 2 (-sig3) = 0. The second: 12 sig2 = 1 - d^2 gives                *)
(* 2 (2 (3 sig2 + s + s^2)) = 0; if 2 = 0 in k, then sig2 = -2 sig3 = 0 and  *)
(* d = 1 + 2 s = 1 in k, so s = binom(d,2) and s + s^2 is even.              *)

let MODULAR_TORIC_ROOT_SUMS_RELATIONS_ALL = prove
 (`!(k:A ring) w d.
     field k /\ ~(d = 0) /\ w IN ring_carrier k /\ ring_order k w = d
     ==> ring_add k (ring_1 k)
           (ring_mul k (ring_of_num k 2)
             (ring_div k (ring_of_num k (binom(d,2))) (ring_of_num k d))) =
         ring_of_num k d /\
         ring_mul k (ring_of_num k 3)
           (ring_neg k
             (ring_sum k {j | 1 <= j /\ j < d}
               (\j. ring_div k (ring_pow k w j)
                      (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                         2)))) =
         ring_add k
           (ring_div k (ring_of_num k (binom(d,2))) (ring_of_num k d))
           (ring_pow k
             (ring_div k (ring_of_num k (binom(d,2))) (ring_of_num k d)) 2) /\
         ring_add k
           (ring_neg k
             (ring_sum k {j | 1 <= j /\ j < d}
               (\j. ring_div k (ring_pow k w j)
                      (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                         2))))
           (ring_mul k (ring_of_num k 2)
             (ring_neg k
               (ring_sum k {j | 1 <= j /\ j < d}
                 (\j. ring_div k (ring_pow k (ring_pow k w j) 2)
                        (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                           3))))) =
         ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_of_num k d:A = ring_0 k)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_ORDER_DIVISOR_OF_NUM_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`w:A`; `d:num`] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `d:num`]
    MODULAR_TORIC_ROOT_SUMS_REFLECT) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `d:num`]
    RING_SUM_ROOTS_DIV_ONE_SUB_POW_2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | 1 <= j /\ j < d}`;
    `\j. ring_div k (ring_pow k (w:A) j)
           (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 2)`]
    RING_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | 1 <= j /\ j < d}`;
    `\j. ring_div k (ring_pow k (ring_pow k (w:A) j) 2)
           (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 3)`]
    RING_SUM) THEN
  SPEC_TAC(`ring_sum k {j | 1 <= j /\ j < d}
              (\j. ring_div k (ring_pow k (w:A) j)
                     (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                        2))`,`s2:A`) THEN
  SPEC_TAC(`ring_sum k {j | 1 <= j /\ j < d}
              (\j. ring_div k (ring_pow k (ring_pow k (w:A) j) 2)
                     (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                        3))`,`s3:A`) THEN
  MAP_EVERY X_GEN_TAC [`s3:A`; `s2:A`] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "e4") THEN DISCH_THEN(LABEL_TAC "e5") THEN
  MP_TAC(AP_TERM `ring_of_num (k:A ring)`
    (CONJUNCT1(CONJUNCT2(SPEC `d:num` BINOM_SMALL_CLOSED_FORMS)))) THEN
  MP_TAC(AP_TERM `ring_of_num (k:A ring)`
    (CONJUNCT1(CONJUNCT2(SPEC `binom(d,2)` BINOM_SMALL_CLOSED_FORMS)))) THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL] THEN
  ABBREV_TAC `dd:A = ring_of_num k d` THEN
  ABBREV_TAC `nn:A = ring_of_num k (binom(d,2))` THEN
  ABBREV_TAC `bb:A = ring_of_num k (binom(binom(d,2),2))` THEN
  DISCH_THEN(LABEL_TAC "e3") THEN DISCH_THEN(LABEL_TAC "e2") THEN
  SUBGOAL_THEN
   `(dd:A) IN ring_carrier k /\ nn IN ring_carrier k /\ bb IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dd"; "nn"; "bb"] THEN REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `ss:A = ring_div k nn dd` THEN
  SUBGOAL_THEN `(ss:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k dd ss:A = nn` (LABEL_TAC "e1") THENL
   [EXPAND_TAC "ss" THEN REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:A ring`; `dd:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `dd:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv k (dd:A)`,`v:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    TATEQUOT_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_1 k) (ring_mul k (ring_of_num k 2) ss):A = dd`
  (LABEL_TAC "g1") THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `dd:A`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; RING_OF_NUM] THEN
    USE_THEN "e1" MP_TAC THEN USE_THEN "e2" MP_TAC THEN TATEQUOT_RING_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "g1" ACCEPT_TAC;
    ALL_TAC;
    USE_THEN "e5" MP_TAC THEN TATEQUOT_RING_TAC] THEN
  ASM_CASES_TAC `ring_of_num k 2:A = ring_0 k` THENL
   [SUBGOAL_THEN `s2:A = ring_0 k /\ dd:A = ring_1 k` STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "e5" MP_TAC THEN REMOVE_THEN "g1" MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_1] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ss:A = nn` SUBST_ALL_TAC THENL
     [REMOVE_THEN "e1" MP_TAC THEN ASM_SIMP_TAC[RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k nn (ring_pow k nn 2):A =
      ring_mul k (ring_of_num k 2) (ring_add k nn bb)`
    SUBST1_TAC THENL
     [USE_THEN "e3" MP_TAC THEN TATEQUOT_RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_NEG_0; RING_ADD;
                 RING_OF_NUM];
    ABBREV_TAC
     `xx:A = ring_add k (ring_mul k (ring_of_num k 3) s2)
                        (ring_add k ss (ring_pow k ss 2))` THEN
    SUBGOAL_THEN `(xx:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "xx" THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `xx:A = ring_0 k` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k (ring_of_num k 2)
         (ring_mul k (ring_of_num k 2) xx):A = ring_0 k`
      MP_TAC THENL
       [EXPAND_TAC "xx" THEN
        USE_THEN "e4" MP_TAC THEN USE_THEN "g1" MP_TAC THEN
        TATEQUOT_RING_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_MUL]];
      EXPAND_TAC "xx" THEN TATEQUOT_RING_TAC]]);;

(* The change of variables.                                                  *)

let modular_tatequot_cov = new_definition
 `modular_tatequot_cov (k:A ring) (w:A) d =
     (ring_of_num (laurent_field k) d,
      laurent_const k
       (ring_neg k
         (ring_sum k {j | 1 <= j /\ j < d}
           (\j. ring_div k (ring_pow k w j)
                  (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 2)))),
      laurent_const k
       (ring_div k (ring_of_num k (binom(d,2))) (ring_of_num k d)),
      laurent_const k
       (ring_neg k
         (ring_sum k {j | 1 <= j /\ j < d}
           (\j. ring_div k (ring_pow k (ring_pow k w j) 2)
                  (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                     3)))))`;;

(* It is (d, r, s, t) with d <> 0, 1 + 2 s = d, 3 r = s + s^2 and            *)
(* r + 2 t = 0 in the Laurent series field.                                  *)

let MODULAR_TATEQUOT_COV_FORM = prove
 (`!(k:A ring) w d.
     field k /\ ~(d = 0) /\ w IN ring_carrier k /\ ring_order k w = d
     ==> ?r s t. r IN ring_carrier(laurent_field k) /\
                 s IN ring_carrier(laurent_field k) /\
                 t IN ring_carrier(laurent_field k) /\
                 modular_tatequot_cov k w d =
                 (ring_of_num (laurent_field k) d,r,s,t) /\
                 ~(ring_of_num (laurent_field k) d =
                   ring_0 (laurent_field k)) /\
                 ring_add (laurent_field k) (ring_1 (laurent_field k))
                   (ring_mul (laurent_field k)
                      (ring_of_num (laurent_field k) 2) s) =
                 ring_of_num (laurent_field k) d /\
                 ring_mul (laurent_field k)
                   (ring_of_num (laurent_field k) 3) r =
                 ring_add (laurent_field k) s
                   (ring_pow (laurent_field k) s 2) /\
                 ring_add (laurent_field k) r
                   (ring_mul (laurent_field k)
                      (ring_of_num (laurent_field k) 2) t) =
                 ring_0 (laurent_field k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `d:num`]
    MODULAR_TORIC_ROOT_SUMS_RELATIONS_ALL) THEN
  ASM_REWRITE_TAC[modular_tatequot_cov] THEN
  ABBREV_TAC
   `r0:A =
    ring_neg k
     (ring_sum k {j | 1 <= j /\ j < d}
       (\j. ring_div k (ring_pow k w j)
              (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 2)))` THEN
  ABBREV_TAC
   `s0:A = ring_div k (ring_of_num k (binom(d,2))) (ring_of_num k d)` THEN
  ABBREV_TAC
   `t0:A =
    ring_neg k
     (ring_sum k {j | 1 <= j /\ j < d}
       (\j. ring_div k (ring_pow k (ring_pow k w j) 2)
              (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j)) 3)))` THEN
  SUBGOAL_THEN
   `(r0:A) IN ring_carrier k /\ s0 IN ring_carrier k /\ t0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["r0"; "s0"; "t0"] THEN
    SIMP_TAC[RING_NEG; RING_SUM; RING_DIV; RING_OF_NUM];
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
   (MP_TAC o AP_TERM `laurent_const (k:A ring)`)) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; MATCH_MP RING_HOMOMORPHISM_0 th;
      MATCH_MP RING_HOMOMORPHISM_1 th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
      RING_MUL; RING_POW; RING_OF_NUM; RING_1]) THEN
  REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_const k (r0:A)`; `laurent_const k (s0:A)`;
    `laurent_const k (t0:A)`] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LAURENT_FIELD_RING_ORDER_DIVISOR_OF_NUM_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`w:A`; `d:num`] THEN
  ASM_REWRITE_TAC[DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Section 3: the group of the toric points of the powers of w.              *)
(* ------------------------------------------------------------------------- *)

let modular_toricgroup = new_definition
 `modular_toricgroup (k:A ring) m (w:A) d =
     NONE INSERT
     IMAGE (\i. SOME(modular_toricpoint k m (ring_pow k w i))) (1..d-1)`;;

(* The toric point of c <> 1 as a point of the Tate curve; two parameters   *)
(* with the same point are equal.                                           *)

let MODULAR_TORICPOINT_TATEPOINT = prove
 (`!(k:A ring) m c.
     ~(c = ring_1 k)
     ==> modular_tatepoint k m c 0 = SOME(modular_toricpoint k m c)`,
  SIMP_TAC[modular_tatepoint]);;

let MODULAR_TATEPOINT_TORIC_INJ = prove
 (`!(k:A ring) m c c'.
     field k /\ ~(m = 0) /\
     c IN ring_carrier k /\ c' IN ring_carrier k /\
     ~(c = ring_0 k) /\ ~(c' = ring_0 k) /\
     modular_tatepoint k m c 0 = modular_tatepoint k m c' 0
     ==> c = c'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (c':A) IN ring_carrier k /\ ~(ring_inv k c' = ring_0 k) /\
    ring_mul k c' (ring_inv k c') = ring_1 k`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv k (c':A)`,`v:A`) THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `c:A`; `v:A`; `0`; `0`]
    MODULAR_TATEPOINT_ADD) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `c':A`; `v:A`; `0`; `0`]
    MODULAR_TATEPOINT_ADD) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[modular_tatepoint] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  UNDISCH_TAC `ring_mul k c' v:A = ring_1 k` THEN
  UNDISCH_TAC `ring_mul k c v:A = ring_1 k` THEN TATEQUOT_RING_TAC);;

(* The group is the set of the points of all powers of w.                    *)

let MODULAR_TORICGROUP_POWERS = prove
 (`!(k:A ring) m d w.
     field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d
     ==> modular_toricgroup k m w d =
         IMAGE (\i. modular_tatepoint k m (ring_pow k w i) 0) (:num)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`; `w:A`] FIELD_RING_ORDER_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[modular_toricgroup] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IN_UNIV;
                IN_NUMSEG] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[RING_POW_0; modular_tatepoint];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN EXISTS_TAC `i:num` THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_TORICPOINT_TATEPOINT THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `1 <= i` THEN UNDISCH_TAC `i <= d - 1` THEN ARITH_TAC];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_INSERT; IN_IMAGE;
                IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(d:num) divides i` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[modular_tatepoint];
      DISJ2_TAC THEN EXISTS_TAC `i MOD d` THEN
      MP_TAC(ISPECL [`k:A ring`; `w:A`; `i:num`] RING_POW_MOD_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_TORICPOINT_TATEPOINT THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`i:num`; `d:num`] MOD_LT_EQ) THEN
        UNDISCH_TAC `~((d:num) divides i)` THEN
        REWRITE_TAC[DIVIDES_MOD] THEN UNDISCH_TAC `~(d = 0)` THEN
        SPEC_TAC(`i MOD d`,`r:num`) THEN ARITH_TAC]]]);;

(* It is a finite subgroup of the Tate curve.                                *)

let MODULAR_TORICGROUP_SUBGROUP = prove
 (`!(k:A ring) m d w.
     field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d
     ==> modular_toricgroup k m w d subgroup_of
         ec_group(modular_tatebase k m) /\
         FINITE(modular_toricgroup k m w d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[modular_toricgroup; FINITE_INSERT] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG]] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`; `w:A`] FIELD_RING_ORDER_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_TORICGROUP_POWERS; subgroup_of;
               MODULAR_TATEBASE_EC_GROUP] THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
              IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN MATCH_MP_TAC MODULAR_TATEPOINT_IN_POINTS THEN
    ASM_REWRITE_TAC[LT_NZ];
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[RING_POW_0; modular_tatepoint];
    X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`; `ring_pow k (w:A) i`; `0`]
      MODULAR_TATEPOINT_NEG) THEN
    ASM_REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN EXISTS_TAC `(d - 1) * i` THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_INV_POW; GSYM RING_POW_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1` o
      check (free_in `ring_inv (k:A ring)` o concl)) THEN
    ASM_SIMP_TAC[RING_POW_1; ARITH_RULE `1 <= d <=> ~(d = 0)`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`; `ring_pow k (w:A) i`;
                   `ring_pow k (w:A) j`; `0`; `0`] MODULAR_TATEPOINT_ADD) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN EXISTS_TAC `i + j:num` THEN
    ASM_SIMP_TAC[RING_POW_ADD]]);;

(* The toric point of c with c^d <> 1 is not in the group.                   *)

let MODULAR_TORICPOINT_NOT_IN_TORICGROUP = prove
 (`!(k:A ring) m d w c.
     field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\
     ~(ring_pow k c d = ring_1 k)
     ==> ~(SOME(modular_toricpoint k m c) IN modular_toricgroup k m w d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`; `w:A`] FIELD_RING_ORDER_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(c:A = ring_1 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_pow k (c:A) d = ring_1 k)` THEN
    ASM_REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_TORICGROUP_POWERS] THEN
  REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `c:A`; `ring_pow k (w:A) i`]
    MODULAR_TATEPOINT_TORIC_INJ) THEN
  ASM_SIMP_TAC[MODULAR_TORICPOINT_TATEPOINT] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(ring_pow k (ring_pow k (w:A) i) d = ring_1 k)` THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN
  REWRITE_TAC[NUMBER_RULE `(d:num) divides i * d`]);;

(* Velu's map off the subgroup, with the curve as one variable; a sum        *)
(* over j < d with its term at 0 split off.                                  *)

let EC_VELU_MAP_SOME = prove
 (`!(E:A ring#A#A#A#A#A) g p.
     ~(p IN g)
     ==> ec_velu_map E g p =
         SOME(ring_add (FST E) (FST(ec_coords p))
                (ring_sum (FST E) (g DELETE NONE)
                   (\q. ring_sub (FST E)
                          (FST(ec_coords(ec_add E p q)))
                          (FST(ec_coords q)))),
              ring_add (FST E) (SND(ec_coords p))
                (ring_sum (FST E) (g DELETE NONE)
                   (\q. ring_sub (FST E)
                          (SND(ec_coords(ec_add E p q)))
                          (SND(ec_coords q)))))`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_velu_map; ec_velu_px; ec_velu_py] THEN
  SIMP_TAC[]);;

let RING_SUM_ORBIT_SPLIT = prove
 (`!(r:A ring) d (a:num->A) (s:num->A).
     ~(d = 0) /\ (!j. a j IN ring_carrier r) /\ (!j. s j IN ring_carrier r)
     ==> ring_add r (a 0)
           (ring_sum r {j | 1 <= j /\ j < d} (\j. ring_sub r (a j) (s j))) =
         ring_sub r (ring_sum r {j | j < d} a)
                    (ring_sum r {j | 1 <= j /\ j < d} s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < d}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < d}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_SPLIT_0_LT] THEN
  MATCH_MP_TAC(GEN_ALL(RING_RULE
   `x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
    ==> ring_add r x (ring_sub r y z) = ring_sub r (ring_add r x y) z:A`)) THEN
  ASM_REWRITE_TAC[RING_SUM]);;

let MODULAR_TATEBASE_FST = prove
 (`!(k:A ring) m. FST(modular_tatebase k m) = laurent_field k`,
  REWRITE_TAC[modular_tatebase]);;

(* Velu's map of the group at the toric point of c with c^d <> 1: the        *)
(* coordinates are the orbit sums.                                           *)

let MODULAR_TORICGROUP_VELU_MAP = prove
 (`!(k:A ring) m d w c.
     field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\
     ~(ring_pow k c d = ring_1 k)
     ==> ec_velu_map (modular_tatebase k m) (modular_toricgroup k m w d)
           (SOME(modular_toricpoint k m c)) =
         SOME(ring_sub (laurent_field k)
                (ring_sum (laurent_field k) {j | j < d}
                   (\j. FST(modular_toricpoint k m
                              (ring_mul k c (ring_pow k w j)))))
                (ring_sum (laurent_field k) {j | 1 <= j /\ j < d}
                   (\j. FST(modular_toricpoint k m (ring_pow k w j)))),
              ring_sub (laurent_field k)
                (ring_sum (laurent_field k) {j | j < d}
                   (\j. SND(modular_toricpoint k m
                              (ring_mul k c (ring_pow k w j)))))
                (ring_sum (laurent_field k) {j | 1 <= j /\ j < d}
                   (\j. SND(modular_toricpoint k m (ring_pow k w j)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`; `w:A`] FIELD_RING_ORDER_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`; `c:A`]
    MODULAR_TORICPOINT_NOT_IN_TORICGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(c:A = ring_1 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_pow k (c:A) d = ring_1 k)` THEN
    ASM_REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j < d
        ==> ~(ring_pow k (w:A) j = ring_1 k) /\
            ec_add (modular_tatebase k m)
              (SOME(modular_toricpoint k m c))
              (SOME(modular_toricpoint k m (ring_pow k w j))) =
            SOME(modular_toricpoint k m (ring_mul k c (ring_pow k w j)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_pow k (w:A) j = ring_1 k)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `1 <= j` THEN UNDISCH_TAC `j < d` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A`; `c:A`; `d:num`; `j:num`]
      RING_ORBIT_POW_NE) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`; `c:A`; `ring_pow k (w:A) j`;
                   `0`; `0`] MODULAR_TATEPOINT_ADD) THEN
    ASM_SIMP_TAC[ADD_CLAUSES; LT_NZ; MODULAR_TORICPOINT_TATEPOINT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN {j | 1 <= j /\ j < d} /\ j IN {j | 1 <= j /\ j < d} /\
          SOME(modular_toricpoint (k:A ring) m (ring_pow k w i)) =
          SOME(modular_toricpoint k m (ring_pow k w j))
          ==> i = j`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A`; `i:num`; `j:num`] RING_POW_EQ_LT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`; `ring_pow k (w:A) i`;
                   `ring_pow k (w:A) j`] MODULAR_TATEPOINT_TORIC_INJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `!n. 1 <= n /\ n < d
          ==> modular_tatepoint k m (ring_pow k (w:A) n) 0 =
              SOME(modular_toricpoint k m (ring_pow k w n))`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_TORICPOINT_TATEPOINT THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ff. ring_sum (laurent_field k) (modular_toricgroup k m w d DELETE NONE)
           (\q. ring_sub (laurent_field k)
                  (ff(ec_coords(ec_add (modular_tatebase k m)
                        (SOME(modular_toricpoint (k:A ring) m c)) q)))
                  (ff(ec_coords q))) =
         ring_sum (laurent_field k) {j | 1 <= j /\ j < d}
           (\j. ring_sub (laurent_field k)
                  (ff(modular_toricpoint k m (ring_mul k c (ring_pow k w j))))
                  (ff(modular_toricpoint k m (ring_pow k w j))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `modular_toricgroup k m w d DELETE NONE =
      IMAGE (\i. SOME(modular_toricpoint (k:A ring) m (ring_pow k w i)))
            {j | 1 <= j /\ j < d}`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `1..d-1 = {j | 1 <= j /\ j < d}` ASSUME_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN
        UNDISCH_TAC `~(d = 0)` THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[modular_toricgroup; EXTENSION; IN_DELETE; IN_INSERT;
                      IN_IMAGE] THEN
      MESON_TAC[option_DISTINCT];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[ec_coords];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_VELU_MAP_SOME; MODULAR_TATEBASE_FST; ec_coords] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `d:num`;
    `\j. SND(modular_toricpoint (k:A ring) m
               (ring_mul k c (ring_pow k w j)))`;
    `\j. SND(modular_toricpoint (k:A ring) m (ring_pow k w j))`]
   RING_SUM_ORBIT_SPLIT) THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `d:num`;
    `\j. FST(modular_toricpoint (k:A ring) m
               (ring_mul k c (ring_pow k w j)))`;
    `\j. FST(modular_toricpoint (k:A ring) m (ring_pow k w j))`]
   RING_SUM_ORBIT_SPLIT) THEN
  ASM_SIMP_TAC[MODULAR_TORICPOINT_IN_CARRIER; RING_MUL; RING_POW_0;
               RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Section 4: the images of the toric points (every field).                  *)
(* ------------------------------------------------------------------------- *)

(* The third constant times d^2 is d binom(d,2).                             *)

let RING_OF_NUM_BINOM_2_DIV = prove
 (`!(k:A ring) d.
     field k /\ ~(ring_of_num k d = ring_0 k)
     ==> ring_mul k
           (ring_div k (ring_of_num k (binom(d,2))) (ring_of_num k d))
           (ring_pow k (ring_of_num k d) 2) =
         ring_of_num k (d * binom(d,2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_MUL; ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k d:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k d:A`] RING_INV) THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `binom(d,2)`] RING_OF_NUM) THEN
  SPEC_TAC(`ring_inv k (ring_of_num k d:A)`,`v:A`) THEN
  SPEC_TAC(`ring_of_num k (binom(d,2)):A`,`nn:A`) THEN
  SPEC_TAC(`ring_of_num k d:A`,`dd:A`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  TATEQUOT_RING_TAC);;

(* The image of the toric point of c goes to the toric point of c^d at the   *)
(* level m d.                                                                *)

let MODULAR_TATEQUOT_COV_POINT = prove
 (`!(k:A ring) m d w c.
     field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\
     ~(ring_pow k c d = ring_1 k)
     ==> ec_cov_point (laurent_field k) (modular_tatequot_cov k w d)
           (ec_velu_map (modular_tatebase k m) (modular_toricgroup k m w d)
              (SOME(modular_toricpoint k m c))) =
         SOME(modular_toricpoint k (m * d) (ring_pow k c d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_TORICGROUP_VELU_MAP] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`; `c:A`]
    MODULAR_TORICPOINT_SND_ORBIT_SUM_LEVEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`; `c:A`]
    MODULAR_TORICPOINT_FST_ORBIT_SUM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[modular_tatequot_cov] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  SUBGOAL_THEN
   `~(ring_of_num k d:A = ring_0 k) /\
    ~(ring_of_num (laurent_field k) d = ring_0 (laurent_field (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_ORDER_DIVISOR_OF_NUM_NONZERO;
      MATCH_MP_TAC LAURENT_FIELD_RING_ORDER_DIVISOR_OF_NUM_NONZERO] THEN
    MAP_EVERY EXISTS_TAC [`w:A`; `d:num`] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th; RING_SUM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`] RING_OF_NUM_BINOM_2_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
             MATCH_MP RING_HOMOMORPHISM_POW th;
             MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
             RING_DIV; RING_POW; RING_OF_NUM]) THEN
  MATCH_MP_TAC EC_COV_POINT_UNCOV_COORDS THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_NEG; RING_SUM; RING_POW; RING_DIV;
               MODULAR_TORICPOINT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Section 5: the curve.                                                     *)
(* ------------------------------------------------------------------------- *)

(* A change of variables of Velu's curve from two points: if the new curve   *)
(* has the coefficients b1, b2, b3 of a curve E' and the images of two       *)
(* points lie on E' with different first coordinates, the new curve is E'.   *)

let EC_COV_VELU_OF_TWO_POINTS = prove
 (`!f a1 a2 a3 a4 a6 g u r s t b1 b2 b3 b4 b6 p1 p2 (x1:A) y1 x2 y2.
     field f /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
     g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
     (u,r,s,t) IN ec_covs f /\
     b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
     (?d4 d6. ec_cov (ec_velu (f,a1,a2,a3,a4,a6) g) (u,r,s,t) =
              (f,b1,b2,b3,d4,d6)) /\
     ec_curve(f,a1,a2,a3,a4,a6) p1 /\
     ec_cov_point f (u,r,s,t) (ec_velu_map (f,a1,a2,a3,a4,a6) g p1) =
     SOME(x1,y1) /\
     ec_curve(f,b1,b2,b3,b4,b6) (SOME(x1,y1)) /\
     ec_curve(f,a1,a2,a3,a4,a6) p2 /\
     ec_cov_point f (u,r,s,t) (ec_velu_map (f,a1,a2,a3,a4,a6) g p2) =
     SOME(x2,y2) /\
     ec_curve(f,b1,b2,b3,b4,b6) (SOME(x2,y2)) /\
     ~(x1 = x2)
     ==> ec_cov (ec_velu (f,a1,a2,a3,a4,a6) g) (u,r,s,t) =
         (f,b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p2:(A#A)option`]
    VELU_MAP_CURVE_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p1:(A#A)option`]
    VELU_MAP_CURVE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d4:A` (X_CHOOSE_THEN `d6:A` MP_TAC)) THEN
  REWRITE_TAC[ec_velu] THEN
  ABBREV_TAC `c4:A = ec_velu_a4 (f,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `c6:A = ec_velu_a6 (f,a1,a2,a3,a4,a6) g` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
    (d4:A) IN ring_carrier f /\ d6 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `c4:A`; `c6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
    ASM_REWRITE_TAC[IN_EC_COVS; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `c4:A`; `c6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `ec_velu_map (f:A ring,a1,a2,a3,a4,a6) g p1`]
    EC_COV_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `c4:A`; `c6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `ec_velu_map (f:A ring,a1,a2,a3,a4,a6) g p2`]
    EC_COV_CURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  MATCH_MP_TAC EC_CURVE_EQ_OF_TWO_POINTS THEN
  MAP_EVERY EXISTS_TAC
   [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
  ASM_REWRITE_TAC[]);;

(* The curve over an algebraically closed field: for y of a prime order p    *)
(* above d, 3 and the characteristic, u = y^d has order p, and the toric     *)
(* points of y and y^2 go to those of u and u^2, whose first coordinates     *)
(* differ.                                                                   *)

let MODULAR_TATEQUOT_COV_CURVE_CLOSED = prove
 (`!(k:A ring) m d w.
     algebraically_closed_field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d
     ==> ec_cov
          (ec_velu (modular_tatebase k m) (modular_toricgroup k m w d))
          (modular_tatequot_cov k w d) =
         modular_tatebase k (m * d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
  X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC
   (SPEC `d + ring_char(k:A ring) + 3` EUCLID) THEN
  SUBGOAL_THEN `d < p /\ ring_char(k:A ring) < p /\ 3 < p /\ ~(p = 0)`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) divides p) /\ coprime(p,d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN UNDISCH_TAC `3 < p` THEN
        ARITH_TAC;
        ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
        UNDISCH_TAC `ring_char(k:A ring) < p` THEN ARITH_TAC];
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `d < p` THEN UNDISCH_TAC `~(d = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `y:A`] FIELD_RING_ORDER_POWERS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k (ring_pow k (y:A) d) = p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ORDER_POW_GEN] THEN
    SUBGOAL_THEN `gcd(p,d) = 1` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM COPRIME_GCD]; REWRITE_TAC[DIV_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_pow k (y:A) d`]
    RING_ORDER_GT_3_POWERS) THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (ring_pow k (y:A) 2) d = ring_pow k (ring_pow k y d) 2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(y:A = ring_1 k) /\ ~(ring_pow k y 2 = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:A. ring_pow k x d`) THEN
    REWRITE_TAC[RING_POW_ONE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] MODULAR_TATEBASE_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m * d:num`] MODULAR_TATEBASE_FORM) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `d:num`] MODULAR_TATEQUOT_COV_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] MODULAR_TATEBASE_ELLIPTIC) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`]
    MODULAR_TORICGROUP_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`; `y:A`]
    MODULAR_TATEQUOT_COV_POINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`; `ring_pow k (y:A) 2`]
    MODULAR_TATEQUOT_COV_POINT) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `y:A`; `0`]
    MODULAR_TATEPOINT_IN_POINTS) THEN
  ASM_SIMP_TAC[LT_NZ; MODULAR_TORICPOINT_TATEPOINT] THEN REWRITE_TAC[IN] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `ring_pow k (y:A) 2`; `0`]
    MODULAR_TATEPOINT_IN_POINTS) THEN
  ASM_SIMP_TAC[LT_NZ; MODULAR_TORICPOINT_TATEPOINT; RING_POW;
               FIELD_POW_EQ_0] THEN
  REWRITE_TAC[IN] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m * d:num`; `ring_pow k (y:A) d`; `0`]
    MODULAR_TATEPOINT_IN_POINTS) THEN
  ASM_SIMP_TAC[LT_NZ; MULT_EQ_0; MODULAR_TORICPOINT_TATEPOINT; RING_POW;
               FIELD_POW_EQ_0] THEN
  REWRITE_TAC[IN] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m * d:num`;
                 `ring_pow k (ring_pow k (y:A) d) 2`; `0`]
    MODULAR_TATEPOINT_IN_POINTS) THEN
  ASM_SIMP_TAC[LT_NZ; MULT_EQ_0; MODULAR_TORICPOINT_TATEPOINT; RING_POW;
               FIELD_POW_EQ_0] THEN
  REWRITE_TAC[IN] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m * d:num`; `ring_pow k (y:A) d`;
                 `ring_pow k (ring_pow k (y:A) d) 2`]
    MODULAR_TORICPOINT_FST_EQ) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?d4 d6.
       ec_cov
        (ec_velu
          (laurent_field (k:A ring),ring_1(laurent_field k),
           ring_0(laurent_field k),ring_0(laurent_field k),a4,a6)
          (modular_toricgroup k m w d))
        (ring_of_num (laurent_field k) d,r,s,t) =
       (laurent_field k,ring_1(laurent_field k),ring_0(laurent_field k),
        ring_0(laurent_field k),d4,d6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu] THEN MATCH_MP_TAC EC_COV_UNIT_FORM THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_COV_VELU_OF_TWO_POINTS THEN
  MAP_EVERY EXISTS_TAC
   [`SOME(modular_toricpoint (k:A ring) m y)`;
    `SOME(modular_toricpoint (k:A ring) m (ring_pow k y 2))`;
    `FST(modular_toricpoint (k:A ring) (m * d) (ring_pow k y d))`;
    `SND(modular_toricpoint (k:A ring) (m * d) (ring_pow k y d))`;
    `FST(modular_toricpoint (k:A ring) (m * d)
           (ring_pow k (ring_pow k y d) 2))`;
    `SND(modular_toricpoint (k:A ring) (m * d)
           (ring_pow k (ring_pow k y d) 2))`] THEN
  ASM_REWRITE_TAC[RING_0; RING_1; IN_EC_COVS; RING_OF_NUM; PAIR]);;

(* The curve over every field, by descent from an algebraic closure along    *)
(* the coefficient map of the Laurent series fields.                         *)

(* A homomorphism of fields maps the two root sums to the root sums of the   *)
(* image.                                                                    *)

let MODULAR_TORIC_ROOT_SUMS_HOMOMORPHIC_IMAGE = prove
 (`!(k:A ring) (k':B ring) (h:A->B) w l.
     field k /\ ring_homomorphism(k,k') h /\ w IN ring_carrier k
     ==> h (ring_sum k {j | 1 <= j /\ j < l}
             (\j. ring_div k (ring_pow k w j)
                    (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                       2))) =
         ring_sum k' {j | 1 <= j /\ j < l}
           (\j. ring_div k' (ring_pow k' (h w) j)
                  (ring_pow k' (ring_sub k' (ring_1 k') (ring_pow k' (h w) j))
                     2)) /\
         h (ring_sum k {j | 1 <= j /\ j < l}
             (\j. ring_div k (ring_pow k (ring_pow k w j) 2)
                    (ring_pow k (ring_sub k (ring_1 k) (ring_pow k w j))
                       3))) =
         ring_sum k' {j | 1 <= j /\ j < l}
           (\j. ring_div k' (ring_pow k' (ring_pow k' (h w) j) 2)
                  (ring_pow k' (ring_sub k' (ring_1 k') (ring_pow k' (h w) j))
                     3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let sth = MATCH_MP RING_HOMOMORPHISM_SUM th in
    TORICORBIT_SUMRW_TAC sth THEN TORICORBIT_SUMRW_TAC sth) THEN
  REWRITE_TAC[o_DEF] THEN CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k:A ring,k':B ring) h`))) THEN
  REFL_TAC);;

(* The Tate curve and the change of variables under the coefficient map.     *)

let MODULAR_TATEBASE_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) p a1 a2 a3 a4 a6.
     modular_tatebase k p = (laurent_field k,a1,a2,a3,a4,a6)
     ==> field k /\ field k' /\ ring_homomorphism(k,k') h /\ ~(p = 0)
         ==> modular_tatebase k' p =
             (laurent_field k',
              laurent_coeffmap (k,k') h a1,laurent_coeffmap (k,k') h a2,
              laurent_coeffmap (k,k') h a3,laurent_coeffmap (k,k') h a4,
              laurent_coeffmap (k,k') h a6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_tatebase; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; RING_0; RING_1;
               LAURENT_OFINT_CARRIER; LAURENT_COEFFMAP_OFINT] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                MATCH_MP RING_HOMOMORPHISM_1 th]));;

let MODULAR_TATEQUOT_COV_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) w d u r s t.
     modular_tatequot_cov k w d = (u,r,s,t)
     ==> field k /\ field k' /\ ring_homomorphism(k,k') h /\
         w IN ring_carrier k
         ==> modular_tatequot_cov k' (h w) d =
             (laurent_coeffmap (k,k') h u,laurent_coeffmap (k,k') h r,
              laurent_coeffmap (k,k') h s,laurent_coeffmap (k,k') h t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_tatequot_cov; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `w:A`; `d:num`]
    MODULAR_TORIC_ROOT_SUMS_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC
   [LAURENT_COEFFMAP_CONST; RING_NEG; RING_SUM; RING_OF_NUM; RING_DIV;
    MATCH_MP RING_HOMOMORPHISM_NEG
     (ASSUME `ring_homomorphism(k:A ring,k':B ring) h`);
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism(k:A ring,k':B ring) h`);
    MATCH_MP FIELD_HOMOMORPHISM_DIV
     (CONJ (ASSUME `field(k:A ring)`)
           (ASSUME `ring_homomorphism(k:A ring,k':B ring) h`));
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism
               (laurent_field(k:A ring),laurent_field(k':B ring))
               (laurent_coeffmap (k,k') h)`)]);;

(* The group under the coefficient map.                                      *)

let MODULAR_TORICGROUP_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) m w d.
     field k /\ field k' /\ ring_homomorphism(k,k') h /\ w IN ring_carrier k
     ==> IMAGE (ec_map (laurent_coeffmap (k,k') h))
               (modular_toricgroup k m w d) =
         modular_toricgroup k' m (h w) d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_toricgroup; IMAGE_CLAUSES; ec_map; GSYM IMAGE_o] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; EC_MAP_SOME] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `m:num`;
                 `ring_pow k (w:A) i`] MODULAR_TORICPOINT_COEFFMAP) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[PAIR] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]));;

(* The curve identity over every field.                                      *)

let MODULAR_TATEQUOT_COV_CURVE = prove
 (`!(k:A ring) m d w.
     field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d
     ==> ec_cov
          (ec_velu (modular_tatebase k m) (modular_toricgroup k m w d))
          (modular_tatequot_cov k w d) =
         modular_tatebase k (m * d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:(A#num)ring`
   (X_CHOOSE_THEN `h:A->A#num` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->A#num) w IN ring_carrier k1` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:(A#num)ring`; `m:num`; `d:num`; `(h:A->A#num) w`]
    MODULAR_TATEQUOT_COV_CURVE_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->A#num`; `k:A ring`; `k1:(A#num)ring`; `w:A`]
      RING_ORDER_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k1:(A#num)ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `k1:(A#num)ring`; `h:A->A#num`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `k1:(A#num)ring`; `h:A->A#num`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (laurent_field (k:A ring),laurent_field (k1:(A#num)ring))
     (laurent_coeffmap (k,k1) h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] MODULAR_TATEBASE_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m * d:num`] MODULAR_TATEBASE_FORM) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `d:num`] MODULAR_TATEQUOT_COV_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`]
    MODULAR_TORICGROUP_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k1:(A#num)ring`; `h:A->A#num`]
   (MATCH_MP MODULAR_TATEBASE_COEFFMAP (ASSUME
     `modular_tatebase (k:A ring) m =
      (laurent_field k,ring_1(laurent_field k),ring_0(laurent_field k),
       ring_0(laurent_field k),a4,a6)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k1:(A#num)ring`; `h:A->A#num`]
   (MATCH_MP MODULAR_TATEBASE_COEFFMAP (ASSUME
     `modular_tatebase (k:A ring) (m * d) =
      (laurent_field k,ring_1(laurent_field k),ring_0(laurent_field k),
       ring_0(laurent_field k),a4',a6')`))) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k1:(A#num)ring`; `h:A->A#num`]
   (MATCH_MP MODULAR_TATEQUOT_COV_COEFFMAP (ASSUME
     `modular_tatequot_cov (k:A ring) w d =
      (ring_of_num (laurent_field k) d,r,s,t)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `k1:(A#num)ring`; `h:A->A#num`; `m:num`; `w:A`;
                 `d:num`] MODULAR_TORICGROUP_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`laurent_field(k:A ring)`; `laurent_field(k1:(A#num)ring)`;
    `laurent_coeffmap (k:A ring,k1:(A#num)ring) h`]
   EC_COV_VELU_MONOMORPHIC_DESCENT) THEN
  ASM_REWRITE_TAC[RING_0; RING_1; IN_EC_COVS; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Section 6: the quotient of the Tate curve by the group of the toric       *)
(* points of the powers of w, and the invariant of a quotient by a subgroup  *)
(* of d elements over a field under the Laurent series.                      *)
(* ------------------------------------------------------------------------- *)

(* The invariant of the Tate curve at the level m is j(q^m), and so is the   *)
(* invariant of the quotient at the level m by the group of w of order d,    *)
(* with m d in the place of m.                                               *)

let MODULAR_TATEBASE_JINV = prove
 (`!(k:A ring) m.
     field k /\ ~(m = 0)
     ==> ec_jinv(modular_tatebase k m) = laurent_qexpand k m (modular_jq k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_tatebase] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) m`;
    `ring_1(laurent_field (k:A ring))`; `ring_0(laurent_field (k:A ring))`;
    `ring_0(laurent_field (k:A ring))`;
    `laurent_ofint (k:A ring) modular_tatea4`;
    `laurent_ofint (k:A ring) modular_tatea6`]
    EC_JINV_MAP_FIELD) THEN
  ASM_SIMP_TAC[RING_0; RING_1; LAURENT_OFINT_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM modular_tatelaurent] THEN
  ASM_SIMP_TAC[MODULAR_TATELAURENT_JINV]);;

let MODULAR_TORICGROUP_VELU_JINV = prove
 (`!(k:A ring) m d w.
     field k /\ ~(m = 0) /\ ~(d = 0) /\
     w IN ring_carrier k /\ ring_order k w = d
     ==> ec_jinv(ec_velu (modular_tatebase k m)
                         (modular_toricgroup k m w d)) =
         laurent_qexpand k (m * d) (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`]
    MODULAR_TATEQUOT_COV_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m * d:num`] MODULAR_TATEBASE_JINV) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] MODULAR_TATEBASE_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `d:num`] MODULAR_TATEQUOT_COV_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] MODULAR_TATEBASE_ELLIPTIC) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `d:num`; `w:A`]
    MODULAR_TORICGROUP_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `ring_1(laurent_field (k:A ring))`; `ring_0(laurent_field (k:A ring))`;
    `ring_0(laurent_field (k:A ring))`;
    `a4:((1->num)->A)#((1->num)->A)->bool`;
    `a6:((1->num)->A)#((1->num)->A)->bool`;
    `modular_toricgroup (k:A ring) m w d`] VELU_NONSINGULAR_FIELD) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN REWRITE_TAC[ec_velu] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_COV_JINV THEN
  ASM_REWRITE_TAC[RING_0; RING_1; RING_OF_NUM]);;

let MODULAR_VELU_JINV_TATELAURENT = prove
 (`!(k:A ring) M zt (L:B ring)
    (j:(((1->num)->A)#((1->num)->A)->bool)->B) P d H.
      field k /\ ~(M = 0) /\ zt IN ring_carrier k /\ ring_order k zt = M /\
      field L /\ ring_homomorphism (laurent_field k,L) j /\
      P IN ec_points
            (L,ring_1 L,ring_0 L,ring_0 L,
             j (laurent_ofint k modular_tatea4),
             j (laurent_ofint k modular_tatea6)) /\
      (!n. group_pow
            (ec_group
              (L,ring_1 L,ring_0 L,ring_0 L,
               j (laurent_ofint k modular_tatea4),
               j (laurent_ofint k modular_tatea6))) P n = NONE <=>
           M divides n) /\
      (!n. ~(M divides n)
           ==> group_pow
                (ec_group
                  (L,ring_1 L,ring_0 L,ring_0 L,
                   j (laurent_ofint k modular_tatea4),
                   j (laurent_ofint k modular_tatea6))) P n =
               SOME(j (FST (modular_toricpoint k 1 (ring_pow k zt n))),
                    j (SND (modular_toricpoint k 1 (ring_pow k zt n))))) /\
      d divides M /\
      H subgroup_of
        ec_group
         (L,ring_1 L,ring_0 L,ring_0 L,
          j (laurent_ofint k modular_tatea4),
          j (laurent_ofint k modular_tatea6)) /\
      H HAS_SIZE d /\
      H SUBSET
        group_carrier
         (subgroup_generated
           (ec_group
             (L,ring_1 L,ring_0 L,ring_0 L,
              j (laurent_ofint k modular_tatea4),
              j (laurent_ofint k modular_tatea6))) {P})
      ==> ec_jinv
           (ec_velu
             (L,ring_1 L,ring_0 L,ring_0 L,
              j (laurent_ofint k modular_tatea4),
              j (laurent_ofint k modular_tatea6)) H) =
          j (laurent_qexpand k d (modular_jq k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  SUBGOAL_THEN
   `laurent_ofint (k:A ring) modular_tatea4 IN
    ring_carrier(laurent_field k) /\
    laurent_ofint k modular_tatea6 IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_OFINT_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_tatebase (k:A ring) 1 =
    (laurent_field k,ring_1(laurent_field k),ring_0(laurent_field k),
     ring_0(laurent_field k),laurent_ofint k modular_tatea4,
     laurent_ofint k modular_tatea6)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_TATEBASE_1; modular_tatelaurent]; ALL_TAC] THEN
  ABBREV_TAC `a4 = laurent_ofint (k:A ring) modular_tatea4` THEN
  ABBREV_TAC `a6 = laurent_ofint (k:A ring) modular_tatea6` THEN
  SUBGOAL_THEN
   `(j:(((1->num)->A)#((1->num)->A)->bool)->B) a4 IN ring_carrier L /\
    j a6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `ring_1(L:B ring)`; `ring_0(L:B ring)`; `ring_0(L:B ring)`;
    `(j:(((1->num)->A)#((1->num)->A)->bool)->B) a4`;
    `(j:(((1->num)->A)#((1->num)->A)->bool)->B) a6`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM(CONJUNCT1 th)]) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  ABBREV_TAC
   `G = ec_group (L:B ring,ring_1 L,ring_0 L,ring_0 L,
                  (j:(((1->num)->A)#((1->num)->A)->bool)->B) a4,j a6)` THEN
  SUBGOAL_THEN `group_element_order (G:((B#B)option)group) P = M`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:((B#B)option)group`; `P:(B#B)option`; `M:num`; `d:num`;
    `H:(B#B)option->bool`] CYCLIC_SUBGROUP_EQ_GENERATED_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(d:num) divides M` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(d = 0) /\ ~(e = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(d * e = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  SUBGOAL_THEN
   `group_pow G (P:(B#B)option) e IN group_carrier G /\
    group_element_order G (group_pow G P e) = d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_ELEMENT_ORDER_POW;
                 NUMBER_RULE `(e:num) divides d * e`] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:((B#B)option)group`; `group_pow G (P:(B#B)option) e`]
    FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{group_pow G (group_pow G (P:(B#B)option) e) n | n < d} =
    IMAGE (ec_map (j:(((1->num)->A)#((1->num)->A)->bool)->B))
          (modular_toricgroup k 1 (ring_pow k zt e) d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[modular_toricgroup; IMAGE_CLAUSES; ec_map; GSYM IMAGE_o] THEN
    ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
    SUBGOAL_THEN `{n:num | n < d} = 0 INSERT (1..d-1)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; IN_NUMSEG] THEN
      UNDISCH_TAC `~(d = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES] THEN ASM_REWRITE_TAC[CONJUNCT1 group_pow] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_NUMSEG; o_THM; EC_MAP_SOME] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL; RING_POW_POW] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [MULT_SYM] THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `1 <= n` THEN UNDISCH_TAC `n <= d - 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k (ring_pow k (zt:A) e) = d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `zt:A`; `e:num`] RING_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `d:num`; `ring_pow k (zt:A) e`]
    MODULAR_TORICGROUP_SUBGROUP) THEN
  ASM_SIMP_TAC[RING_POW; ARITH_EQ] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `L:B ring`;
    `j:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ring_1(laurent_field (k:A ring))`; `ring_0(laurent_field (k:A ring))`;
    `ring_0(laurent_field (k:A ring))`;
    `a4:((1->num)->A)#((1->num)->A)->bool`;
    `a6:((1->num)->A)#((1->num)->A)->bool`;
    `modular_toricgroup (k:A ring) 1 (ring_pow k zt e) d`]
    VELU_JINV_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `d:num`; `ring_pow k (zt:A) e`]
    MODULAR_TORICGROUP_VELU_JINV) THEN
  ASM_SIMP_TAC[RING_POW; ARITH_EQ; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tatequot_saved_interface;;
type_invention_error := mg_tatequot_saved_tie;;
