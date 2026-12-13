(* ========================================================================= *)
(* Velu's quotient curve E/G under maps of fields and changes of variables,  *)
(* and over fields that are not algebraically closed.                        *)
(*                                                                           *)
(* For a finite subgroup G of a Weierstrass curve E the quotient is Velu's   *)
(* curve ec_velu E G with the map phi_G = ec_velu_map E G. Its coefficients  *)
(* are a4 - 5 t and a6 - (a1^2 + 4 a2) t - 7 w for the sums t and w over     *)
(* G - {O} of g^x_Q and of x_Q g^x_Q - y_Q g^y_Q, where                      *)
(* g^x = 3 x^2 + 2 a2 x + a4 - a1 y and g^y = - (2 y + a1 x + a3).           *)
(*                                                                           *)
(* - Maps of fields. A homomorphism h of fields takes the quotient of E by   *)
(*   any set of points to the quotient of the image curve by the image set   *)
(*   (VELU_CURVE_MONOMORPHISM, VELU_JINV_MONOMORPHISM): the sums are sums    *)
(*   of polynomials in the coordinates. The map phi_G commutes with h        *)
(*   (VELU_MAP_MONOMORPHISM).                                                *)
(* - Changes of variables. A change of variables c multiplies g^y by u^-3    *)
(*   and takes g^x to u^-4 (g^x + s g^y) (EC_COV_VELU_TERMS). Over a finite  *)
(*   set that is closed under negation the sums of g^y_Q and of x_Q g^y_Q    *)
(*   vanish, since Q and -Q give opposite terms and g^y_Q = 0 when Q = -Q    *)
(*   (VELU_VGY_SUMS_ZERO; the pairing is RING_SUM_INVOLUTION_ZERO, which     *)
(*   holds in every characteristic). So t becomes u^-4 t and w becomes       *)
(*   u^-6 (w - r t) (VELU_SUMS_COV), and the quotient of the changed curve   *)
(*   by the moved set is the changed quotient (VELU_CURVE_COV,               *)
(*   VELU_JINV_COV). The map phi_G commutes with c (VELU_MAP_COV).           *)
(* - Fields that are not algebraically closed. If k embeds into an           *)
(*   algebraically closed field then E/G is nonsingular and phi_G is a       *)
(*   homomorphism of groups, because both statements can be read off after   *)
(*   the embedding (VELU_NONSINGULAR_EMBEDDED, VELU_MAP_HOM_EMBEDDED). An    *)
(*   algebraic closure gives them for every field (VELU_NONSINGULAR_FIELD,   *)
(*   VELU_MAP_HOM_FIELD; also VELU_MAP_CURVE_FIELD and, for the group of     *)
(*   E/G, VELU_GROUP_FIELD).                                                 *)
(* - Towers. For finite subgroups G inside H the quotient of E/G by the      *)
(*   image of H has the invariant of E/H (VELU_COMPOSE_JINV, over an         *)
(*   algebraically closed field), and the image of H is a subgroup of        *)
(*   #H / #G elements, cyclic if H is (VELU_MAP_IMAGE_SUBGROUP).             *)
(*                                                                           *)
(* The file starts with general lemmas: on the base change of points         *)
(* (ec_map) and on the invariant under maps of fields and changes of         *)
(* variables; on ring sums (RING_SUM_INVOLUTION_ZERO,                        *)
(* RING_SUM_LINEAR_COMBINATION); and on maps of groups that are              *)
(* homomorphisms after a monomorphism (GROUP_HOMOMORPHISM_PULLBACK).         *)
(* ========================================================================= *)

needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/isogkernel.ml";;

let veluquot_saved_interface = !the_interface;;
let veluquot_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Base change of points along a monomorphism of fields: a homomorphism of   *)
(* the groups of nonsingular points, whatever the discriminant, which        *)
(* commutes with powers.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_GROUP_POW = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 q n.
      field k /\ field k' /\ ring_monomorphism(k,k') h /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
      ==> group_pow (ec_group(k',h a1,h a2,h a3,h a4,h a6)) (ec_map h q) n =
          ec_map h (group_pow (ec_group(k,a1,a2,a3,a4,a6)) q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k' /\ h a2 IN ring_carrier k' /\
    h a3 IN ring_carrier k' /\ h a4 IN ring_carrier k' /\
    h a6 IN ring_carrier k'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ec_curve(k,a1,a2,a3,a4,a6)
          (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (q:(A#A)option) j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (q:(A#A)option) j IN
      group_carrier(ec_group(k,a1,a2,a3,a4,a6))`
    MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW]; ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(k,a1,a2,a3,a4,a6) (q:(A#A)option)` ASSUME_TAC THENL
   [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    UNDISCH_TAC `(q:(A#A)option) IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))`
    THEN ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; EC_GROUP; ec_map; EC_ADD_MAP]);;

let EC_MAP_GROUP_HOMOMORPHISM_ALL = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ field k' /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> group_homomorphism(ec_group(k,a1,a2,a3,a4,a6),
                               ec_group(k',h a1,h a2,h a3,h a4,h a6))
                              (ec_map h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k' /\ h a2 IN ring_carrier k' /\
    h a3 IN ring_carrier k' /\ h a4 IN ring_carrier k' /\
    h a6 IN ring_carrier k'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_points(k,a1,a2,a3,a4,a6) p
        ==> ec_points(k',h a1,h a2,h a3,h a4,h a6) (ec_map (h:A->B) p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
    CONJ_TAC THENL [REWRITE_TAC[ec_points]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[EC_POINTS_IMP_CURVE; ec_curve]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier k' /\ h y IN ring_carrier k'`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `ec_points(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` THEN
    REWRITE_TAC[ec_points; ec_curve] THEN ASM_REWRITE_TAC[] THEN
    FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
     `ring_add k (ring_pow k y 2)
        (ring_add k (ring_mul k a1 (ring_mul k x y)) (ring_mul k a3 y)) =
      ring_add k (ring_pow k x 3)
        (ring_add k (ring_mul k a2 (ring_pow k x 2))
                    (ring_add k (ring_mul k a4 x) (a6:A))) /\
      ~(ring_add k (ring_mul k (ring_of_num k 2) y)
                   (ring_add k (ring_mul k a1 x) a3) = ring_0 k /\
        ring_mul k a1 y =
        ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                   (ring_add k (ring_mul k (ring_of_num k 2)
                                           (ring_mul k a2 x)) a4))`))
     `ring_monomorphism(k,k') (h:A->B)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_homomorphism; EC_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REWRITE_TAC[IN] THEN
  ASM_SIMP_TAC[ec_map; EC_NEG_MAP; EC_ADD_MAP; EC_POINTS_IMP_CURVE]);;

(* ------------------------------------------------------------------------- *)
(* The invariant j under a ring homomorphism (unit discriminant), under a    *)
(* homomorphism out of a field and under a change of variables (any          *)
(* discriminant, with the convention x / 0 = 0 of ring_div).                 *)
(* ------------------------------------------------------------------------- *)

let EC_JINV_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ring_unit k (ec_disc(k,a1,a2,a3,a4,a6))
        ==> ec_jinv(k',h a1,h a2,h a3,h a4,h a6) =
            h(ec_jinv(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_c4(k:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) IN ring_carrier k /\
    ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    (h:A->B)(ec_c4(k,a1,a2,a3,a4,a6)) =
    ec_c4(k':B ring,h a1,h a2,h a3,h a4,h a6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC;
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th [])];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ec_jinv; ring_div; EC_DISC_MAP] THEN
  ASM_SIMP_TAC[ISPECL [`k:A ring`; `k':B ring`] RING_HOMOMORPHISM_MUL_INV;
               ISPECL [`k:A ring`; `k':B ring`] RING_HOMOMORPHISM_POW;
               RING_POW]);;

let EC_JINV_MAP_FIELD = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_jinv(k',h a1,h a2,h a3,h a4,h a6) =
            h(ec_jinv(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_jinv; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  CONV_TAC SYM_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
  REWRITE_TAC[]);;

let EC_COV_JINV_ALL = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_jinv(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ec_jinv(f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ec_disc(f:A ring,a1,a2,a3,a4,a6) = ring_0 f` THENL
   [ALL_TAC; ASM_SMT_TAC[EC_COV_JINV]] THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_c4(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_cov] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ec_jinv] THEN
  SUBGOAL_THEN
   `ring_mul f (ec_c4(f:A ring,a1,a2,a3,a4,a6)) (ring_inv f (ring_pow f u 4))
    IN ring_carrier f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_0; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_INV; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* A change of variables under a monomorphism h of fields: the image is a    *)
(* change of variables, takes the image curve to the image of the changed    *)
(* curve, and its map on points commutes with ec_map h.                      *)
(* ------------------------------------------------------------------------- *)

let EC_COV_MONOMORPHIC_IMAGE = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\ ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        (u,r,s,t) IN ec_covs k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> h u IN ring_carrier l /\ ~(h u = ring_0 l) /\
            h r IN ring_carrier l /\ h s IN ring_carrier l /\
            h t IN ring_carrier l /\
            ec_cov(l,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
            (l,h b1,h b2,h b3,h b4,h b6) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> ec_cov_point l (h u,h r,h s,h t) (SOME(h x,h y)) =
                       ec_map h (ec_cov_point k (u,r,s,t) (SOME(x,y))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    UNDISCH_TAC
     `ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
      (k:A ring,b1:A,b2:A,b3:A,b4:A,b6:A)` THEN
    REWRITE_TAC[ec_cov; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
      (ASSUME `field(k:A ring)`)
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_cov_point; ec_map; option_INJ; PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
      (ASSUME `field(k:A ring)`)
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A power x^n lies in the cyclic subgroup generated by x^m, for m dividing  *)
(* the order of x, exactly when m divides n.                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_IN_SUBGROUP_GENERATED_POW = prove
 (`!G (x:A) m n.
     x IN group_carrier G /\ m divides group_element_order G x
     ==> (group_pow G x n IN
          group_carrier(subgroup_generated G {group_pow G x m}) <=>
          m divides n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; GROUP_POW] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV; GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL; GROUP_ZPOW_EQ] THEN
  REWRITE_TAC[num_divides] THEN
  SPEC_TAC(`&(group_element_order G (x:A)):int`,`N:int`) THEN
  SPEC_TAC(`&m:int`,`a:int`) THEN SPEC_TAC(`&n:int`,`b:int`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
    EXISTS_TAC `z:int` THEN ASM_REWRITE_TAC[INT_CONG_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* More on ec_map: only O goes to O; a monomorphism is one to one on the     *)
(* points of a curve and reflects the equation of the curve.                 *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_NONE_IFF = prove
 (`!(h:A->B) p. ec_map h p = NONE <=> p = NONE`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
              GSYM option_DISTINCT]);;

let EC_MAP_INJECTIVE_ON_CURVE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p q.
        ring_monomorphism(k,k') h /\
        ec_curve(k,a1,a2,a3,a4,a6) p /\ ec_curve(k,a1,a2,a3,a4,a6) q /\
        ec_map h p = ec_map h q
        ==> p = q`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
              option_DISTINCT; option_INJ; PAIR_EQ; ring_monomorphism] THEN
  MESON_TAC[]);;

let EC_CURVE_MAP_REFLECT = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ec_curve(k',h a1,h a2,h a3,h a4,h a6) (SOME(h x,h y))
        ==> ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
   `ring_add k (ring_pow k y 2)
      (ring_add k (ring_mul k a1 (ring_mul k x y)) (ring_mul k a3 y)) =
    ring_add k (ring_pow k x 3)
      (ring_add k (ring_mul k a2 (ring_pow k x 2))
                  (ring_add k (ring_mul k a4 x) (a6:A)))`))
   `ring_monomorphism(k,k') (h:A->B)` THEN
  DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* More on changes of variables: only O goes to O; the map on points is one  *)
(* to one on the points of a curve; the coordinates of the image.            *)
(* ------------------------------------------------------------------------- *)

let EC_COV_POINT_NONE_IFF = prove
 (`!(f:A ring) u r s t p. ec_cov_point f (u,r,s,t) p = NONE <=> p = NONE`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
              option_DISTINCT; GSYM option_DISTINCT]);;

let EC_COV_POINT_INJECTIVE = prove
 (`!f a1 a2 a3 a4 a6 u r s t (p:(A#A)option) q.
        field f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        ec_cov_point f (u,r,s,t) p = ec_cov_point f (u,r,s,t) q
        ==> p = q`,
  REPLICATE_TAC 10 GEN_TAC THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM; ec_cov_point; option_DISTINCT;
                GSYM option_DISTINCT];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_cov_point; option_DISTINCT; GSYM option_DISTINCT];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x2:A`; `y2:A`] THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `ec_uncov_point f (u:A,r:A,s:A,t:A)` o
    check (fun th -> is_eq(concl th) &&
                     type_of(lhs(concl th)) = `:(A#A)option`)) THEN
  ASM_SIMP_TAC[EC_COV_UNCOV]);;

let EC_COV_POINT_COORDS = prove
 (`!(f:A ring) u r s t p.
        ~(p = NONE)
        ==> ~(ec_cov_point f (u,r,s,t) p = NONE) /\
            FST(ec_coords(ec_cov_point f (u,r,s,t) p)) =
            ring_div f (ring_sub f (FST(ec_coords p)) r) (ring_pow f u 2) /\
            SND(ec_coords(ec_cov_point f (u,r,s,t) p)) =
            ring_div f
             (ring_sub f
               (ring_sub f (SND(ec_coords p))
                 (ring_mul f s (ring_sub f (FST(ec_coords p)) r))) t)
             (ring_pow f u 3)`,
  REPLICATE_TAC 5 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_cov_point; ec_coords]);;

(* ------------------------------------------------------------------------- *)
(* A map between groups that becomes a homomorphism after a monomorphism     *)
(* of the target is a homomorphism.                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_PULLBACK = prove
 (`!(G:A group) (H:B group) (G':C group) (H':D group) i j f f'.
        group_homomorphism(G,G') i /\ group_monomorphism(H,H') j /\
        group_homomorphism(G',H') f' /\
        (!x. x IN group_carrier G
             ==> f x IN group_carrier H /\ j(f x) = f'(i x))
        ==> group_homomorphism(G,H) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj"))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt")))) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Ring sums: splitting off one term; a sum over a finite set with an        *)
(* involution i such that f(i x) = - f(x), and f(x) = 0 at the fixed points  *)
(* of i, is zero (in every characteristic); a sum of pointwise linear        *)
(* combinations of four functions.                                           *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_DELETE_ADD = prove
 (`!r (f:K->A) s a.
        FINITE s /\ a IN s /\ f a IN ring_carrier r
        ==> ring_sum r s f = ring_add r (f a) (ring_sum r (s DELETE a) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s = (a:K) INSERT (s DELETE a)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_DELETE; IN_DELETE]);;

let RING_SUM_INVOLUTION_ZERO = prove
 (`!r (i:K->K) (f:K->A) s.
        FINITE s /\
        (!x. x IN s
             ==> i x IN s /\ i(i x) = x /\ f x IN ring_carrier r /\
                 f(i x) = ring_neg r (f x)) /\
        (!x. x IN s /\ i x = x ==> f x = ring_0 r)
        ==> ring_sum r s f = ring_0 r`,
  REPLICATE_TAC 4 GEN_TAC THEN
  WF_INDUCT_TAC `CARD(s:K->bool)` THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "fix"))) THEN
  ASM_CASES_TAC `s:K->bool = {}` THENL
   [ASM_REWRITE_TAC[RING_SUM_CLAUSES]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:K` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `!t. t SUBSET s /\ ~(t = s) /\ (!x:K. x IN t ==> i x IN t)
        ==> ring_sum r t (f:K->A) = ring_0 r`
  (LABEL_TAC "sub") THENL
   [X_GEN_TAC `t:K->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `t:K->bool`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SMT_TAC[SUBSET];
    REMOVE_THEN "ih" (K ALL_TAC)] THEN
  USE_THEN "inv" (MP_TAC o SPEC `a:K`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:K->A`; `s:K->bool`; `a:K`]
    RING_SUM_DELETE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `(i:K->K) a = a` THENL
   [USE_THEN "fix" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "sub" (MP_TAC o SPEC `s DELETE (a:K)`) THEN
    ANTS_TAC THENL
     [REMOVE_THEN "sub" (K ALL_TAC) THEN REPEAT CONJ_TAC THENL
       [SET_TAC[];
        UNDISCH_TAC `(a:K) IN s` THEN SET_TAC[];
        REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[]];
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RING_ADD_LZERO; RING_0]];
    MP_TAC(ISPECL [`r:A ring`; `f:K->A`; `s DELETE (a:K)`; `(i:K->K) a`]
      RING_SUM_DELETE_ADD) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_NEG] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `(s DELETE (a:K)) DELETE (i a)`) THEN
    ANTS_TAC THENL
     [REMOVE_THEN "sub" (K ALL_TAC) THEN REPEAT CONJ_TAC THENL
       [SET_TAC[];
        UNDISCH_TAC `(a:K) IN s` THEN SET_TAC[];
        REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[]];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_NEG; RING_ADD_RNEG]]]);;

let RING_SUM_LINEAR_COMBINATION = prove
 (`!r (f1:K->A) f2 f3 f4 e c1 c2 c3 c4 s.
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
        c3 IN ring_carrier r /\ c4 IN ring_carrier r /\
        FINITE s /\
        (!x. x IN s
             ==> f1 x IN ring_carrier r /\ f2 x IN ring_carrier r /\
                 f3 x IN ring_carrier r /\ f4 x IN ring_carrier r /\
                 e x = ring_add r (ring_mul r c1 (f1 x))
                        (ring_add r (ring_mul r c2 (f2 x))
                          (ring_add r (ring_mul r c3 (f3 x))
                                      (ring_mul r c4 (f4 x)))))
        ==> ring_sum r s e =
            ring_add r (ring_mul r c1 (ring_sum r s f1))
             (ring_add r (ring_mul r c2 (ring_sum r s f2))
               (ring_add r (ring_mul r c3 (ring_sum r s f3))
                           (ring_mul r c4 (ring_sum r s f4))))`,
  let lemma = prove
   (`!r c1 c2 c3 c4 x1 x2 x3 x4 s1 s2 s3 s4:A.
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
        c3 IN ring_carrier r /\ c4 IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        x3 IN ring_carrier r /\ x4 IN ring_carrier r /\
        s1 IN ring_carrier r /\ s2 IN ring_carrier r /\
        s3 IN ring_carrier r /\ s4 IN ring_carrier r
        ==> ring_add r
             (ring_add r (ring_mul r c1 x1)
               (ring_add r (ring_mul r c2 x2)
                 (ring_add r (ring_mul r c3 x3) (ring_mul r c4 x4))))
             (ring_add r (ring_mul r c1 s1)
               (ring_add r (ring_mul r c2 s2)
                 (ring_add r (ring_mul r c3 s3) (ring_mul r c4 s4)))) =
            ring_add r (ring_mul r c1 (ring_add r x1 s1))
             (ring_add r (ring_mul r c2 (ring_add r x2 s2))
               (ring_add r (ring_mul r c3 (ring_add r x3 s3))
                           (ring_mul r c4 (ring_add r x4 s4))))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (fun th -> REMOVE_THEN "ih" (fun ih -> ASSUME_TAC(MP ih th)))) THEN
  SUBGOAL_THEN `(e:K->A) a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Maps of fields: Velu's sums, the quotient curve and its invariant, for    *)
(* any set of points (the sums over an infinite support are zero on both     *)
(* sides).                                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_TERMS_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 q.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) q /\ ~(q = NONE)
        ==> ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q) IN ring_carrier k /\
            ring_sub k
             (ring_mul k (FST(ec_coords q))
                         (ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)))
             (ring_mul k (SND(ec_coords q))
                         (ec_vgy(k,a1,a2,a3,a4,a6) (ec_coords q)))
            IN ring_carrier k /\
            ec_vgx(k',h a1,h a2,h a3,h a4,h a6) (ec_coords(ec_map h q)) =
            h(ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)) /\
            ring_sub k'
             (ring_mul k' (FST(ec_coords(ec_map h q)))
                (ec_vgx(k',h a1,h a2,h a3,h a4,h a6) (ec_coords(ec_map h q))))
             (ring_mul k' (SND(ec_coords(ec_map h q)))
                (ec_vgy(k',h a1,h a2,h a3,h a4,h a6)
                       (ec_coords(ec_map h q)))) =
            h(ring_sub k
               (ring_mul k (FST(ec_coords q))
                           (ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)))
               (ring_mul k (SND(ec_coords q))
                           (ec_vgy(k,a1,a2,a3,a4,a6) (ec_coords q))))`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_coords;
              ec_map; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_vgx; ec_vgy] THEN REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th [])]);;

let VELU_SUMS_MONOMORPHISM = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 (g:(A#A)option->bool).
        ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        (!q. q IN g ==> ec_curve(k,a1,a2,a3,a4,a6) q)
        ==> ec_velu_t (k',h a1,h a2,h a3,h a4,h a6) (IMAGE (ec_map h) g) =
            h(ec_velu_t (k,a1,a2,a3,a4,a6) g) /\
            ec_velu_w (k',h a1,h a2,h a3,h a4,h a6) (IMAGE (ec_map h) g) =
            h(ec_velu_w (k,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (h:A->B)) g DELETE NONE =
    IMAGE (ec_map h) (g DELETE NONE)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE] THEN
    MESON_TAC[EC_MAP_NONE_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:(B#B)option->B.
        ring_sum k' (IMAGE (ec_map (h:A->B)) (g DELETE NONE)) w =
        ring_sum k' (g DELETE NONE) (w o ec_map h)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_IMAGE THEN
    REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_MAP_INJECTIVE_ON_CURVE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `k':B ring`; `h:A->B`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g DELETE NONE
        ==> ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q) IN ring_carrier k /\
            ring_sub k
             (ring_mul k (FST(ec_coords q))
                         (ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)))
             (ring_mul k (SND(ec_coords q))
                         (ec_vgy(k,a1,a2,a3,a4,a6) (ec_coords q)))
            IN ring_carrier k /\
            ec_vgx(k',h a1,h a2,h a3,h a4,h a6)
                  (ec_coords(ec_map (h:A->B) q)) =
            h(ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)) /\
            ring_sub k'
             (ring_mul k' (FST(ec_coords(ec_map h q)))
                (ec_vgx(k',h a1,h a2,h a3,h a4,h a6) (ec_coords(ec_map h q))))
             (ring_mul k' (SND(ec_coords(ec_map h q)))
                (ec_vgy(k',h a1,h a2,h a3,h a4,h a6)
                       (ec_coords(ec_map h q)))) =
            h(ring_sub k
               (ring_mul k (FST(ec_coords q))
                           (ec_vgx(k,a1,a2,a3,a4,a6) (ec_coords q)))
               (ring_mul k (SND(ec_coords q))
                           (ec_vgy(k,a1,a2,a3,a4,a6) (ec_coords q))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_VELU_TERMS_MAP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_t; ec_velu_w] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  W(fun (asl,w) ->
     MP_TAC(ISPECL [rand(rand(rand w)); `g DELETE (NONE:(A#A)option)`]
       (MATCH_MP RING_MONOMORPHISM_SUM
         (ASSUME `ring_monomorphism(k,k') (h:A->B)`)))) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

let VELU_CURVE_MONOMORPHISM = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 (g:(A#A)option->bool).
      field k /\ field k' /\ ring_homomorphism(k,k') h /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      g SUBSET group_carrier(ec_group(k,a1,a2,a3,a4,a6))
      ==> ec_velu (k',h a1,h a2,h a3,h a4,h a6) (IMAGE (ec_map h) g) =
          (k',h a1,h a2,h a3,
           h(ec_velu_a4 (k,a1,a2,a3,a4,a6) g),
           h(ec_velu_a6 (k,a1,a2,a3,a4,a6) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k,k') (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k':B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`] VELU_SUMS_MONOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `g SUBSET group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET] THEN REWRITE_TAC[IN] THEN
    MESON_TAC[EC_POINTS_IMP_CURVE];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_t(k,a1,a2,a3,a4,a6) g IN ring_carrier k /\
    ec_velu_w(k:A ring,a1,a2,a3,a4,a6) g IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu; PAIR_EQ; ec_velu_a4; ec_velu_a6] THEN
  CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  RING_HOMOMORPHISM_IMAGE_TAC
   (ASSUME `ring_homomorphism(k,k') (h:A->B)`) []);;

let VELU_JINV_MONOMORPHISM = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 (g:(A#A)option->bool).
      field k /\ field k' /\ ring_homomorphism(k,k') h /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      g SUBSET group_carrier(ec_group(k,a1,a2,a3,a4,a6))
      ==> ec_jinv(ec_velu (k',h a1,h a2,h a3,h a4,h a6) (IMAGE (ec_map h) g)) =
          h(ec_jinv(ec_velu (k,a1,a2,a3,a4,a6) g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k':B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`] VELU_CURVE_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_velu] THEN MATCH_MP_TAC EC_JINV_MAP_FIELD THEN
  ASM_SIMP_TAC[VMD_VELU_COEFFS]);;

(* ------------------------------------------------------------------------- *)
(* Maps of fields: Velu's map of a finite subgroup commutes with a           *)
(* monomorphism of fields.                                                   *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_MONOMORPHISM = prove
 (`!(K:A ring) (k:B ring) e a1 a2 a3 a4 a6 g p.
        field K /\ field k /\ ring_monomorphism (K,k) e /\
        a1 IN ring_carrier K /\ a2 IN ring_carrier K /\
        a3 IN ring_carrier K /\ a4 IN ring_carrier K /\
        a6 IN ring_carrier K /\
        g subgroup_of ec_group (K,a1,a2,a3,a4,a6) /\ FINITE g /\
        p IN group_carrier (ec_group (K,a1,a2,a3,a4,a6))
        ==> ec_velu_map (k,e a1,e a2,e a3,e a4,e a6)
             (IMAGE (ec_map e) g) (ec_map e p) =
            ec_map e (ec_velu_map (K,a1,a2,a3,a4,a6) g p)`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x:(A#A)option. x IN g ==> x IN ec_points (k,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(A#A)option) IN ec_points (k,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(p:(A#A)option) IN group_carrier (ec_group (k,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(A#A)option. x IN ec_points (k,a1,a2,a3,a4,a6)
                    ==> ec_curve (k,a1,a2,a3,a4,a6) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN; EC_POINTS_IMP_CURVE]; ALL_TAC] THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN g` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ec_curve (k:A ring,a1,a2,a3,a4,a6) x /\
          ec_curve (k,a1,a2,a3,a4,a6) y /\
          ec_map (e:A->B) x = ec_map e y
          ==> x = y`
  ASSUME_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
     [MATCH_MP_TAC option_INDUCT THEN
      REWRITE_TAC[FORALL_PAIR_THM; ec_map; option_DISTINCT];
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN
      MATCH_MP_TAC option_INDUCT THEN
      REWRITE_TAC[FORALL_PAIR_THM; ec_map; option_DISTINCT; option_INJ;
                  PAIR_EQ; ec_curve] THEN
      UNDISCH_TAC `ring_monomorphism (k,l) (e:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_map (e:A->B) p IN IMAGE (ec_map e) g <=> p IN g`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `p:(A#A)option = x` (fun th -> ASM_REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_map] THEN
  ASM_CASES_TAC `(p:(A#A)option) IN g` THEN ASM_REWRITE_TAC[ec_map] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; ec_velu_px; ec_velu_py] THEN
  SUBGOAL_THEN
   `!(pr:A#A->A) (pr':B#B->B).
        (!x y. pr' ((e:A->B) x,e y) = e (pr (x,y))) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> pr (x,y) IN ring_carrier k)
        ==> ring_add l (pr' (ec_coords (ec_map e p)))
             (ring_sum l (IMAGE (ec_map e) g DELETE NONE)
               (\q. ring_sub l
                     (pr' (ec_coords
                       (ec_add (l,e a1,e a2,e a3,e a4,e a6)
                               (ec_map e p) q)))
                     (pr' (ec_coords q)))) =
            e (ring_add k (pr (ec_coords p))
                (ring_sum k (g DELETE NONE)
                  (\q. ring_sub k
                        (pr (ec_coords (ec_add (k,a1,a2,a3,a4,a6) p q)))
                        (pr (ec_coords q)))))`
  (fun th ->
    MP_TAC(ISPECL [`FST:A#A->A`; `FST:B#B->B`] th) THEN
    MP_TAC(ISPECL [`SND:A#A->A`; `SND:B#B->B`] th)) THENL
   [ALL_TAC; REWRITE_TAC[FST; SND] THEN SIMP_TAC[]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. ec_curve (k:A ring,a1,a2,a3,a4,a6) R /\ ~(R = NONE)
        ==> (pr:A#A->A) (ec_coords R) IN ring_carrier k /\
            (pr':B#B->B) (ec_coords (ec_map (e:A->B) R)) =
            e (pr (ec_coords R))`
  (LABEL_TAC "cr") THENL
   [MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM; ec_curve; ec_coords; ec_map;
                option_DISTINCT] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p:(A#A)option = NONE)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((p:(A#A)option) IN g)` THEN
    ASM_CASES_TAC `p:(A#A)option = NONE` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN g /\ ~(Q = NONE)
        ==> ec_curve (k:A ring,a1,a2,a3,a4,a6) Q /\
            ec_curve (k,a1,a2,a3,a4,a6)
             (ec_add (k,a1,a2,a3,a4,a6) p Q) /\
            ~(ec_add (k,a1,a2,a3,a4,a6) p Q = NONE)`
  (LABEL_TAC "qf") THENL
   [X_GEN_TAC `Q:(A#A)option` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(Q:(A#A)option) IN ec_points (k,a1,a2,a3,a4,a6)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`ec_group (k:A ring,a1,a2,a3,a4,a6)`;
                     `p:(A#A)option`; `Q:(A#A)option`] GROUP_MUL) THEN
      ASM_SIMP_TAC[EC_GROUP];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`ec_group (k:A ring,a1,a2,a3,a4,a6)`;
                     `p:(A#A)option`; `Q:(A#A)option`]
        GROUP_RINV_UNIQUE) THEN
      ASM_SIMP_TAC[EC_GROUP] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ec_group (k:A ring,a1,a2,a3,a4,a6)`;
                     `g:(A#A)option->bool`; `Q:(A#A)option`]
        IN_SUBGROUP_INV) THEN
      ASM_SIMP_TAC[EC_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:(A#A)option. ec_map (e:A->B) x = NONE <=> x = NONE`
  ASSUME_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM; ec_map; option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (e:A->B)) g DELETE NONE =
    IMAGE (ec_map e) (g DELETE NONE)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ring_sum (l:B ring) (IMAGE (ec_map (e:A->B)) (g DELETE NONE)) w =
        ring_sum l (g DELETE NONE) (w o ec_map e)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_IMAGE THEN
    REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `e:A->B`] RING_HOMOMORPHISM_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_SUM]) THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\q. ring_sub k
          ((pr:A#A->A) (ec_coords (ec_add (k,a1,a2,a3,a4,a6) p q)))
          (pr (ec_coords q))`;
    `g DELETE (NONE:(A#A)option)`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism (k,l) (e:A->B)`))) THEN
  ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "qf" (MP_TAC o SPEC `Q:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_DELETE; o_THM] THEN
  X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
  USE_THEN "qf" (MP_TAC o SPEC `Q:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `e:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `p:(A#A)option`; `Q:(A#A)option`] EC_ADD_MAP) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `e:A->B`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Changes of variables: the terms g^x and g^y at a point. A change of       *)
(* variables (u,r,s,t) multiplies g^y by u^-3 and takes g^x to               *)
(* u^-4 (g^x + s g^y); so the summand x g^x - y g^y of Velu's w becomes      *)
(* u^-6 (x g^x - y g^y - r g^x + 2 s x g^y + (t - 2 r s) g^y). The second    *)
(* lemma writes both as combinations of g^x, g^y, x g^y and x g^x - y g^y    *)
(* with constant coefficients.                                               *)
(* ------------------------------------------------------------------------- *)

let EC_COV_VELU_TERMS = prove
 (`!f a1 a2 a3 a4 a6 u r s t x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_vgy (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                   (ec_coords(ec_cov_point f (u,r,s,t) (SOME(x,y)))) =
            ring_div f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) (ring_pow f u 3) /\
            ec_vgx (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                   (ec_coords(ec_cov_point f (u,r,s,t) (SOME(x,y)))) =
            ring_div f
             (ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                         (ring_mul f s (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))))
             (ring_pow f u 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ec_cov_point; ec_coords; ec_vgx; ec_vgy] THEN
  CONJ_TAC THEN COV_RING_TAC);;

let EC_COV_VELU_SUMMANDS = prove
 (`!f a1 a2 a3 a4 a6 u r s t (q:(A#A)option).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\ ~(q = NONE)
        ==> ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q) IN ring_carrier f /\
            ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q) IN ring_carrier f /\
            ring_mul f (FST(ec_coords q))
                       (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q))
            IN ring_carrier f /\
            ring_sub f
             (ring_mul f (FST(ec_coords q))
                         (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
             (ring_mul f (SND(ec_coords q))
                         (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)))
            IN ring_carrier f /\
            ec_vgx (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                   (ec_coords(ec_cov_point f (u,r,s,t) q)) =
            ring_add f
             (ring_mul f (ring_inv f (ring_pow f u 4))
                (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
             (ring_add f
               (ring_mul f (ring_mul f s (ring_inv f (ring_pow f u 4)))
                  (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)))
               (ring_add f
                 (ring_mul f (ring_0 f)
                    (ring_mul f (FST(ec_coords q))
                       (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q))))
                 (ring_mul f (ring_0 f)
                    (ring_sub f
                      (ring_mul f (FST(ec_coords q))
                         (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
                      (ring_mul f (SND(ec_coords q))
                         (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q))))))) /\
            ring_sub f
             (ring_mul f (FST(ec_coords(ec_cov_point f (u,r,s,t) q)))
                (ec_vgx (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                        (ec_coords(ec_cov_point f (u,r,s,t) q))))
             (ring_mul f (SND(ec_coords(ec_cov_point f (u,r,s,t) q)))
                (ec_vgy (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                        (ec_coords(ec_cov_point f (u,r,s,t) q)))) =
            ring_add f
             (ring_mul f
                (ring_neg f (ring_mul f r (ring_inv f (ring_pow f u 6))))
                (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
             (ring_add f
               (ring_mul f
                  (ring_mul f
                    (ring_sub f t
                      (ring_mul f (ring_of_num f 2) (ring_mul f r s)))
                    (ring_inv f (ring_pow f u 6)))
                  (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)))
               (ring_add f
                 (ring_mul f
                    (ring_mul f (ring_mul f (ring_of_num f 2) s)
                                (ring_inv f (ring_pow f u 6)))
                    (ring_mul f (FST(ec_coords q))
                       (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q))))
                 (ring_mul f (ring_inv f (ring_pow f u 6))
                    (ring_sub f
                      (ring_mul f (FST(ec_coords q))
                         (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
                      (ring_mul f (SND(ec_coords q))
                         (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)))))))`,
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_curve; ec_coords] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ec_cov_point; ec_coords; ec_vgx; ec_vgy] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN COV_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Negation: g^y changes sign and vanishes at the points of order two. So    *)
(* over a finite set of points that is closed under negation the sums of     *)
(* g^y and of x g^y vanish.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_VGY_NEG = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_vgy(f,a1,a2,a3,a4,a6)
                  (ec_coords(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)))) =
            ring_neg f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) /\
            ring_mul f (FST(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)))))
              (ec_vgy(f,a1,a2,a3,a4,a6)
                     (ec_coords(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))))) =
            ring_neg f (ring_mul f x (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))) /\
            ec_vgy(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f /\
            (ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y)
             ==> ec_vgy(f,a1,a2,a3,a4,a6) (x,y) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_neg; ec_coords; ec_vgy; option_INJ; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [RING_TAC; RING_TAC; RING_CARRIER_TAC; RING_TAC]);;

let VELU_VGY_SUMS_ZERO = prove
 (`!f a1 a2 a3 a4 a6:A g.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        FINITE g /\
        (!q. q IN g
             ==> ec_curve(f,a1,a2,a3,a4,a6) q /\
                 ec_neg(f,a1,a2,a3,a4,a6) q IN g)
        ==> ring_sum f (g DELETE NONE)
              (\q. ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)) = ring_0 f /\
            ring_sum f (g DELETE NONE)
              (\q. ring_mul f (FST(ec_coords q))
                     (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q))) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:A. SOME(x,y) IN g
            ==> x IN ring_carrier f /\ y IN ring_carrier f /\
                ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) IN g /\
                ec_neg(f,a1,a2,a3,a4,a6)
                  (ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))) = SOME(x,y)`
  (LABEL_TAC "pt") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[EC_NEG_NEG] THEN
    UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_SUM_INVOLUTION_ZERO THEN
  EXISTS_TAC `ec_neg(f:A ring,a1,a2,a3,a4,a6)` THEN
  ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  (CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
   USE_THEN "pt" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
   (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
   MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `x:A`; `y:A`] EC_VGY_NEG) THEN
   ASM_REWRITE_TAC[] THENL
    [STRIP_TAC THEN ASM_SIMP_TAC[ec_coords; RING_MUL] THEN
     REWRITE_TAC[ec_neg; option_DISTINCT];
     DISCH_THEN(fun th ->
       ASM_SIMP_TAC[ec_coords; el 3 (CONJUNCTS th); RING_MUL_RZERO])]));;

(* ------------------------------------------------------------------------- *)
(* Changes of variables: Velu's sums over a finite set closed under          *)
(* negation, the quotient curve and its invariant.                           *)
(* ------------------------------------------------------------------------- *)

let VELU_SUMS_COV = prove
 (`!f a1 a2 a3 a4 a6 u r s t (g:(A#A)option->bool).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f /\
        FINITE g /\
        g SUBSET group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        (!p. p IN g ==> ec_neg (f,a1,a2,a3,a4,a6) p IN g)
        ==> ec_velu_t (ec_cov (f,a1,a2,a3,a4,a6) (u,r,s,t))
                      (IMAGE (ec_cov_point f (u,r,s,t)) g) =
            ring_div f (ec_velu_t (f,a1,a2,a3,a4,a6) g) (ring_pow f u 4) /\
            ec_velu_w (ec_cov (f,a1,a2,a3,a4,a6) (u,r,s,t))
                      (IMAGE (ec_cov_point f (u,r,s,t)) g) =
            ring_div f
             (ring_sub f (ec_velu_w (f,a1,a2,a3,a4,a6) g)
                         (ring_mul f r (ec_velu_t (f,a1,a2,a3,a4,a6) g)))
             (ring_pow f u 6)`,
  let ta = `\q:(A#A)option. ec_vgx(f:A ring,a1,a2,a3,a4,a6) (ec_coords q)`
  and tb = `\q:(A#A)option. ec_vgy(f:A ring,a1,a2,a3,a4,a6) (ec_coords q)`
  and tc =
   `\q:(A#A)option.
        ring_mul f (FST(ec_coords q))
                   (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (ec_coords q))`
  and td =
   `\q:(A#A)option.
        ring_sub f
         (ring_mul f (FST(ec_coords q))
                     (ec_vgx(f:A ring,a1,a2,a3,a4,a6) (ec_coords q)))
         (ring_mul f (SND(ec_coords q))
                     (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)))`
  and lemma1 = prove
   (`!f s i4 vt vw:A.
        s IN ring_carrier f /\ i4 IN ring_carrier f /\
        vt IN ring_carrier f /\ vw IN ring_carrier f
        ==> ring_add f (ring_mul f i4 vt)
             (ring_add f (ring_mul f (ring_mul f s i4) (ring_0 f))
               (ring_add f (ring_mul f (ring_0 f) (ring_0 f))
                           (ring_mul f (ring_0 f) vw))) =
            ring_mul f vt i4`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!f r s t i6 vt vw:A.
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f /\
        i6 IN ring_carrier f /\
        vt IN ring_carrier f /\ vw IN ring_carrier f
        ==> ring_add f (ring_mul f (ring_neg f (ring_mul f r i6)) vt)
             (ring_add f
               (ring_mul f
                 (ring_mul f
                   (ring_sub f t
                     (ring_mul f (ring_of_num f 2) (ring_mul f r s))) i6)
                 (ring_0 f))
               (ring_add f
                 (ring_mul f
                   (ring_mul f (ring_mul f (ring_of_num f 2) s) i6)
                   (ring_0 f))
                 (ring_mul f i6 vw))) =
            ring_mul f (ring_sub f vw (ring_mul f r vt)) i6`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let lin_tac cs lemma =
    W(fun (asl,w) -> MP_TAC(ISPECL
      ([`f:A ring`; ta; tb; tc; td; rand(lhand w)] @ cs @
       [`g DELETE (NONE:(A#A)option)`]) RING_SUM_LINEAR_COMBINATION)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
        RING_CARRIER_TAC; ASM_REWRITE_TAC[FINITE_DELETE];
        X_GEN_TAC `q:(A#A)option` THEN REWRITE_TAC[IN_DELETE; o_THM] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL
         [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
          `u:A`; `r:A`; `s:A`; `t:A`; `q:(A#A)option`]
         EC_COV_VELU_SUMMANDS) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ring_div] THEN MATCH_MP_TAC lemma THEN
    ASM_SIMP_TAC[RING_SUM; RING_INV; RING_POW] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:(A#A)option. q IN g ==> ec_curve(f,a1,a2,a3,a4,a6) q`
  (LABEL_TAC "crv") THENL
   [UNDISCH_TAC
     `g SUBSET group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET] THEN REWRITE_TAC[IN] THEN
    MESON_TAC[EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_VGY_SUMS_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `?b1 b2 b3 b4 b6:A.
        ec_cov (f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_cov; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_cov_point f (u:A,r,s,t)) g DELETE NONE =
    IMAGE (ec_cov_point f (u,r,s,t)) (g DELETE NONE)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE] THEN
    MESON_TAC[EC_COV_POINT_NONE_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:(A#A)option->A.
        ring_sum f (IMAGE (ec_cov_point f (u,r,s,t)) (g DELETE NONE)) w =
        ring_sum f (g DELETE NONE) (w o ec_cov_point f (u,r,s,t))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_IMAGE THEN
    REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_COV_POINT_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_t; ec_velu_w] THEN CONJ_TAC THENL
   [lin_tac
     [`ring_inv f (ring_pow f u 4):A`;
      `ring_mul f s (ring_inv f (ring_pow f u 4)):A`;
      `ring_0 f:A`; `ring_0 f:A`] lemma1;
    lin_tac
     [`ring_neg f (ring_mul f r (ring_inv f (ring_pow f u 6))):A`;
      `ring_mul f
        (ring_sub f t (ring_mul f (ring_of_num f 2) (ring_mul f r s)))
        (ring_inv f (ring_pow f u 6)):A`;
      `ring_mul f (ring_mul f (ring_of_num f 2) s)
                  (ring_inv f (ring_pow f u 6)):A`;
      `ring_inv f (ring_pow f u 6):A`] lemma2]);;

let VELU_CURVE_COV = prove
 (`!f a1 a2 a3 a4 a6 (c:A#A#A#A) (g:(A#A)option->bool).
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      c IN ec_covs f /\ FINITE g /\
      g SUBSET group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
      (!p. p IN g ==> ec_neg (f,a1,a2,a3,a4,a6) p IN g)
      ==> ec_velu (ec_cov (f,a1,a2,a3,a4,a6) c)
                  (IMAGE (ec_cov_point f c) g) =
          ec_cov (ec_velu (f,a1,a2,a3,a4,a6) g) c`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `g:(A#A)option->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `u:A`; `r:A`; `s:A`; `t:A`; `g:(A#A)option->bool`] VELU_SUMS_COV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_cov; ec_velu; ec_velu_a4; ec_velu_a6; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `ec_velu_t(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  MP_TAC THENL
   [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g`,`vw:A`) THEN
  SPEC_TAC(`ec_velu_t(f:A ring,a1,a2,a3,a4,a6) g`,`vt:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN COV_RING_TAC);;

let VELU_JINV_COV = prove
 (`!f a1 a2 a3 a4 a6 (c:A#A#A#A) (g:(A#A)option->bool).
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      c IN ec_covs f /\ FINITE g /\
      g SUBSET group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
      (!p. p IN g ==> ec_neg (f,a1,a2,a3,a4,a6) p IN g)
      ==> ec_jinv(ec_velu (ec_cov (f,a1,a2,a3,a4,a6) c)
                          (IMAGE (ec_cov_point f c) g)) =
          ec_jinv(ec_velu (f,a1,a2,a3,a4,a6) g)`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `g:(A#A)option->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `(u:A,r:A,s:A,t:A)`; `g:(A#A)option->bool`] VELU_CURVE_COV) THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_velu] THEN MATCH_MP_TAC EC_COV_JINV_ALL THEN
  ASM_SIMP_TAC[VMD_VELU_COEFFS]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables: Velu's map. The coordinates of the image point are  *)
(* affine in the coordinates of the point, and a change of variables is a    *)
(* homomorphism, so the sums over the group move termwise.                   *)
(* ------------------------------------------------------------------------- *)

let EC_COORDS_IN_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 (p:(A#A)option).
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
        ==> FST(ec_coords p) IN ring_carrier f /\
            SND(ec_coords p) IN ring_carrier f`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_curve; ec_coords] THEN
  SIMP_TAC[]);;

let VELU_MAP_COV = prove
 (`!f a1 a2 a3 a4 a6 (c:A#A#A#A) (g:(A#A)option->bool) p.
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
      c IN ec_covs f /\
      g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
      p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
      ==> ec_velu_map (ec_cov (f,a1,a2,a3,a4,a6) c)
            (IMAGE (ec_cov_point f c) g) (ec_cov_point f c p) =
          ec_cov_point f c (ec_velu_map (f,a1,a2,a3,a4,a6) g p)`,
  let dx =
   `\q:(A#A)option.
        ring_sub f (FST(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6) p q)))
                   (FST(ec_coords q))`
  and dy =
   `\q:(A#A)option.
        ring_sub f (SND(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6) p q)))
                   (SND(ec_coords q))`
  and lemma1 = prove
   (`!f u r s t x2 y2 x3 y3:A.
        field f /\ u IN ring_carrier f /\ ~(u = ring_0 f) /\
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        x3 IN ring_carrier f /\ y3 IN ring_carrier f
        ==> ring_sub f (ring_div f (ring_sub f x3 r) (ring_pow f u 2))
                       (ring_div f (ring_sub f x2 r) (ring_pow f u 2)) =
            ring_add f
             (ring_mul f (ring_inv f (ring_pow f u 2)) (ring_sub f x3 x2))
             (ring_add f (ring_mul f (ring_0 f) (ring_sub f y3 y2))
               (ring_add f (ring_mul f (ring_0 f) (ring_sub f x3 x2))
                           (ring_mul f (ring_0 f) (ring_sub f y3 y2)))) /\
            ring_sub f
             (ring_div f
               (ring_sub f
                 (ring_sub f y3 (ring_mul f s (ring_sub f x3 r))) t)
               (ring_pow f u 3))
             (ring_div f
               (ring_sub f
                 (ring_sub f y2 (ring_mul f s (ring_sub f x2 r))) t)
               (ring_pow f u 3)) =
            ring_add f
             (ring_mul f
               (ring_neg f (ring_mul f s (ring_inv f (ring_pow f u 3))))
               (ring_sub f x3 x2))
             (ring_add f
               (ring_mul f (ring_inv f (ring_pow f u 3)) (ring_sub f y3 y2))
               (ring_add f (ring_mul f (ring_0 f) (ring_sub f x3 x2))
                           (ring_mul f (ring_0 f) (ring_sub f y3 y2))))`,
    REPEAT STRIP_TAC THEN COV_RING_TAC)
  and lemma2 = prove
   (`!f u r x1 sx sy:A.
        field f /\ u IN ring_carrier f /\ ~(u = ring_0 f) /\
        r IN ring_carrier f /\ x1 IN ring_carrier f /\
        sx IN ring_carrier f /\ sy IN ring_carrier f
        ==> ring_add f (ring_div f (ring_sub f x1 r) (ring_pow f u 2))
             (ring_add f (ring_mul f (ring_inv f (ring_pow f u 2)) sx)
               (ring_add f (ring_mul f (ring_0 f) sy)
                 (ring_add f (ring_mul f (ring_0 f) sx)
                             (ring_mul f (ring_0 f) sy)))) =
            ring_div f (ring_sub f (ring_add f x1 sx) r) (ring_pow f u 2)`,
    REPEAT STRIP_TAC THEN COV_RING_TAC)
  and lemma3 = prove
   (`!f u r s t x1 y1 sx sy:A.
        field f /\ u IN ring_carrier f /\ ~(u = ring_0 f) /\
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        sx IN ring_carrier f /\ sy IN ring_carrier f
        ==> ring_add f
             (ring_div f
               (ring_sub f
                 (ring_sub f y1 (ring_mul f s (ring_sub f x1 r))) t)
               (ring_pow f u 3))
             (ring_add f
               (ring_mul f
                 (ring_neg f (ring_mul f s (ring_inv f (ring_pow f u 3))))
                 sx)
               (ring_add f (ring_mul f (ring_inv f (ring_pow f u 3)) sy)
                 (ring_add f (ring_mul f (ring_0 f) sx)
                             (ring_mul f (ring_0 f) sy)))) =
            ring_div f
             (ring_sub f
               (ring_sub f (ring_add f y1 sy)
                 (ring_mul f s (ring_sub f (ring_add f x1 sx) r))) t)
             (ring_pow f u 3)`,
    REPEAT STRIP_TAC THEN COV_RING_TAC) in
  let lin_tac cs =
    W(fun (asl,w) -> MP_TAC(ISPECL
      ([`f:A ring`; dx; dy; dx; dy; rand(rand(lhand w))] @ cs @
       [`g DELETE (NONE:(A#A)option)`]) RING_SUM_LINEAR_COMBINATION)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
        RING_CARRIER_TAC; ASM_REWRITE_TAC[FINITE_DELETE];
        X_GEN_TAC `q:(A#A)option` THEN REWRITE_TAC[o_THM] THEN
        DISCH_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `q:(A#A)option`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC] in
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `g:(A#A)option->bool`;
    `p:(A#A)option`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (p:(A#A)option)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(p:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[VME_EC_GROUP] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b1 b2 b3 b4 b6:A.
        ec_cov (f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_cov; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov_point f (u,r,s,t) p IN IMAGE (ec_cov_point f (u,r,s,t)) g <=>
    (p:(A#A)option) IN g`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `p:(A#A)option = x` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC EC_COV_POINT_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC
       [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `u:A`; `r:A`; `s:A`; `t:A`] THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_map] THEN
  ASM_CASES_TAC `(p:(A#A)option) IN g` THEN
  ASM_REWRITE_TAC[ec_cov_point] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `~(p:(A#A)option = NONE)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((p:(A#A)option) IN g)` THEN
    ASM_CASES_TAC `p:(A#A)option = NONE` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_cov_point f (u:A,r,s,t)) g DELETE NONE =
    IMAGE (ec_cov_point f (u,r,s,t)) (g DELETE NONE)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_IMAGE] THEN
    MESON_TAC[EC_COV_POINT_NONE_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:(A#A)option->A.
        ring_sum f (IMAGE (ec_cov_point f (u,r,s,t)) (g DELETE NONE)) w =
        ring_sum f (g DELETE NONE) (w o ec_cov_point f (u,r,s,t))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_IMAGE THEN
    REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_COV_POINT_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        q IN g DELETE NONE
        ==> ring_sub f (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                       (FST(ec_coords q)) IN ring_carrier f /\
            ring_sub f (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                       (SND(ec_coords q)) IN ring_carrier f /\
            ring_sub f
             (FST(ec_coords(ec_add (f,b1,b2,b3,b4,b6)
                             (ec_cov_point f (u,r,s,t) p)
                             (ec_cov_point f (u,r,s,t) q))))
             (FST(ec_coords(ec_cov_point f (u,r,s,t) q))) =
            ring_add f
             (ring_mul f (ring_inv f (ring_pow f u 2))
               (ring_sub f (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                           (FST(ec_coords q))))
             (ring_add f
               (ring_mul f (ring_0 f)
                 (ring_sub f (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                             (SND(ec_coords q))))
               (ring_add f
                 (ring_mul f (ring_0 f)
                   (ring_sub f
                     (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                     (FST(ec_coords q))))
                 (ring_mul f (ring_0 f)
                   (ring_sub f
                     (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                     (SND(ec_coords q)))))) /\
            ring_sub f
             (SND(ec_coords(ec_add (f,b1,b2,b3,b4,b6)
                             (ec_cov_point f (u,r,s,t) p)
                             (ec_cov_point f (u,r,s,t) q))))
             (SND(ec_coords(ec_cov_point f (u,r,s,t) q))) =
            ring_add f
             (ring_mul f
               (ring_neg f (ring_mul f s (ring_inv f (ring_pow f u 3))))
               (ring_sub f (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                           (FST(ec_coords q))))
             (ring_add f
               (ring_mul f (ring_inv f (ring_pow f u 3))
                 (ring_sub f (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                             (SND(ec_coords q))))
               (ring_add f
                 (ring_mul f (ring_0 f)
                   (ring_sub f
                     (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                     (FST(ec_coords q))))
                 (ring_mul f (ring_0 f)
                   (ring_sub f
                     (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                     (SND(ec_coords q))))))`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `q:(A#A)option` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
      VMA_ADD_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (q:(A#A)option)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`;
                   `p:(A#A)option`; `q:(A#A)option`] EC_COV_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `r:A`; `s:A`; `t:A`;
                   `ec_add(f:A ring,a1,a2,a3,a4,a6) p q`]
      EC_COV_POINT_COORDS) THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `r:A`; `s:A`; `t:A`;
                   `q:(A#A)option`] EC_COV_POINT_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_add(f:A ring,a1,a2,a3,a4,a6) p q`]
      EC_COORDS_IN_CARRIER) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`] EC_COORDS_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_px; ec_velu_py] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `p:(A#A)option`] EC_COV_POINT_COORDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_COORDS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [lin_tac
     [`ring_inv f (ring_pow f u 2):A`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_0 f:A`] THEN
    MATCH_MP_TAC lemma2 THEN ASM_SIMP_TAC[RING_SUM];
    lin_tac
     [`ring_neg f (ring_mul f s (ring_inv f (ring_pow f u 3))):A`;
      `ring_inv f (ring_pow f u 3):A`; `ring_0 f:A`; `ring_0 f:A`] THEN
    MATCH_MP_TAC lemma3 THEN ASM_SIMP_TAC[RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Fields that are not algebraically closed. Let h embed k into an           *)
(* algebraically closed field l. The image of a finite subgroup G of E is a  *)
(* finite subgroup of the image curve, whose quotient is the image of E/G    *)
(* (VELU_DATA_MONOMORPHISM). So E/G is nonsingular; phi_G(P) lies on E/G,    *)
(* since its image under h lies on the image curve and h reflects the        *)
(* equation; and phi_G is a homomorphism, since it is one after h.           *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_COORDS_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 (g:(A#A)option->bool) p.
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
        ==> ec_velu_px(f,a1,a2,a3,a4,a6) g p IN ring_carrier f /\
            ec_velu_py(f,a1,a2,a3,a4,a6) g p IN ring_carrier f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_COORDS_IN_CARRIER) THEN
  SIMP_TAC[ec_velu_px; ec_velu_py; RING_ADD; RING_SUM]);;

let VELU_DATA_MONOMORPHISM = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 g.
        field k /\ field l /\ ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g
        ==> h a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
            h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
            h a6 IN ring_carrier l /\
            ~(ec_disc(l,h a1,h a2,h a3,h a4,h a6) = ring_0 l) /\
            IMAGE (ec_map h) g subgroup_of
            ec_group(l,h a1,h a2,h a3,h a4,h a6) /\
            FINITE(IMAGE (ec_map h) g) /\
            ec_velu (l,h a1,h a2,h a3,h a4,h a6) (IMAGE (ec_map h) g) =
            (l,h a1,h a2,h a3,
             h(ec_velu_a4 (k,a1,a2,a3,a4,a6) g),
             h(ec_velu_a6 (k,a1,a2,a3,a4,a6) g)) /\
            ec_velu_a4 (k,a1,a2,a3,a4,a6) g IN ring_carrier k /\
            ec_velu_a6 (k,a1,a2,a3,a4,a6) g IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; VMD_VELU_COEFFS] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`] EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM_ALL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VELU_CURVE_MONOMORPHISM THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]]);;

let VELU_NONSINGULAR_EMBEDDED = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 g.
        field k /\ algebraically_closed_field l /\
        ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ~(ec_disc(ec_velu(k,a1,a2,a3,a4,a6) g) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`] VELU_DATA_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
    `(h:A->B) a4`; `(h:A->B) a6`; `IMAGE (ec_map (h:A->B)) g`]
   VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4(k:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_a6(k:A ring,a1,a2,a3,a4,a6) g`] EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ec_velu]);;

let VELU_MAP_CURVE_EMBEDDED = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 g p.
        field k /\ algebraically_closed_field l /\
        ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(k,a1,a2,a3,a4,a6) p
        ==> ec_curve(ec_velu(k,a1,a2,a3,a4,a6) g)
                    (ec_velu_map(k,a1,a2,a3,a4,a6) g p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`] VELU_DATA_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu_map] THEN COND_CASES_TAC THEN
  REWRITE_TAC[ec_velu; CONJUNCT1 ec_curve] THEN
  SUBGOAL_THEN `~(p:(A#A)option = NONE)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                   `g:(A#A)option->bool`] IN_SUBGROUP_ID) THEN
    ASM_SIMP_TAC[EC_GROUP] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_CURVE_MAP_REFLECT THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[VELU_MAP_COORDS_CARRIER] THEN
  SUBGOAL_THEN
   `(p:(A#A)option) IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VME_EC_GROUP] THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
    `(h:A->B) a4`; `(h:A->B) a6`; `IMAGE (ec_map (h:A->B)) g`;
    `ec_map (h:A->B) p`] VELU_MAP_CURVE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`; `p:(A#A)option`]
   VELU_MAP_MONOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `p:(A#A)option`] EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[ec_velu_map; ec_map]);;

let VELU_MAP_HOM_EMBEDDED = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 g.
        field k /\ algebraically_closed_field l /\
        ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        g subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\ FINITE g
        ==> group_homomorphism
              (ec_group(k,a1,a2,a3,a4,a6),
               ec_group(ec_velu(k,a1,a2,a3,a4,a6) g))
              (ec_velu_map(k,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`] VELU_DATA_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`] VELU_NONSINGULAR_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ec_velu]) THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(ec_velu(k:A ring,a1,a2,a3,a4,a6) g)`;
    `ec_group(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
    `ec_group(ec_velu(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
                     (IMAGE (ec_map h) g))`;
    `ec_map (h:A->B)`; `ec_map (h:A->B)`;
    `ec_velu_map(k:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_map(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
                (IMAGE (ec_map h) g)`]
   GROUP_HOMOMORPHISM_PULLBACK) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM_ALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_monomorphism] THEN REWRITE_TAC[ec_velu] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM_ALL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[VME_EC_GROUP] THEN REWRITE_TAC[IN] THEN
      ASM_SMT_TAC[EC_MAP_INJECTIVE_ON_CURVE]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VELU_MAP_HOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`; `p:(A#A)option`]
   VELU_MAP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `g:(A#A)option->bool`; `p:(A#A)option`]
   VELU_MAP_CURVE_EMBEDDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(p:(A#A)option) IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[VME_EC_GROUP] THEN REWRITE_TAC[IN];
    REWRITE_TAC[ec_velu] THEN ASM_SIMP_TAC[VME_EC_GROUP] THEN
    REWRITE_TAC[IN]]);;

(* ------------------------------------------------------------------------- *)
(* Velu's theorems over an arbitrary field, by an algebraic closure.         *)
(* ------------------------------------------------------------------------- *)

let VELU_NONSINGULAR_FIELD = prove
 (`!f a1 a2 a3 a4 a6:A g.
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
      g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
      ==> ec_velu_a4 (f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
          ec_velu_a6 (f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
          ~(ec_disc(ec_velu(f,a1,a2,a3,a4,a6) g) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[VMD_VELU_COEFFS] THEN
  MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`; `a3:A`;
    `a4:A`; `a6:A`; `g:(A#A)option->bool`] VELU_NONSINGULAR_EMBEDDED) THEN
  ASM_REWRITE_TAC[]);;

let VELU_MAP_HOM_FIELD = prove
 (`!f a1 a2 a3 a4 a6:A g.
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
      g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
      ==> group_homomorphism
            (ec_group(f,a1,a2,a3,a4,a6),
             ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
            (ec_velu_map(f,a1,a2,a3,a4,a6) g) /\
          (!p. p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
               ==> (ec_velu_map(f,a1,a2,a3,a4,a6) g p = NONE <=> p IN g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
    ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`; `a3:A`;
      `a4:A`; `a6:A`; `g:(A#A)option->bool`] VELU_MAP_HOM_EMBEDDED) THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_velu_map] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]]);;

let VELU_MAP_CURVE_FIELD = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
                    (ec_velu_map(f,a1,a2,a3,a4,a6) g p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`; `a3:A`;
    `a4:A`; `a6:A`; `g:(A#A)option->bool`; `p:(A#A)option`]
   VELU_MAP_CURVE_EMBEDDED) THEN
  ASM_REWRITE_TAC[]);;

let VELU_GROUP_FIELD = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) =
            ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            group_id(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) = NONE /\
            group_inv(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) =
            ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            group_mul(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) =
            ec_add(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            abelian_group(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_NONSINGULAR_FIELD) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_velu] THEN STRIP_TAC THEN
  MATCH_MP_TAC VME_EC_GROUP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Towers: for finite subgroups G inside H the quotient of E/G by the image  *)
(* of H is isomorphic to E/H, so it has the same invariant; the image of H   *)
(* is a subgroup of #H / #G elements, and cyclic if H is.                    *)
(* ------------------------------------------------------------------------- *)

let VELU_COMPOSE_JINV = prove
 (`!f a1 a2 a3 a4 a6:A g h.
      algebraically_closed_field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
      g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
      h subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE h /\ g SUBSET h
      ==> ec_jinv(ec_velu(ec_velu(f,a1,a2,a3,a4,a6) g)
                         (IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h)) =
          ec_jinv(ec_velu(f,a1,a2,a3,a4,a6) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `h:(A#A)option->bool`]
    FGF_COMPOSE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] FGF_VELU_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `IMAGE (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g) h`]
    FGF_VELU_CURVE) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `h:(A#A)option->bool`]
    EC_VELU_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4(f:A ring,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                ec_velu_a6(f,a1,a2,a3,a4,a6) g)
               (IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h)`;
    `ec_velu_a6(f:A ring,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                ec_velu_a6(f,a1,a2,a3,a4,a6) g)
               (IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h)`;
    `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) h`;
    `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) h`] EC_ISOMORPHIC_JINV) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let VELU_MAP_IMAGE_SUBGROUP = prove
 (`!f a1 a2 a3 a4 a6:A g h.
      field f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
      g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
      h subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE h /\ g SUBSET h
      ==> IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h subgroup_of
          ec_group(ec_velu(f,a1,a2,a3,a4,a6) g) /\
          CARD(IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h) * CARD g = CARD h /\
          (cyclic_group(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) h)
           ==> cyclic_group
                (subgroup_generated (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                   (IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_MAP_HOM_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ec_group(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
      `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`;
      `h:(A#A)option->bool`] CARD_IMAGE_SUBGROUP_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `h INTER
      group_kernel(ec_group(f,a1,a2,a3,a4,a6),
                   ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                  (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g) = g`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `group_id(ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) = NONE`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_velu] THEN ASM_SIMP_TAC[EC_GROUP; VMD_VELU_COEFFS];
      ALL_TAC] THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `g:(A#A)option->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6)) h`;
      `subgroup_generated (ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))
         (IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h)`;
      `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`]
     CYCLIC_GROUP_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_EPIMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]]);;

the_interface := veluquot_saved_interface;;
type_invention_error := veluquot_saved_tie;;
