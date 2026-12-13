(* ========================================================================= *)
(* Short Weierstrass curves y^2 = x^3 + a * x + b, as in EC/weierstrass.ml,  *)
(* are the special case (a1,a2,a3,a4,a6) = (0,0,0,a,b) of ecgroup.ml. This   *)
(* re-derives the group law there, dropping the hypothesis char <> 3. The    *)
(* hypothesis char <> 2 is still needed: in characteristic 2 every such      *)
(* curve is singular, and EC's weierstrass_nonsingular is not the right      *)
(* condition there.                                                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "EC/weierstrass.ml";;
needs "Elliptic/ecgroup.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecshort_iface = !the_interface;;
let ellport_ecshort_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The curve, discriminant, negation and addition all match up.              *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_SHORT = prove
 (`!f a b:A.
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,b) =
            weierstrass_curve(f,a,b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_OPTION_THM; FORALL_PAIR_THM;
              ec_curve; weierstrass_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  BINOP_TAC THEN RING_TAC);;

let EC_DISC_SHORT = prove
 (`!f a b:A.
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a,b) =
            ring_neg f
             (ring_mul f (ring_of_num f 16)
               (ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                           (ring_mul f (ring_of_num f 27) (ring_pow f b 2))))`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let EC_NONSINGULAR_SHORT = prove
 (`!f a b:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> (ec_nonsingular(f,ring_0 f,ring_0 f,ring_0 f,a,b) <=>
             weierstrass_nonsingular(f,a,b))`,
  REWRITE_TAC[FIELD_CHAR_NOT2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ec_nonsingular; weierstrass_nonsingular; EC_DISC_SHORT] THEN
  AP_TERM_TAC THEN
  ABBREV_TAC
   `d = ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                   (ring_mul f (ring_of_num f 27) (ring_pow f (b:A) 2))` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; RING_OF_NUM;
               FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  MATCH_MP_TAC(TAUT `~p ==> (p \/ q <=> q)`) THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN NOT_RING_CHAR_DIVIDES_TAC);;

let EC_NEG_SHORT = prove
 (`!f a b p:(A#A)option.
        weierstrass_curve(f,a,b) p
        ==> ec_neg(f,ring_0 f,ring_0 f,ring_0 f,a,b) p =
            weierstrass_neg(f,a,b) p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; weierstrass_curve;
              ec_neg; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN PURE_GEN_RING_TAC);;

let EC_ADD_SHORT = prove
 (`!f a b p q:(A#A)option.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p /\ weierstrass_curve(f,a,b) q
        ==> ec_add(f,ring_0 f,ring_0 f,ring_0 f,a,b) p q =
            weierstrass_add(f,a,b) p q`,
  let lemma = INTEGRAL_DOMAIN_RULE
   `!y:A. integral_domain f /\ y IN ring_carrier f /\
          ~(ring_of_num f 2 = ring_0 f) /\ ring_add f y y = ring_0 f
          ==> y = ring_0 f`
  and sqlemma = INTEGRAL_DOMAIN_RULE
   `!y z:A. integral_domain f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
            ring_pow f y 2 = ring_pow f z 2
            ==> y = z \/ y = ring_neg f z` in
  REWRITE_TAC[FIELD_CHAR_NOT2] THEN REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_add; weierstrass_add] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
  REWRITE_TAC[weierstrass_curve] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x1:A = x2` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add f y1 (ring_add f y2
        (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f))) =
      ring_add f y1 (y2:A)`
    SUBST1_TAC THENL [PURE_GEN_RING_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `ring_add f y1 (y2:A) = ring_0 f` THEN
    ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `F ==> p`) THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
       (fun th -> concl th = `y1:A = y2`)) THEN
      UNDISCH_TAC `~(y1:A = ring_0 f)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `y2:A = y1` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`y2:A`; `y1:A`] sqlemma) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC SUBST_ALL_TAC) THEN
      UNDISCH_TAC `~(ring_add f y1 (ring_neg f y1) = ring_0 (f:A ring))` THEN
      ASM_SIMP_TAC[RING_ADD_RNEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y1:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(ring_add f (ring_0 f) (ring_0 f) = ring_0 (f:A ring))` THEN
      SIMP_TAC[RING_ADD_LZERO; RING_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    SUBGOAL_THEN
     `ring_sub f (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_add f (ring_mul f (ring_of_num f 2)
                                  (ring_mul f (ring_0 f) x1)) a))
                 (ring_mul f (ring_0 f) y1) =
      ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a /\
      ring_add f (ring_mul f (ring_of_num f 2) y1)
                 (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f)) =
      ring_mul f (ring_of_num f 2) (y1:A)`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN PURE_GEN_RING_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `l = ring_div f
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a)
           (ring_mul f (ring_of_num f 2) (y1:A))` THEN
    SUBGOAL_THEN `(l:A) IN ring_carrier f` ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN RING_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THEN PURE_GEN_RING_TAC;
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    ABBREV_TAC `l = ring_div f (ring_sub f y2 y1) (ring_sub f x2 (x1:A))` THEN
    SUBGOAL_THEN `(l:A) IN ring_carrier f` ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN RING_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THEN PURE_GEN_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hence associativity and the group law without char <> 3. Except for the   *)
(* associativity step, the group proof is exactly that of WEIERSTRASS_GROUP. *)
(* ------------------------------------------------------------------------- *)

let WEIERSTRASS_ADD_ASSOC_GEN = prove
 (`!f a (b:A) p q r.
        field f /\ ~(ring_char f = 2) /\
        weierstrass_nonsingular(f,a,b) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p /\
        weierstrass_curve(f,a,b) q /\
        weierstrass_curve(f,a,b) r
        ==> weierstrass_add (f,a,b) p (weierstrass_add (f,a,b) q r) =
            weierstrass_add (f,a,b) (weierstrass_add (f,a,b) p q) r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `a:A`; `b:A`] EC_POINTS_NONSINGULAR) THEN
  ASM_SIMP_TAC[RING_0; EC_NONSINGULAR_SHORT; EC_CURVE_SHORT] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM EC_ADD_SHORT; WEIERSTRASS_CURVE_ADD] THEN
  MATCH_MP_TAC EC_ADD_ASSOC THEN ASM_REWRITE_TAC[RING_0]);;

let WEIERSTRASS_GROUP_GEN = prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      weierstrass_nonsingular(f,a,b)
      ==> group_carrier(weierstrass_group(f,a,b)) = weierstrass_curve(f,a,b) /\
          group_id(weierstrass_group(f,a,b)) = NONE /\
          group_inv(weierstrass_group(f,a,b)) = weierstrass_neg(f,a,b) /\
          group_mul(weierstrass_group(f,a,b)) = weierstrass_add(f,a,b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_carrier; group_id; group_inv; group_mul; GSYM PAIR_EQ] THEN
  REWRITE_TAC[weierstrass_group; GSYM(CONJUNCT2 group_tybij)] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN; weierstrass_curve];
    REWRITE_TAC[IN] THEN
    ASM_SIMP_TAC[WEIERSTRASS_CURVE_NEG; FIELD_IMP_INTEGRAL_DOMAIN];
    REWRITE_TAC[IN] THEN ASM_SIMP_TAC[WEIERSTRASS_CURVE_ADD];
    REWRITE_TAC[IN] THEN ASM_SIMP_TAC[WEIERSTRASS_ADD_ASSOC_GEN];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; weierstrass_add];
    REWRITE_TAC[IN] THEN GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(MESON[]
     `(x:(A#A)option) = a /\ x = y ==> x = a /\ y = a`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[WEIERSTRASS_ADD_LNEG];
      MATCH_MP_TAC WEIERSTRASS_ADD_SYM THEN
      ASM_SIMP_TAC[WEIERSTRASS_CURVE_NEG; FIELD_IMP_INTEGRAL_DOMAIN]]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecshort_iface;;
type_invention_error := ellport_ecshort_tie;;
