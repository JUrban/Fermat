(* ========================================================================= *)
(* The Weil pairing on E[n], defined as the commutator of translation        *)
(* operators on the function field, and its consequences for torsion points  *)
(* over finite fields and over Q.                                            *)
(*                                                                           *)
(* Orders of functions at points: ec_ford E P z is the order at O, by the    *)
(* weighted degree (X of weight 2, Y of weight 3), of the translate of z by  *)
(* P (ec_ftrans), so translation invariance holds by construction. A nonzero *)
(* function has finitely many zeros and poles, the orders add up to 0, and a *)
(* function without poles is constant (EC_FORD_SUM, EC_FORD_CONSTANT). Line  *)
(* functions and Miller functions have the expected divisors (EC_FLINE,      *)
(* EC_FMILLER).                                                              *)
(*                                                                           *)
(* For P in E[n], F_P = ec_fmiller E (-P) n has divisor n(-P) - n(O). The    *)
(* operators U_P h = F_P (h o tau_P) satisfy U_P U_Q = e(P,Q) U_Q U_P for a  *)
(* constant e(P,Q) = ec_weil E n P Q. It is bilinear, alternating and takes  *)
(* values in the n-th roots of unity (EC_WEIL_LMUL, EC_WEIL_RMUL,            *)
(* EC_WEIL_REFL, EC_WEIL_ROOT), and it lies in any subfield containing the   *)
(* coefficients of E and the coordinates of P and Q (EC_WEIL_SUBFIELD).      *)
(*                                                                           *)
(* If e is trivial on a set S of n-torsion points, the U_P for P in S        *)
(* commute and have a common eigenvector h in L(n(O)). The divisor of h plus *)
(* n(O) is effective of degree n and invariant under translation by S, so #S *)
(* <= n (EC_WEIL_ISOTROPIC). Hence e(P,Q) has exact order n for independent  *)
(* P and Q (EC_WEIL_ORDER), and when the characteristic does not divide n    *)
(* the pairing is nondegenerate (EC_WEIL_PRIMITIVE, EC_WEIL_NONDEGENERATE).  *)
(* In characteristic p, E[p^e] has at most p^e elements and is cyclic        *)
(* (EC_TORSION_CHAR, EC_TORSION_CHAR_CYCLIC).                                *)
(*                                                                           *)
(* If E(k) contains a copy of Z/m x Z/m then k has an element of             *)
(* multiplicative order m (EC_FULL_TORSION_ROOT). So E(F_q) = Z/m x Z/n with *)
(* m | n and m | q - 1 (EC_FINITE_FIELD_GROUP_WEIL), and the torsion         *)
(* subgroup of E(Q) is Z/m x Z/n with m | n and m | 2                        *)
(* (EC_RATIONAL_TORSION_WEIL).                                               *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectors.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecweil_iface = !the_interface;;
let ellport_ecweil_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field L, removed at the    *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Points of E(F) as constant points of E(L), and translation by P: the      *)
(* substitution z |-> z o tau_P for the point xi + P of E(L), xi the generic *)
(* point.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ec_fconst = define
 `ec_fconst(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(A#A)option) =
        ec_map (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) p`;;

let ec_ftrans = define
 `ec_ftrans(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(A#A)option) =
        ec_fsubst(f,a1,a2,a3,a4,a6)
         (@xy. group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_generic(f,a1,a2,a3,a4,a6))
                 (ec_fconst(f,a1,a2,a3,a4,a6) p) = SOME xy)`;;

let ECFTRANS_KAPPA = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
              (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            (!c. c IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) =
      ec_fpoly(f,a1,a2,a3,a4,a6) o poly_const f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST];
    DISCH_TAC THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`; `c:A`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let ECFTRANS_SELECT = prove
 (`!(x:B) (y:C). (@xy. SOME(x,y) = SOME xy) = (x,y)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[option_INJ] THEN
  MESON_TAC[]);;

let EC_FCONST = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_fconst(f,a1,a2,a3,a4,a6)) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6))
                             (ec_fconst(f,a1,a2,a3,a4,a6) p)) /\
            (!p q. ec_curve(f,a1,a2,a3,a4,a6) p /\
                   ec_curve(f,a1,a2,a3,a4,a6) q /\
                   ec_fconst(f,a1,a2,a3,a4,a6) p =
                   ec_fconst(f,a1,a2,a3,a4,a6) q
                   ==> p = q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fconst(f:A ring,a1,a2,a3,a4,a6) =
    ec_map (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ec_fconst]; ALL_TAC] THEN
  REWRITE_TAC[ec_fcurve] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
     EC_MAP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:(A#A)option`]
     EC_CURVE_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
                option_DISTINCT; option_INJ; PAIR_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o
      check (fun th -> is_comb(concl th) &&
                       is_abs(rand(concl th)))) THEN
    MESON_TAC[]]);;

let ECFTRANS_X_NONCONST = prove
 (`!f a1 a2 a3 a4 a6:A c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f
        ==> ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
              ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_X; GSYM ec_fpoly] THEN DISCH_TAC THEN
  SUBGOAL_THEN `poly_var f one = poly_const f (c:A)` MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o
      check (fun th -> rand(concl th) =
                       `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST];
    ASM_SIMP_TAC[POLY_VAR_EQ_CONST; FIELD_IMP_NONTRIVIAL_RING]]);;

let ECFTRANS_GENERIC_NOT_FCONST = prove
 (`!f a1 a2 a3 a4 a6:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ~(ec_generic(f,a1,a2,a3,a4,a6) = ec_fconst(f,a1,a2,a3,a4,a6) q)`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_generic; ec_fconst; ec_map; option_DISTINCT; option_INJ;
              PAIR_EQ; ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    ECFTRANS_X_NONCONST) THEN
  ASM_SIMP_TAC[]);;

let EC_FTRANS_NONE = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) NONE z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_ftrans; ec_fconst; ec_map] THEN
  REWRITE_TAC[ec_fcurve; ec_add; ec_generic; ECFTRANS_SELECT] THEN
  MATCH_MP_TAC EC_FSUBST_GENERIC THEN ASM_REWRITE_TAC[]);;

let ECFTRANS_CONST_POINT = prove
 (`!f a1 a2 a3 a4 a6:A r y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        r IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6))
          (SOME(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),y))
        ==> ?q. ec_curve(f,a1,a2,a3,a4,a6) q /\
                SOME(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),y) =
                ec_fconst(f,a1,a2,a3,a4,a6) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f a1 r) (a3:A)`;
    `ring_add f (ring_pow f r 3)
      (ring_add f (ring_mul f a2 (ring_pow f r 2))
                  (ring_add f (ring_mul f a4 r) (a6:A)))`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(r,y0))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_curve] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `SOME(r:A,y0:A)`]
     EC_CURVE_MAP) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ec_map] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `ec_curve (ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
      (SOME(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),y:ecL))` THEN
  REWRITE_TAC[ec_fcurve] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:ecL) IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f r)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f y0)`; `y:ecL`]
   EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
   [EXISTS_TAC `SOME(r:A,y0:A)` THEN ASM_SIMP_TAC[ec_fconst; ec_map];
    EXISTS_TAC `ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(r,y0))` THEN
    ASM_SIMP_TAC[EC_CURVE_NEG] THEN REWRITE_TAC[ec_fconst] THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `SOME(r:A,y0:A)`]
     EC_NEG_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_map; ec_neg; option_INJ; PAIR_EQ] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_add r (a:B) (ring_add r b c) = ring_0 r
      ==> b = ring_neg r (ring_add r a c)`)) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL]]);;

let ECFTRANS_TRANSCENDENTAL = prove
 (`!f a1 a2 a3 a4 a6:A x.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!r. r IN ring_carrier f
             ==> ~(x = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r)))
        ==> transcendental_over (f,ec_ffield(f,a1,a2,a3,a4,a6))
             (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RATFUN_EVAL_TRANSCENDENTAL_OVER; ETA_AX] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `p:(1->num)->A` THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 POLY_CLAUSES))] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`]
    ALGEBRAICALLY_CLOSED_FIELD_SPLITS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `a:num->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `x:ecL`]
    RATFUN_EVAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `p:(1->num)->A`)) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
    (CONJUNCT2 POLY_CLAUSES))))))] THEN
  SUBGOAL_THEN
   `!i. i IN 1..poly_deg f (p:(1->num)->A)
        ==> poly_sub f (poly_var f one) (poly_const f ((a:num->A) i)) IN
            ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC POLY_X_MINUS_A_IN_CARRIER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
    let th1 = MATCH_MP RING_HOMOMORPHISM_MUL th
    and th2 = MATCH_MP RING_HOMOMORPHISM_PRODUCT th
    and th3 = MATCH_MP RING_HOMOMORPHISM_SUB th in
    MP_TAC(BETA_RULE(ISPECL
     [`\i. poly_sub f (poly_var f one) (poly_const f ((a:num->A) i))`;
      `1..poly_deg f (p:(1->num)->A)`] th2)) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`poly_const f (c:A):(1->num)->A`;
      `ring_product (poly_ring f (:1)) (1..poly_deg f (p:(1->num)->A))
         (\i. poly_sub f (poly_var f one) (poly_const f ((a:num->A) i)))`]
     th1)) THEN
    ASSUME_TAC(BETA_RULE th3)) o
   check (fun th -> is_comb(concl th) && is_abs(rand(concl th)) &&
                    fst(dest_const(fst(strip_comb(concl th)))) =
                    "ring_homomorphism")) THEN
  ASM_SIMP_TAC[RING_PRODUCT; POLY_CONST; FINITE_NUMSEG] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `integral_domain(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_PRODUCT;
               INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_NUMSEG; o_THM;
               DE_MORGAN_THM; NOT_EXISTS_THM] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                   `c:A`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i IN 1..poly_deg f (p:(1->num)->A)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:num->A) i IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_NUMSEG]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      POLY_CLAUSES)))))] THEN
    ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_CONST; RING_SUB_EQ_0]]);;

let ECFTRANS_GROUP_SHIFT = prove
 (`!(H:A group) (G:B group) h g p q.
        group_homomorphism(H,G) h /\ g IN group_carrier G /\
        p IN group_carrier H /\ q IN group_carrier H /\
        group_mul G g (h p) = h q
        ==> g = h(group_mul H q (group_inv H p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) p IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID]);;

let ECFTRANS_POINT = prove
 (`!f a1 a2 a3 a4 a6:A p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ?x y. group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (ec_generic(f,a1,a2,a3,a4,a6))
                    (ec_fconst(f,a1,a2,a3,a4,a6) p) = SOME(x,y) /\
                  ec_ftrans(f,a1,a2,a3,a4,a6) p =
                  ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) /\
                  ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
                  (!q. q IN ring_carrier(poly_ring f (:1)) /\
                       ~(q = ring_0(poly_ring f (:1)))
                       ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                (ec_fpoly(f,a1,a2,a3,a4,a6)) q x =
                             ring_0(ec_ffield(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) =
    ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_FCURVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(f,a1,a2,a3,a4,a6) /\
    group_inv(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_neg(f,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_add(f,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
          (ec_generic(f,a1,a2,a3,a4,a6)) (ec_fconst(f,a1,a2,a3,a4,a6) p)` THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) t`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fconst(f:A ring,a1,a2,a3,a4,a6) p`] GROUP_MUL) THEN
    ASM_SIMP_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ec_curve(f:A ring,a1,a2,a3,a4,a6) q
        ==> ~(t = ec_fconst(f,a1,a2,a3,a4,a6) q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
      `ec_fconst(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
      `p:(A#A)option`; `q:(A#A)option`] ECFTRANS_GROUP_SHIFT) THEN
    ASM_REWRITE_TAC[IN] THEN
    MATCH_MP_TAC ECFTRANS_GENERIC_NOT_FCONST THEN
    ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. t = SOME(x:ecL,y:ecL)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `NONE:(A#A)option`) THEN
    REWRITE_TAC[ec_curve; ec_fconst; ec_map] THEN
    SPEC_TAC(`t:(ecL#ecL)option`,`t:(ecL#ecL)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:ecL`; `y:ecL`] THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_ftrans] THEN ASM_REWRITE_TAC[ECFTRANS_SELECT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:ecL`]
    ECFTRANS_TRANSCENDENTAL) THEN
  REWRITE_TAC[RATFUN_EVAL_TRANSCENDENTAL_OVER; ETA_AX] THEN
  MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> r`) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
    SIMP_TAC[ec_fcurve; ec_curve];
    ALL_TAC] THEN
  X_GEN_TAC `r:A` THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:A`; `y:ecL`] ECFTRANS_CONST_POINT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ECFTRANS_BASIC = prove
 (`!f a1 a2 a3 a4 a6:A p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_ftrans(f,a1,a2,a3,a4,a6) p) /\
            (!c. c IN ring_carrier f
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) p
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p)
                   (ec_generic(f,a1,a2,a3,a4,a6)) =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                      (ec_generic(f,a1,a2,a3,a4,a6))
                      (ec_fconst(f,a1,a2,a3,a4,a6) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ECFTRANS_POINT) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FSUBST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[POLY_CONST] THEN MATCH_MP_TAC RATFUN_EVAL_CONST THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let ECFTRANS_MAP_FCONST = prove
 (`!f a1 a2 a3 a4 a6:A (th:ecL->ecL) q.
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_map th (ec_fconst(f,a1,a2,a3,a4,a6) q) =
            ec_fconst(f,a1,a2,a3,a4,a6) q`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fconst; ec_map;
              ec_curve] THEN
  SIMP_TAC[]);;

let ECFTRANS_SUBST_SELF = prove
 (`!f a1 a2 a3 a4 a6:A th z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> th z = ec_fsubst(f,a1,a2,a3,a4,a6)
                     (th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)),
                      th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFCOMPOSE_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
                 `th:ecL->ecL`; `z:ecL`] ECFCOMPOSE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EC_FSUBST_GENERIC THEN ASM_REWRITE_TAC[]);;

let ECFTRANS_HOM_EQ = prove
 (`!f a1 a2 a3 a4 a6:A th1 th2 z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th1 /\
        (!c. c IN ring_carrier f
             ==> th1(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th2 /\
        (!c. c IN ring_carrier f
             ==> th2(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ec_map th1 (ec_generic(f,a1,a2,a3,a4,a6)) =
        ec_map th2 (ec_generic(f,a1,a2,a3,a4,a6)) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> th1 z = th2 z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `th1:ecL->ecL`; `z:ecL`] ECFTRANS_SUBST_SELF) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `th2:ecL->ecL`; `z:ecL`] ECFTRANS_SUBST_SELF) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let ECFTRANS_GROUP_FACTS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_generic(f,a1,a2,a3,a4,a6) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_fconst(f,a1,a2,a3,a4,a6) p IN
                     group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))) /\
            (!p q. ec_curve(f,a1,a2,a3,a4,a6) p /\
                   ec_curve(f,a1,a2,a3,a4,a6) q
                   ==> ec_fconst(f,a1,a2,a3,a4,a6)
                         (ec_add(f,a1,a2,a3,a4,a6) p q) =
                       group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                         (ec_fconst(f,a1,a2,a3,a4,a6) p)
                         (ec_fconst(f,a1,a2,a3,a4,a6) q)) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_fconst(f,a1,a2,a3,a4,a6)
                       (ec_neg(f,a1,a2,a3,a4,a6) p) =
                     group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                       (ec_fconst(f,a1,a2,a3,a4,a6) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONST) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`p:(A#A)option`; `q:(A#A)option`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"));
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(A#A)option` o
      MATCH_MP GROUP_HOMOMORPHISM_INV o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"))]
  THEN ASM_REWRITE_TAC[IN]);;

let EC_FTRANS_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p)) /\
            (!q. ec_curve(f,a1,a2,a3,a4,a6) q
                 ==> ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p)
                            (ec_fconst(f,a1,a2,a3,a4,a6) q) =
                     ec_fconst(f,a1,a2,a3,a4,a6) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL ECFTRANS_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_FCURVE_MAP_GROUP THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ECFTRANS_MAP_FCONST THEN
    ASM_REWRITE_TAC[]]);;

let EC_FTRANS_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p q z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) p (ec_ftrans(f,a1,a2,a3,a4,a6) q z) =
            ec_ftrans(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_CURVE_ADD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_GROUP_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] ECFTRANS_BASIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] ECFTRANS_BASIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6) p q`] ECFTRANS_BASIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p o ec_ftrans(f,a1,a2,a3,a4,a6) q`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)`;
    `z:ecL`] ECFTRANS_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) o
    check (can (MATCH_MP GROUP_HOMOMORPHISM_MUL))) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

let EC_FTRANS = prove
 (`!f a1 a2 a3 a4 a6:A p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_ftrans(f,a1,a2,a3,a4,a6) p) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> ?w. w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                         ec_ftrans(f,a1,a2,a3,a4,a6) p w = z) /\
            (!c. c IN ring_carrier f
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) p
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p)
                   (ec_generic(f,a1,a2,a3,a4,a6)) =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                      (ec_generic(f,a1,a2,a3,a4,a6))
                      (ec_fconst(f,a1,a2,a3,a4,a6) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL ECFTRANS_BASIC) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:ecL` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_CURVE_NEG]; ALL_TAC] THEN
  EXISTS_TAC
   `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) z` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`] ECFTRANS_BASIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPEC `z:ecL` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[EC_FTRANS_ADD; EC_ADD_NEG; EC_FTRANS_NONE]]);;

let EC_FTRANS_EMBED = prove
 (`!f a1 a2 a3 a4 a6:A p u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) p (ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)) u
                (ec_ftrans(f,a1,a2,a3,a4,a6) p
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)) v
                  (ec_ftrans(f,a1,a2,a3,a4,a6) p
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
               (ec_ftrans(f,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ECFTRANS_POINT) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FSUBST) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EC_FTRANS_CONJ = prove
 (`!f a1 a2 a3 a4 a6:A p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fconj(f,a1,a2,a3,a4,a6) (ec_ftrans(f,a1,a2,a3,a4,a6) p z) =
            ec_ftrans(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)
              (ec_fconj(f,a1,a2,a3,a4,a6) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_CURVE_NEG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fconj(f:A ring,a1,a2,a3,a4,a6)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_GROUP_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] ECFTRANS_BASIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`] ECFTRANS_BASIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`] EC_FTRANS_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_fconj(f:A ring,a1,a2,a3,a4,a6) o ec_ftrans(f,a1,a2,a3,a4,a6) p`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) o
     ec_fconj(f,a1,a2,a3,a4,a6)`;
    `z:ecL`] ECFTRANS_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      th)))))) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) o
    check (fun th -> can (MATCH_MP GROUP_HOMOMORPHISM_MUL) th &&
      rand(concl th) = `ec_map(ec_fconj(f:A ring,a1,a2,a3,a4,a6))`)) THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th]) o
    check (fun th -> can (MATCH_MP GROUP_HOMOMORPHISM_INV) th &&
      rand(concl th) = `ec_map(ec_ftrans(f:A ring,a1,a2,a3,a4,a6)
                                  (ec_neg(f,a1,a2,a3,a4,a6) p))`)) THEN
  ASM_SIMP_TAC[ECFTRANS_MAP_FCONST; GROUP_INV_MUL; GROUP_INV_INV;
               GROUP_INV] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "abelian_group")) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The weighted degree of u + v Y (X of weight 2 and Y of weight 3, the pole *)
(* order at O) and the order ec_ford E P z of z at P: the order at O of the  *)
(* translate of z by P.                                                      *)
(* ------------------------------------------------------------------------- *)

let ec_wdeg = define
 `ec_wdeg (f:A ring) ((u:(1->num)->A),(v:(1->num)->A)) =
        if v = poly_0 f then 2 * poly_deg f u
        else MAX (2 * poly_deg f u) (2 * poly_deg f v + 3)`;;

let ec_ford = define
 `ec_ford(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (p:(A#A)option) (z:ecL) =
        @m:int.
          ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_ftrans(f,a1,a2,a3,a4,a6) p z)
                  (ec_fembed(f,a1,a2,a3,a4,a6) h) =
                ec_fembed(f,a1,a2,a3,a4,a6) g /\
                m = &(ec_wdeg f h) - &(ec_wdeg f g)`;;

(* ------------------------------------------------------------------------- *)
(* The degree of the norm u^2 - p u v - q v^2 is the weighted degree, so     *)
(* the weighted degree is additive on products.                              *)
(* ------------------------------------------------------------------------- *)

let EC_WDEG_NORM = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> poly_deg f (quadratic_norm (poly_ring f (:1))
                         (ec_linear(f,a1,a2,a3,a4,a6),
                          ec_cubic(f,a1,a2,a3,a4,a6)) g) =
            ec_wdeg f g`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `u:(1->num)->A`; `v:(1->num)->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`; `v:(1->num)->A`]
        EC_COORDINATE_RING_CARRIER) THEN
  ASM_REWRITE_TAC[IN_POLY_RING_UNIV] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[IN_POLY_RING_UNIV] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_DEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_CUBIC_DEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `p = ec_linear(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `q = ec_cubic(f:A ring,a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[quadratic_norm; ec_wdeg] THEN
  ASM_CASES_TAC `v:(1->num)->A = poly_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
                 (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)))] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO; RING_SUB_RZERO;
                 IN_POLY_RING_UNIV; RING_POW] THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_DEG_POW];
    ASM_REWRITE_TAC[POLY_RING_CLAUSES]] THEN
  SUBGOAL_THEN `~(q:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `poly_deg f (q:(1->num)->A) = 3` THEN
    ASM_REWRITE_TAC[POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_mul f q (poly_pow f v 2)) = 2 * poly_deg f v + 3 /\
    ring_polynomial f (poly_mul f q (poly_pow f (v:(1->num)->A) 2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL o lhand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; POLY_POW_EQ_0; POLY_DEG_POW] THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_mul f p (poly_mul f u (v:(1->num)->A))) <=
    1 + poly_deg f u + poly_deg f v /\
    ring_polynomial f (poly_mul f p (poly_mul f u (v:(1->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_MUL] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `poly_deg f (p:(1->num)->A) +
                poly_deg f (poly_mul f u (v:(1->num)->A))` THEN
    ASM_SIMP_TAC[POLY_DEG_MUL_LE; RING_POLYNOMIAL_MUL] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= 1 /\ b <= c ==> a + b <= 1 + c`) THEN
    ASM_SIMP_TAC[POLY_DEG_MUL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_pow f u 2) = 2 * poly_deg f (u:(1->num)->A) /\
    ring_polynomial f (poly_pow f u 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_DEG_POW; RING_POLYNOMIAL_POW]; ALL_TAC] THEN
  ASM_CASES_TAC
   `poly_deg f (u:(1->num)->A) <= poly_deg f (v:(1->num)->A) + 1` THENL
   [SUBGOAL_THEN
     `poly_deg f (poly_sub f (poly_pow f u 2)
                   (poly_mul f p (poly_mul f u (v:(1->num)->A)))) <=
      2 * poly_deg f (v:(1->num)->A) + 2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `MAX (poly_deg f (poly_pow f (u:(1->num)->A) 2))
                      (poly_deg f (poly_mul f p (poly_mul f u v)))` THEN
      ASM_SIMP_TAC[POLY_DEG_SUB_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_SUB o lhand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC];
    SUBGOAL_THEN
     `poly_deg f (poly_sub f (poly_pow f u 2)
                   (poly_mul f p (poly_mul f u (v:(1->num)->A)))) =
      2 * poly_deg f (u:(1->num)->A)`
    ASSUME_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_SUB o lhand o snd) THEN
      ASM_SIMP_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_SUB o lhand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB] THEN
    ANTS_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]]);;

let QUADRATIC_NORM_CONJ = prove
 (`!(r:A ring) p q z.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        z IN ring_carrier(quadratic_ring r (p,q))
        ==> quadratic_norm r (p,q) (quadratic_conj r (p,q) z) =
            quadratic_norm r (p,q) z`,
  REWRITE_TAC[IMP_CONJ; FORALL_PAIR_THM] THEN
  SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_conj; quadratic_norm] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_NORM_EQ_0 = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> (quadratic_norm (poly_ring f (:1))
               (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g =
             ring_0(poly_ring f (:1)) <=>
             g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        INTEGRAL_DOMAIN_EC_COORDINATE_RING) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `g IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))` THEN
  REWRITE_TAC[ec_coordinate_ring] THEN
  SPEC_TAC(`ec_linear(f:A ring,a1,a2,a3,a4,a6)`,`p:(1->num)->A`) THEN
  SPEC_TAC(`ec_cubic(f:A ring,a1,a2,a3,a4,a6)`,`q:(1->num)->A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `p:(1->num)->A`;
                 `q:(1->num)->A`; `g:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_MUL_CONJ) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `p:(1->num)->A`;
                 `q:(1->num)->A`; `g:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_CONJ_IN_CARRIER) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `p:(1->num)->A`;
                 `q:(1->num)->A`; `g:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_CONJ_CONJ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul (quadratic_ring (poly_ring f (:1)) (p,q)) g
        (quadratic_conj (poly_ring f (:1)) (p,q) g) =
      (quadratic_norm (poly_ring f (:1)) (p,q) g,
       ring_0 (poly_ring (f:A ring) (:1)))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(ring_0(poly_ring f (:1)),ring_0(poly_ring f (:1))) =
      ring_0(quadratic_ring (poly_ring (f:A ring) (:1))
               (p:(1->num)->A,q:(1->num)->A))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_conj; PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0; RING_0];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul (quadratic_ring (poly_ring f (:1)) (p,q))
        (ring_0 (quadratic_ring (poly_ring f (:1)) (p,q)))
        (quadratic_conj (poly_ring f (:1)) (p,q)
          (ring_0 (quadratic_ring (poly_ring f (:1)) (p,q)))) =
      (quadratic_norm (poly_ring f (:1)) (p,q)
         (ring_0 (quadratic_ring (poly_ring f (:1)) (p,q))),
       ring_0 (poly_ring (f:A ring) (:1)))` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
    MESON_TAC[]]);;

let EC_WDEG_MUL = prove
 (`!f a1 a2 a3 a4 a6:A g h.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> ec_wdeg f (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g h) =
            ec_wdeg f g + ec_wdeg f h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM EC_WDEG_NORM; RING_MUL] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`;
                 `g:((1->num)->A)#((1->num)->A)`;
                 `h:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_NORM_MUL) THEN
  ASM_REWRITE_TAC[GSYM ec_coordinate_ring] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_NORM_EQ_0) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_NORM_EQ_0) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`;
                 `g:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_NORM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`;
                 `h:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_NORM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[GSYM ec_coordinate_ring] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_POLY_RING_UNIV] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC POLY_DEG_MUL THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_WDEG_ADD = prove
 (`!f a1 a2 a3 a4 a6:A g h.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_wdeg f (ring_add (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g h) <=
            MAX (ec_wdeg f g) (ec_wdeg f h)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `u1:(1->num)->A`; `v1:(1->num)->A`;
                       `u2:(1->num)->A`; `v2:(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u1:(1->num)->A`; `v1:(1->num)->A`]
        EC_COORDINATE_RING_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u2:(1->num)->A`; `v2:(1->num)->A`]
        EC_COORDINATE_RING_CARRIER) THEN
  ASM_REWRITE_TAC[IN_POLY_RING_UNIV] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; ec_wdeg] THEN
  MP_TAC(ISPECL [`f:A ring`; `u1:(1->num)->A`; `u2:(1->num)->A`]
        POLY_DEG_ADD_LE) THEN
  MP_TAC(ISPECL [`f:A ring`; `v1:(1->num)->A`; `v2:(1->num)->A`]
        POLY_DEG_ADD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `v1:(1->num)->A = poly_0 f` THEN
  ASM_CASES_TAC `v2:(1->num)->A = poly_0 f` THEN
  ASM_SIMP_TAC[POLY_DEG_0; POLY_ADD_LZERO; RING_POWERSERIES_0] THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let EC_WDEG_NEG = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_wdeg f (ring_neg (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g) =
            ec_wdeg f g`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `u:(1->num)->A`; `v:(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`; `v:(1->num)->A`]
        EC_COORDINATE_RING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES] THEN
  REWRITE_TAC[ec_wdeg] THEN ASM_SIMP_TAC[POLY_DEG_RING_NEG] THEN
  REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
               (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)))] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0]);;

let EC_WDEG_CONJ = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_wdeg f (quadratic_conj (poly_ring f (:1))
                         (ec_linear(f,a1,a2,a3,a4,a6),
                          ec_cubic(f,a1,a2,a3,a4,a6)) g) =
            ec_wdeg f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`;
                 `g:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_CONJ_IN_CARRIER) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`;
                 `g:((1->num)->A)#((1->num)->A)`]
        QUADRATIC_NORM_CONJ) THEN
  ASM_REWRITE_TAC[GSYM ec_coordinate_ring] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM EC_WDEG_NORM]);;

let EC_WDEG_CLAUSES = prove
 (`!f:A ring.
        field f
        ==> ec_wdeg f (ec_X f) = 2 /\ ec_wdeg f (ec_Y f) = 3 /\
            (!c. ec_wdeg f (ec_const f c) = 0) /\
            (!q. ec_wdeg f (q,poly_0 f) = 2 * poly_deg f q)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  REWRITE_TAC[ec_wdeg; ec_X; ec_Y; ec_const] THEN
  ASM_REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_0; POLY_DEG_VAR; POLY_DEG_1] THEN
  ASM_REWRITE_TAC[poly_1; poly_0; POLY_CONST_EQ] THEN ARITH_TAC);;

let EC_WDEG_0_1 = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_wdeg f (ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) = 0 /\
            ec_wdeg f (ring_1(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_LINEAR_CUBIC) THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; ec_wdeg; POLY_DEG_0; POLY_DEG_1] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Conjugation on L restricts to quadratic_conj on R.                        *)
(* ------------------------------------------------------------------------- *)

let EC_FCONJ_FEMBED = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_fconj(f,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) g) =
            ec_fembed(f,a1,a2,a3,a4,a6)
              (quadratic_conj (poly_ring f (:1))
                 (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM ec_fconj] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Identities in an arbitrary ring, for manipulating representations         *)
(* w * h = g (RING_TAC does not work over the function field directly).      *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_CROSS = prove
 (`!r w a b c d:A.
        w IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        ring_mul r w b = a /\ ring_mul r w d = c
        ==> ring_mul r a d = ring_mul r c b`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_FORD_MUL_LEMMA = prove
 (`!r a b x y u v:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r a x = u /\ ring_mul r b y = v
        ==> ring_mul r (ring_mul r a b) (ring_mul r x y) = ring_mul r u v`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_FORD_ADD_LEMMA = prove
 (`!r a b x y u v:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r a x = u /\ ring_mul r b y = v
        ==> ring_mul r (ring_add r a b) (ring_mul r x y) =
            ring_add r (ring_mul r u y) (ring_mul r v x)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_FORD_NEG_LEMMA = prove
 (`!r a x u:A.
        a IN ring_carrier r /\ x IN ring_carrier r /\ ring_mul r a x = u
        ==> ring_mul r (ring_neg r a) x = ring_neg r u`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_FORD_INV_LEMMA = prove
 (`!r a x u:A.
        field r /\ a IN ring_carrier r /\ x IN ring_carrier r /\
        ~(a = ring_0 r) /\ ring_mul r a x = u
        ==> ring_mul r (ring_inv r a) u = x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]);;

let EC_FORD_HOM_CARRIER = prove
 (`!r r' (h:A->B).
        ring_homomorphism(r,r') h
        ==> !x. x IN ring_carrier r ==> h x IN ring_carrier r'`,
  MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Representations w * iota h = iota g, and the order function.              *)
(* ------------------------------------------------------------------------- *)

let EC_FFIELD_REP = prove
 (`!f a1 a2 a3 a4 a6:A w.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) w
                           (ec_fembed(f,a1,a2,a3,a4,a6) h) =
                  ec_fembed(f,a1,a2,a3,a4,a6) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `w:ecL`]
    EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) w
       (ec_fembed(f,a1,a2,a3,a4,a6) h) =
    ec_fembed(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
   (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]) o
   check (fun th ->
     rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_DOMAIN_MUL_EQ_0 o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                 `h:((1->num)->A)#((1->num)->A)`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[]);;

let EC_FORD_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6:A w g h g' h'.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        g' IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        h' IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        ~(g' = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        ~(h' = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) w
                 (ec_fembed(f,a1,a2,a3,a4,a6) h) =
        ec_fembed(f,a1,a2,a3,a4,a6) g /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) w
                 (ec_fembed(f,a1,a2,a3,a4,a6) h') =
        ec_fembed(f,a1,a2,a3,a4,a6) g'
        ==> &(ec_wdeg f h) - &(ec_wdeg f g):int =
            &(ec_wdeg f h') - &(ec_wdeg f g')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g h' =
    ring_mul (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) g' h`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) o
     check (fun th ->
       rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    MATCH_MP_TAC EC_FORD_CROSS THEN EXISTS_TAC `w:ecL` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(MP_TAC o AP_TERM `ec_wdeg (f:A ring)`) THEN
    ASM_SIMP_TAC[EC_WDEG_MUL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC]);;

let EC_FORD = prove
 (`!f a1 a2 a3 a4 a6:A p z g h.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_ftrans(f,a1,a2,a3,a4,a6) p z)
          (ec_fembed(f,a1,a2,a3,a4,a6) h) =
        ec_fembed(f,a1,a2,a3,a4,a6) g
        ==> ec_ford(f,a1,a2,a3,a4,a6) p z = &(ec_wdeg f h) - &(ec_wdeg f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_ford] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `m:int` THEN BETA_TAC THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`g:((1->num)->A)#((1->num)->A)`;
                          `h:((1->num)->A)#((1->num)->A)`] THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':((1->num)->A)#((1->num)->A)`
   (X_CHOOSE_THEN `h':((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p z`;
                 `g':((1->num)->A)#((1->num)->A)`;
                 `h':((1->num)->A)#((1->num)->A)`;
                 `g:((1->num)->A)#((1->num)->A)`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_FORD_UNIQUE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let EC_FORD_REP = prove
 (`!f a1 a2 a3 a4 a6:A p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_ftrans(f,a1,a2,a3,a4,a6) p z)
                    (ec_fembed(f,a1,a2,a3,a4,a6) h) =
                  ec_fembed(f,a1,a2,a3,a4,a6) g /\
                  ec_ford(f,a1,a2,a3,a4,a6) p z =
                  &(ec_wdeg f h) - &(ec_wdeg f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p z`] EC_FFIELD_REP) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_FORD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Common setup: the translation, the embedding and their basic properties  *)
(* as assumptions, and a representation of the translate of z.              *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_HOM_FACTS th =
  let th' = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th in
  ASSUME_TAC th THEN ASSUME_TAC th' THEN
  ASSUME_TAC(MATCH_MP EC_FORD_HOM_CARRIER th') THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0) th) THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th') THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th') THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th') THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th') THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 th');;

let EC_FORD_SETUP_TAC p =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    INTEGRAL_DOMAIN_EC_COORDINATE_RING) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; p]
    EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> EC_FORD_HOM_FACTS(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       EC_FORD_HOM_FACTS(CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_TAC;;

let EC_FORD_REP_TAC p z g h =
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; p; z]
    EC_FORD_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN g (X_CHOOSE_THEN h STRIP_ASSUME_TAC));;

(* ------------------------------------------------------------------------- *)
(* ec_ford E p is a valuation on L.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_1 = prove
 (`!f a1 a2 a3 a4 a6:A p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_1(ec_ffield(f,a1,a2,a3,a4,a6))) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_FORD_SETUP_TAC `p:(A#A)option` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`;
     `ring_1(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`;
     `ring_1(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`]
    EC_FORD) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_LID; INTEGRAL_DOMAIN_NONTRIVIAL] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let EC_FORD_MUL = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
            ec_ford(f,a1,a2,a3,a4,a6) p z + ec_ford(f,a1,a2,a3,a4,a6) p w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_FORD_SETUP_TAC `p:(A#A)option` THEN
  EC_FORD_REP_TAC `p:(A#A)option` `z:ecL`
   `g1:((1->num)->A)#((1->num)->A)` `h1:((1->num)->A)#((1->num)->A)` THEN
  EC_FORD_REP_TAC `p:(A#A)option` `w:ecL`
   `g2:((1->num)->A)#((1->num)->A)` `h2:((1->num)->A)#((1->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z w`;
     `ring_mul (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) g1 g2`;
     `ring_mul (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) h1 h2`]
    EC_FORD) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; EC_WDEG_MUL] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC EC_FORD_MUL_LEMMA THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC]);;

let EC_FORD_INV = prove
 (`!f a1 a2 a3 a4 a6:A p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_inv (ec_ffield(f,a1,a2,a3,a4,a6)) z) =
            --(ec_ford(f,a1,a2,a3,a4,a6) p z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_FORD_SETUP_TAC `p:(A#A)option` THEN
  EC_FORD_REP_TAC `p:(A#A)option` `z:ecL`
   `g:((1->num)->A)#((1->num)->A)` `h:((1->num)->A)#((1->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `ring_inv (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z`;
     `h:((1->num)->A)#((1->num)->A)`; `g:((1->num)->A)#((1->num)->A)`]
    EC_FORD) THEN
  ASM_SIMP_TAC[RING_INV] THEN ANTS_TAC THENL
   [MATCH_MP_TAC EC_FORD_INV_LEMMA THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let EC_FORD_DIV = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
            ec_ford(f,a1,a2,a3,a4,a6) p z - ec_ford(f,a1,a2,a3,a4,a6) p w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[EC_FORD_MUL; EC_FORD_INV; RING_INV; FIELD_INV_EQ_0] THEN
  INT_ARITH_TAC);;

let EC_FORD_POW = prove
 (`!f a1 a2 a3 a4 a6:A p z n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z n) =
            &n * ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; EC_FORD_1; INT_MUL_LZERO] THEN
  ASM_SIMP_TAC[EC_FORD_MUL; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

let EC_FORD_NEG = prove
 (`!f a1 a2 a3 a4 a6:A p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z) =
            ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_FORD_SETUP_TAC `p:(A#A)option` THEN
  EC_FORD_REP_TAC `p:(A#A)option` `z:ecL`
   `g:((1->num)->A)#((1->num)->A)` `h:((1->num)->A)#((1->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `ring_neg (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z`;
     `ring_neg (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) g`;
     `h:((1->num)->A)#((1->num)->A)`]
    EC_FORD) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; EC_WDEG_NEG;
               ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC EC_FORD_NEG_LEMMA THEN ASM_SIMP_TAC[]);;

let EC_FORD_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
          ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> min (ec_ford(f,a1,a2,a3,a4,a6) p z)
                (ec_ford(f,a1,a2,a3,a4,a6) p w) <=
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_FORD_SETUP_TAC `p:(A#A)option` THEN
  EC_FORD_REP_TAC `p:(A#A)option` `z:ecL`
   `g1:((1->num)->A)#((1->num)->A)` `h1:((1->num)->A)#((1->num)->A)` THEN
  EC_FORD_REP_TAC `p:(A#A)option` `w:ecL`
   `g2:((1->num)->A)#((1->num)->A)` `h2:((1->num)->A)#((1->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = ring_add (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))
          (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g1 h2)
          (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g2 h1)` THEN
  SUBGOAL_THEN
   `s IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
                    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_ftrans(f,a1,a2,a3,a4,a6) p
         (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w))
      (ec_fembed(f,a1,a2,a3,a4,a6)
         (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) h1 h2)) =
    ec_fembed(f:A ring,a1,a2,a3,a4,a6) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC EC_FORD_ADD_LEMMA THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(s = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_ftrans(f,a1,a2,a3,a4,a6) p
           (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w))
        (ec_fembed(f,a1,a2,a3,a4,a6)
           (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) h1 h2)) =
      ec_fembed(f:A ring,a1,a2,a3,a4,a6) s` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_ADD; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z w`;
     `s:((1->num)->A)#((1->num)->A)`;
     `ring_mul (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) h1 h2`]
    EC_FORD) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `ring_mul (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) g1 h2`;
     `ring_mul (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) g2 h1`]
    EC_WDEG_ADD) THEN
  ASM_SIMP_TAC[RING_MUL; EC_WDEG_MUL] THEN
  REWRITE_TAC[ARITH_RULE `(x:num) <= MAX a b <=> x <= a \/ x <= b`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

let EC_FORD_ADD_LT = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) p z < ec_ford(f,a1,a2,a3,a4,a6) p w
        ==> ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
            ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC
     `ec_ford(f,a1,a2,a3,a4,a6) p z <
      ec_ford(f:A ring,a1,a2,a3,a4,a6) p
        (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z)` THEN
    ASM_SIMP_TAC[EC_FORD_NEG] THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `z:ecL`; `w:ecL`] EC_FORD_ADD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z w`;
     `ring_neg (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) w`] EC_FORD_ADD) THEN
  SUBGOAL_THEN
   `ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
      (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
      (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) w) = z:ecL`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG;
                 RING_ADD_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_NEG_EQ_0; EC_FORD_NEG] THEN
  UNDISCH_TAC
   `ec_ford(f,a1,a2,a3,a4,a6) p z <
    ec_ford(f:A ring,a1,a2,a3,a4,a6) p w` THEN
  INT_ARITH_TAC);;

let EC_FORD_CONST = prove
 (`!f a1 a2 a3 a4 a6:A p c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ c IN ring_carrier f /\
        ~(c = ring_0 f)
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_FORD_SETUP_TAC `p:(A#A)option` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(A#A)option`; `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
     `ec_const (f:A ring) c`;
     `ring_1(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`]
    EC_FORD) THEN
  ASM_SIMP_TAC[RING_1; INTEGRAL_DOMAIN_NONTRIVIAL] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_const (f:A ring)`; `c:A`] RING_MONOMORPHISM_EQ_0) THEN
  ASM_SIMP_TAC[EC_FPOLY_CONST; RING_MUL_RID; EC_WDEG_CLAUSES; EC_WDEG_0_1] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Orders at O, translation and conjugation.                                *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_EMBED_NONE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_fembed(f,a1,a2,a3,a4,a6) g) =
            --(&(ec_wdeg f g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) NONE` ASSUME_TAC THENL
   [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  EC_FORD_SETUP_TAC `NONE:(A#A)option` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `NONE:(A#A)option`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`;
     `g:((1->num)->A)#((1->num)->A)`;
     `ring_1(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`]
    EC_FORD) THEN
  ASM_SIMP_TAC[RING_1; INTEGRAL_DOMAIN_NONTRIVIAL; EC_FTRANS_NONE;
               RING_MUL_RID; EC_WDEG_0_1] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let EC_FORD_FPOLY_NONE = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN ring_carrier(poly_ring f (:1)) /\
        ~(q = ring_0(poly_ring f (:1)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_fpoly(f,a1,a2,a3,a4,a6) q) =
            --(&(2 * poly_deg f q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fpoly] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(q:(1->num)->A,(poly_0 (f:A ring):(1->num)->A))`]
        EC_FORD_EMBED_NONE) THEN
  ASM_SIMP_TAC[EC_WDEG_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  ASM_REWRITE_TAC[POLY_0_1_IN_RING]);;

let EC_FORD_GENERIC_NONE = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) = --(&2) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) = --(&3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WDEG_0_1) THEN
  MP_TAC(ISPEC `f:A ring` EC_WDEG_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   rand(rand(lhand w))] EC_FORD_EMBED_NONE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `ec_wdeg (f:A ring)`) THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let EC_FORD_TRANS = prove
 (`!f a1 a2 a3 a4 a6:A p q z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p (ec_ftrans(f,a1,a2,a3,a4,a6) q z) =
            ec_ford(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_ford] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `q:(A#A)option`; `z:ecL`]
    EC_FTRANS_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let EC_FORD_CONJ = prove
 (`!f a1 a2 a3 a4 a6:A p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)
              (ec_fconj(f,a1,a2,a3,a4,a6) z) =
            ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EC_FORD_SETUP_TAC `p:(A#A)option` THEN
  EC_FORD_REP_TAC `p:(A#A)option` `z:ecL`
   `g:((1->num)->A)#((1->num)->A)` `h:((1->num)->A)#((1->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    let th' = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th in
    ASSUME_TAC(MATCH_MP EC_FORD_HOM_CARRIER th') THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th')) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
    RING_AUTOMORPHISM_QUADRATIC_CONJ) THEN
  ASM_REWRITE_TAC[GSYM ec_coordinate_ring; ring_automorphism] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    RING_MONOMORPHISM_EQ_0) o
    MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`;
     `ec_fconj(f:A ring,a1,a2,a3,a4,a6) z`;
     `quadratic_conj (poly_ring f (:1))
        (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g`;
     `quadratic_conj (poly_ring f (:1))
        (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) h`]
    EC_FORD) THEN
  ASM_SIMP_TAC[EC_CURVE_NEG; EC_WDEG_CONJ] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))
        ==> quadratic_conj (poly_ring f (:1))
              (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) x IN
            ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_coordinate_ring] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QUADRATIC_CONJ_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `z:ecL`] EC_FTRANS_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_FCONJ_FEMBED) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_FCONJ_FEMBED) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
    check (fun th -> is_eq(concl th) &&
                     rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`))
  THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The chord through (x,y) and a point (x0,y0) of E(F), over any field l     *)
(* receiving F: numerators of x3 - x0 and y3 - y0 for the sum (x3,y3).       *)
(* ------------------------------------------------------------------------- *)

let EC_ADD_CHORD_NUMERATORS = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ?n0 n1 n2 m00 m10 m20 m01 m11.
              n0 IN ring_carrier f /\ n1 IN ring_carrier f /\
              n2 IN ring_carrier f /\ m00 IN ring_carrier f /\
              m10 IN ring_carrier f /\ m20 IN ring_carrier f /\
              m01 IN ring_carrier f /\ m11 IN ring_carrier f /\
              (n2 = ring_0 f <=>
               ring_add f (ring_mul f (ring_of_num f 2) y0)
                          (ring_add f (ring_mul f a1 x0) a3) = ring_0 f) /\
              ~(n1 = ring_0 f /\ n2 = ring_0 f) /\
              !(l:B ring) k x y x3 y3.
                 field l /\ ring_homomorphism(f,l) k /\
                 ec_curve(l,k a1,k a2,k a3,k a4,k a6) (SOME(x,y)) /\
                 ~(x = k x0) /\
                 ec_add(l,k a1,k a2,k a3,k a4,k a6) (SOME(x,y))
                       (SOME(k x0,k y0)) = SOME(x3,y3)
                 ==> ring_mul l (ring_sub l x3 (k x0))
                                (ring_pow l (ring_sub l x (k x0)) 2) =
                     ring_add l (ring_add l (k n0) (ring_mul l (k n1) x))
                                (ring_mul l (k n2) y) /\
                     ring_mul l (ring_sub l y3 (k y0))
                                (ring_pow l (ring_sub l x (k x0)) 3) =
                     ring_add l
                      (ring_add l (k m00)
                        (ring_add l (ring_mul l (k m10) x)
                                    (ring_mul l (k m20) (ring_pow l x 2))))
                      (ring_mul l (ring_add l (k m01) (ring_mul l (k m11) x))
                                  y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_points; ec_curve] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_sub f (ring_sub f (ring_add f (ring_mul f a4 x0) (ring_mul f
      (ring_of_num f 2) a6)) (ring_pow f x0 3)) (ring_mul f a3 y0)):A`;
    `(ring_sub f (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
      (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0)) a4))
      (ring_mul f a1 y0)):A`;
    `(ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) y0) (ring_add f
      (ring_mul f a1 x0) a3))):A`;
    `(ring_sub f (ring_sub f (ring_add f (ring_add f (ring_add f (ring_add f
      (ring_add f (ring_mul f a1 (ring_mul f a4 (ring_pow f x0 2))) (ring_mul f
      (ring_pow f x0 3) y0)) (ring_mul f (ring_of_num f 3) (ring_mul f a1
      (ring_mul f a6 x0)))) (ring_mul f (ring_pow f a3 2) y0)) (ring_mul f a4
      (ring_mul f x0 y0))) (ring_mul f (ring_of_num f 4) (ring_mul f a6 y0)))
      (ring_mul f a2 (ring_mul f a3 (ring_pow f x0 2)))) (ring_mul f a3
      (ring_mul f a4 x0))):A`;
    `(ring_sub f (ring_sub f (ring_sub f (ring_add f (ring_add f (ring_add f
      (ring_add f (ring_mul f a1 (ring_mul f a2 (ring_pow f x0 2))) (ring_mul f
      (ring_of_num f 2) (ring_mul f a1 (ring_mul f a3 y0)))) (ring_mul f
      (ring_of_num f 2) (ring_mul f a2 (ring_mul f x0 y0)))) (ring_mul f a3
      a4)) (ring_mul f (ring_of_num f 3) (ring_mul f a4 y0))) (ring_mul f
      (ring_of_num f 3) (ring_mul f a3 (ring_pow f x0 2)))) (ring_mul f
      (ring_of_num f 3) (ring_mul f (ring_pow f x0 2) y0))) (ring_mul f
      (ring_of_num f 3) (ring_mul f a1 a6))):A`;
    `(ring_sub f (ring_sub f (ring_add f (ring_add f (ring_add f (ring_add f
      (ring_mul f (ring_pow f a1 2) y0) (ring_mul f a2 a3)) (ring_mul f
      (ring_of_num f 2) (ring_mul f a2 y0))) (ring_mul f (ring_of_num f 3)
      (ring_mul f a3 x0))) (ring_mul f (ring_of_num f 6) (ring_mul f x0 y0)))
      (ring_mul f a1 (ring_mul f a2 x0))) (ring_mul f a1 a4)):A`;
    `(ring_sub f (ring_sub f (ring_sub f (ring_sub f (ring_sub f (ring_sub f
      (ring_sub f (ring_neg f (ring_mul f (ring_pow f a1 2) (ring_pow f x0 2)))
      (ring_mul f (ring_of_num f 2) (ring_mul f a1 (ring_mul f a3 x0))))
      (ring_mul f a1 (ring_mul f x0 y0))) (ring_mul f (ring_of_num f 2)
      (ring_mul f a2 (ring_pow f x0 2)))) (ring_pow f x0 3)) (ring_pow f a3 2))
      (ring_mul f (ring_of_num f 3) (ring_mul f a4 x0))) (ring_mul f
      (ring_of_num f 4) a6)):A`;
    `(ring_sub f (ring_sub f (ring_sub f (ring_mul f a1 y0) (ring_mul f
      (ring_of_num f 2) (ring_mul f a2 x0))) (ring_mul f (ring_of_num f 3)
      (ring_pow f x0 2))) a4):A`] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
    RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
    MATCH_MP_TAC RING_NEG_EQ_0 THEN RING_CARRIER_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT
     `(p <=> p') /\ (q <=> q') ==> ~(q' /\ p') ==> ~(p /\ q)`) THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`l:B ring`; `k:A->B`; `x:B`; `y:B`; `x3:B`; `y3:B`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `ec_add(l,(k:A->B) a1,k a2,k a3,k a4,k a6) (SOME(x,y)) (SOME(k x0,k y0)) =
    SOME(x3:B,y3)` THEN
  REWRITE_TAC[ec_add; ASSUME `~(x:B = k(x0:A))`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(ASSUME `ring_homomorphism(f:A ring,l:B ring) k`) THEN
  DISCH_THEN(fun hk ->
    CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV hk)) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `k:A->B` o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:A`)) THEN
    CONV_TAC(LAND_CONV(BINOP_CONV(RING_HOMOMORPHISM_IMAGE_CONV hk))) THEN
    DISCH_TAC THEN
    MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
      (CONJ hk (ASSUME (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,t),
                                `ring_carrier(f:A ring)`))))))
     [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`; `y0:A`]) THEN
  REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `~(ring_sub l ((k:A->B) x0) x = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_sub l (k x0) x) (ring_inv l (ring_sub l (k x0) x)) =
    ring_1 (l:B ring) /\
    ring_inv l (ring_sub l (k(x0:A)) x) IN ring_carrier l`
  MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV; RING_SUB; FIELD_UNIT];
    ALL_TAC] THEN
  SPEC_TAC(`ring_inv l (ring_sub l (k(x0:A)) x):B`,`v:B`) THEN
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Elements of L: carriers, the decomposition iota(u,v) = u + v Y, and the   *)
(* constants c |-> kappa c = ec_fpoly (poly_const c) as a homomorphism.      *)
(* ------------------------------------------------------------------------- *)

let EC_FFIELD_ELEMENTS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> (!g. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                 ==> ec_fembed(f,a1,a2,a3,a4,a6) g IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!p. p IN ring_carrier(poly_ring f (:1))
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) p IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!c. c IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
   [EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
    EXISTS_TAC `poly_ring (f:A ring) (:1)`;
    EXISTS_TAC `poly_ring (f:A ring) (:1)`;
    EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
    EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_CONST]);;

(* EC_FEMBED_PAIR and EC_EVAL_COORDS are in Elliptic/hasse.ml. *)

let EC_FPOLY_CONST_HOM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_homomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
              (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`]
    RATFUN_EVAL_CONST_HOM) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_FFIELD_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* Leading terms of the small polynomials used below.                        *)
(* ------------------------------------------------------------------------- *)

let POLY_LEAD_LINEAR = prove
 (`!(f:A ring) c0 c1.
        c0 IN ring_carrier f /\ c1 IN ring_carrier f
        ==> poly_lead f 1
             (ring_add (poly_ring f (:1)) (poly_const f c0)
               (ring_mul (poly_ring f (:1)) (poly_const f c1)
                         (poly_var f one))) c1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c1 = ring_add f (ring_0 f) (ring_mul f c1 (ring_1 f)):A`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
   [ASM_SIMP_TAC[RING_MUL_RID; RING_ADD_LZERO; RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_LT THEN MAP_EVERY EXISTS_TAC [`0:num`; `c0:A`] THEN
    ASM_SIMP_TAC[POLY_LEAD_CONST; ARITH];
    MP_TAC(MATCH_MP POLY_LEAD_MUL (CONJ
     (MATCH_MP POLY_LEAD_CONST (ASSUME `(c1:A) IN ring_carrier f`))
     (ISPEC `f:A ring` POLY_LEAD_VAR))) THEN
    REWRITE_TAC[ADD_CLAUSES]]);;

let POLY_LEAD_QUADRATIC = prove
 (`!(f:A ring) c0 c1 c2.
        c0 IN ring_carrier f /\ c1 IN ring_carrier f /\ c2 IN ring_carrier f
        ==> poly_lead f 2
             (ring_add (poly_ring f (:1)) (poly_const f c0)
               (ring_add (poly_ring f (:1))
                 (ring_mul (poly_ring f (:1)) (poly_const f c1)
                           (poly_var f one))
                 (ring_mul (poly_ring f (:1)) (poly_const f c2)
                           (ring_pow (poly_ring f (:1)) (poly_var f one) 2))))
             c2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `c2 = ring_add f (ring_0 f) (ring_add f (ring_0 f)
                    (ring_mul f c2 (ring_pow f (ring_1 f) 2))):A`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
   [ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID; RING_ADD_LZERO; RING_MUL;
                 RING_ADD; RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_LT THEN MAP_EVERY EXISTS_TAC [`0:num`; `c0:A`] THEN
    ASM_SIMP_TAC[POLY_LEAD_CONST; ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_LT THEN
    MAP_EVERY EXISTS_TAC [`1:num`; `ring_mul f c1 (ring_1 f):A`] THEN
    REWRITE_TAC[ARITH] THEN
    MP_TAC(MATCH_MP POLY_LEAD_MUL (CONJ
     (MATCH_MP POLY_LEAD_CONST (ASSUME `(c1:A) IN ring_carrier f`))
     (ISPEC `f:A ring` POLY_LEAD_VAR))) THEN
    REWRITE_TAC[ADD_CLAUSES];
    MP_TAC(MATCH_MP POLY_LEAD_MUL (CONJ
     (MATCH_MP POLY_LEAD_CONST (ASSUME `(c2:A) IN ring_carrier f`))
     (MATCH_MP (ISPECL [`f:A ring`; `2:num`] POLY_LEAD_POW)
               (ISPEC `f:A ring` POLY_LEAD_VAR)))) THEN
    REWRITE_TAC[ARITH]]);;

let POLY_DEG_X_MINUS_POW = prove
 (`!(f:A ring) c n.
        field f /\ c IN ring_carrier f
        ==> poly_deg f (ring_pow (poly_ring f (:1))
                         (ring_sub (poly_ring f (:1)) (poly_var f one)
                                   (poly_const f c)) n) = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_LEAD_DEG THEN
  EXISTS_TAC `ring_1 f:A` THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  MP_TAC(MATCH_MP (ISPECL [`f:A ring`; `n:num`] POLY_LEAD_POW)
   (MATCH_MP POLY_LEAD_X_MINUS (ASSUME `(c:A) IN ring_carrier f`))) THEN
  REWRITE_TAC[MULT_CLAUSES; RING_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The translate xi + P: numerators of X_P - x0 and Y_P - y0 as elements     *)
(* of the coordinate ring, and the orders of X - x0 and Y - y0 at P.         *)
(* ------------------------------------------------------------------------- *)

let EC_FTRANS_NUMERATORS = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ?n0 n1 n2 m00 m10 m20 m01 m11.
              n0 IN ring_carrier f /\ n1 IN ring_carrier f /\
              n2 IN ring_carrier f /\ m00 IN ring_carrier f /\
              m10 IN ring_carrier f /\ m20 IN ring_carrier f /\
              m01 IN ring_carrier f /\ m11 IN ring_carrier f /\
              (n2 = ring_0 f <=>
               ring_add f (ring_mul f (ring_of_num f 2) y0)
                          (ring_add f (ring_mul f a1 x0) a3) = ring_0 f) /\
              ~(n1 = ring_0 f /\ n2 = ring_0 f) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                 (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0))))
               (ec_fembed(f,a1,a2,a3,a4,a6)
                 (ring_pow (poly_ring f (:1))
                   (ring_sub (poly_ring f (:1)) (poly_var f one)
                             (poly_const f x0)) 2,
                  poly_0 f)) =
              ec_fembed(f,a1,a2,a3,a4,a6)
               (ring_add (poly_ring f (:1)) (poly_const f n0)
                  (ring_mul (poly_ring f (:1)) (poly_const f n1)
                            (poly_var f one)),
                poly_const f n2) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                 (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0))))
               (ec_fembed(f,a1,a2,a3,a4,a6)
                 (ring_pow (poly_ring f (:1))
                   (ring_sub (poly_ring f (:1)) (poly_var f one)
                             (poly_const f x0)) 3,
                  poly_0 f)) =
              ec_fembed(f,a1,a2,a3,a4,a6)
               (ring_add (poly_ring f (:1)) (poly_const f m00)
                 (ring_add (poly_ring f (:1))
                   (ring_mul (poly_ring f (:1)) (poly_const f m10)
                             (poly_var f one))
                   (ring_mul (poly_ring f (:1)) (poly_const f m20)
                     (ring_pow (poly_ring f (:1)) (poly_var f one) 2))),
                ring_add (poly_ring f (:1)) (poly_const f m01)
                  (ring_mul (poly_ring f (:1)) (poly_const f m11)
                            (poly_var f one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_points(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` ASSUME_TAC
  THENL [ASM_SMT_TAC[EC_SINGULAR_DISC]; ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:ecL`,`:B`]
   (ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
            `x0:A`; `y0:A`] EC_ADD_CHORD_NUMERATORS)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n0:A`; `n1:A`; `n2:A`; `m00:A`; `m10:A`; `m20:A`;
                       `m01:A`; `m11:A`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n0:A`; `n1:A`; `n2:A`; `m00:A`; `m10:A`; `m20:A`;
                        `m01:A`; `m11:A`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`] o
   check (is_forall o concl)) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`]
        RATFUN_EVAL_CONST_HOM) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC EC_GENERIC_POINT THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
        ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one)`
      SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
      MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
                     `poly_var (f:A ring) one`;
                     `poly_const (f:A ring) x0:(1->num)->A`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST] THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o
        AP_TERM `poly_deg (f:A ring):((1->num)->A)->num`) THEN
      ASM_SIMP_TAC[POLY_DEG_VAR; POLY_DEG_CONST; FIELD_NONTRIVIAL] THEN
      ARITH_TAC;
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_FCURVE_GROUP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `ec_map (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)))
               (ec_generic(f,a1,a2,a3,a4,a6)) =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
         (ec_generic(f,a1,a2,a3,a4,a6))
         (ec_fconst(f,a1,a2,a3,a4,a6) (SOME(x0,y0)))` THEN
      ASM_REWRITE_TAC[ec_map; ec_generic; ec_fconst] THEN
      REWRITE_TAC[ec_fcurve] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(poly_ring f (:1)) /\
    poly_const f x0 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_const f n0 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f n1 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f n2 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f m00 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f m10 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f m20 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f m01 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f m11 IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
   (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
   `ring_monomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                      ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0)))`))] THEN
  REWRITE_TAC[GSYM ec_fpoly] THEN
  W(fun (asl,w) ->
    let tms = find_terms (fun t ->
      match t with
        Comb(Comb(Const("ec_fembed",_),_),p) -> is_pair p
      | _ -> false) w in
    MAP_EVERY (fun t ->
      let u,v = dest_pair(rand t) in
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; u; v]
        EC_FEMBED_PAIR) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
        DISCH_THEN SUBST1_TAC]) tms) THEN
  MP_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
   `ring_monomorphism(poly_ring f (:1),ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6))`)) THEN
  DISCH_THEN(fun th ->
    CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV th))) THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_var f one) =
    ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

let EC_FORD_XMINUS = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0))) =
            if ring_add f (ring_mul f (ring_of_num f 2) y0)
                          (ring_add f (ring_mul f a1 x0) a3) = ring_0 f
            then &2 else &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FTRANS_NUMERATORS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n0:A`; `n1:A`; `n2:A`; `m00:A`; `m10:A`; `m20:A`;
                       `m01:A`; `m11:A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_iff o concl)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `n0:A`; `n1:A`] POLY_LEAD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [poly_lead]) THEN
  MP_TAC(ISPECL [`f:A ring`; `x0:A`; `2:num`] POLY_DEG_X_MINUS_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) =
    (poly_0 f:(1->num)->A,poly_0 f:(1->num)->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; EC_LINEAR_CUBIC;
                 POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(poly_ring f (:1)) /\
    poly_const f x0 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_const f n0 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f n1 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f n2 IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `SOME(x0:A,y0:A)`;
    `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x0))`;
    `(ring_add (poly_ring f (:1)) (poly_const f n0)
       (ring_mul (poly_ring f (:1)) (poly_const f n1) (poly_var f one)),
      poly_const (f:A ring) n2:(1->num)->A)`;
    `(ring_pow (poly_ring f (:1))
       (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x0)) 2,
      poly_0 (f:A ring):(1->num)->A)`] EC_FORD) THEN
  ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; PAIR_EQ; POLY_CONST_EQ_0;
               RING_SUB; POLY_CONST; POLY_0_1_IN_RING] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      ASM_CASES_TAC `n2:A = ring_0 f` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o
        AP_TERM `poly_deg (f:A ring):((1->num)->A)->num`) THEN
      REWRITE_TAC[POLY_DEG_0] THEN
      MATCH_MP_TAC(ARITH_RULE `(n:num) = 1 ==> ~(n = 0)`) THEN
      MATCH_MP_TAC POLY_LEAD_DEG THEN EXISTS_TAC `n1:A` THEN
      ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o
        AP_TERM `poly_deg (f:A ring):((1->num)->A)->num`) THEN
      ASM_REWRITE_TAC[POLY_DEG_0] THEN ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ec_wdeg; POLY_CONST_EQ_0; POLY_DEG_CONST] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `poly_deg (f:A ring)
        (ring_add (poly_ring f (:1)) (poly_const f n0)
          (ring_mul (poly_ring f (:1)) (poly_const f n1) (poly_var f one))) =
      1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC POLY_LEAD_DEG THEN EXISTS_TAC `n1:A` THEN
      ASM_SMT_TAC[];
      CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV)];
    SUBGOAL_THEN
     `MAX (2 * poly_deg f (ring_add (poly_ring f (:1)) (poly_const f n0)
        (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) n1)
                  (poly_var f one))))
          (2 * 0 + 3) = 3`
    SUBST1_TAC THENL
     [ASM_ARITH_TAC; CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV)]]);;

let EC_FORD_YMINUS = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0)) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 < ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FTRANS_NUMERATORS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n0:A`; `n1:A`; `n2:A`; `m00:A`; `m10:A`; `m20:A`;
                       `m01:A`; `m11:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `m00:A`; `m10:A`; `m20:A`]
    POLY_LEAD_QUADRATIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `m01:A`; `m11:A`] POLY_LEAD_LINEAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `x0:A`; `3:num`] POLY_DEG_X_MINUS_POW) THEN
  ASM_REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) =
    (poly_0 f:(1->num)->A,poly_0 f:(1->num)->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; EC_LINEAR_CUBIC;
                 POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(poly_ring f (:1)) /\
    poly_const f x0 IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_pow (poly_ring f (:1))
      (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x0)) 3,
     poly_0 f) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ~((ring_pow (poly_ring f (:1))
      (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x0)) 3,
       poly_0 f) = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; PAIR_EQ; POLY_0_1_IN_RING] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `poly_deg (f:A ring):((1->num)->A)->num`) THEN
    ASM_REWRITE_TAC[POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
      (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f y0)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  ASM_CASES_TAC
   `(ring_add (poly_ring f (:1)) (poly_const f m00)
      (ring_add (poly_ring f (:1))
        (ring_mul (poly_ring f (:1)) (poly_const f m10) (poly_var f one))
        (ring_mul (poly_ring f (:1)) (poly_const f m20)
          (ring_pow (poly_ring f (:1)) (poly_var f one) 2))),
     ring_add (poly_ring f (:1)) (poly_const f m01)
      (ring_mul (poly_ring f (:1)) (poly_const f m11) (poly_var f one))) =
    ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))` THENL
   [DISJ1_TAC THEN
    UNDISCH_TAC
     `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0))))
       (ec_fembed(f,a1,a2,a3,a4,a6)
         (ring_pow (poly_ring f (:1))
           (ring_sub (poly_ring f (:1)) (poly_var f one)
                     (poly_const f x0)) 3,
          poly_0 f)) =
      ec_fembed(f,a1,a2,a3,a4,a6)
       (ring_add (poly_ring f (:1)) (poly_const f m00)
         (ring_add (poly_ring f (:1))
           (ring_mul (poly_ring f (:1)) (poly_const f m10)
                     (poly_var f one))
           (ring_mul (poly_ring f (:1)) (poly_const f m20)
             (ring_pow (poly_ring f (:1)) (poly_var f one) 2))),
        ring_add (poly_ring f (:1)) (poly_const (f:A ring) m01)
          (ring_mul (poly_ring f (:1)) (poly_const f m11)
                    (poly_var f one)))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_pair(lhs(concl th)))) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
       `ring_monomorphism(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fembed(f,a1,a2,a3,a4,a6))`))] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) FIELD_MUL_EQ_0
                                      (lhand w))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                   `(ring_pow (poly_ring f (:1))
                      (ring_sub (poly_ring f (:1)) (poly_var f one)
                                (poly_const f x0)) 3,
                     poly_0 (f:A ring):(1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))`;
                   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                      (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
                        (poly_const f y0))`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `SOME(x0:A,y0:A)`;
      `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
         (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f y0))`;
      `(ring_add (poly_ring f (:1)) (poly_const f m00)
         (ring_add (poly_ring f (:1))
           (ring_mul (poly_ring f (:1)) (poly_const f m10) (poly_var f one))
           (ring_mul (poly_ring f (:1)) (poly_const f m20)
             (ring_pow (poly_ring f (:1)) (poly_var f one) 2))),
        ring_add (poly_ring f (:1)) (poly_const (f:A ring) m01)
          (ring_mul (poly_ring f (:1)) (poly_const f m11) (poly_var f one)))`;
      `(ring_pow (poly_ring f (:1))
         (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x0)) 3,
        poly_0 (f:A ring):(1->num)->A)`] EC_FORD) THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_wdeg] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_SUB_LT; INT_OF_NUM_LT] THEN
    MAP_EVERY UNDISCH_TAC
     [`poly_deg (f:A ring)
        (ring_add (poly_ring f (:1)) (poly_const f m00)
          (ring_add (poly_ring f (:1))
            (ring_mul (poly_ring f (:1)) (poly_const f m10) (poly_var f one))
            (ring_mul (poly_ring f (:1)) (poly_const f m20)
              (ring_pow (poly_ring f (:1)) (poly_var f one) 2)))) <= 2`;
      `poly_deg f
        (ring_add (poly_ring f (:1)) (poly_const (f:A ring) m01)
          (ring_mul (poly_ring f (:1)) (poly_const f m11)
                    (poly_var f one))) <= 1`] THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Values at a point p: z has value c at p when z - kappa c is 0 or has      *)
(* positive order at p. Closure under sums, products and polynomials.        *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_VANISH_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 < ec_ford(f,a1,a2,a3,a4,a6) p
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO] THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
    ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `z:ecL`; `w:ecL`] EC_FORD_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 < ec_ford(f:A ring,a1,a2,a3,a4,a6) p z`;
    `&0 < ec_ford(f:A ring,a1,a2,a3,a4,a6) p w`] THEN
  INT_ARITH_TAC);;

let EC_FORD_VANISH_MUL = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 < ec_ford(f,a1,a2,a3,a4,a6) p
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN STRIP_TAC THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `z:ecL`; `w:ecL`] EC_FORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p z`;
    `&0 < ec_ford(f:A ring,a1,a2,a3,a4,a6) p w`] THEN
  INT_ARITH_TAC);;

let EC_FORD_VALUE_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p z w c d.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
         ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))) /\
        (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) w
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d)) =
         ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) w
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d))))
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_add f c d))) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 < ec_ford(f,a1,a2,a3,a4,a6) p
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                    (ec_fpoly(f,a1,a2,a3,a4,a6)
                      (poly_const f (ring_add f c d))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th)]) THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`; `w:ecL`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f d)`]
   (RING_RULE
     `!r z w a b:B.
        z IN ring_carrier r /\ w IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_add r z w) (ring_add r a b) =
            ring_add r (ring_sub r z a) (ring_sub r w b)`)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC EC_FORD_VANISH_ADD THEN ASM_SIMP_TAC[RING_SUB]);;

let EC_FORD_VALUE_MUL = prove
 (`!f a1 a2 a3 a4 a6:A p z w c d.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
         ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))) /\
        (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) w
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d)) =
         ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) w
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d))))
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_mul f c d))) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 < ec_ford(f,a1,a2,a3,a4,a6) p
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                    (ec_fpoly(f,a1,a2,a3,a4,a6)
                      (poly_const f (ring_mul f c d))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. e IN ring_carrier f
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f e) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f e))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `e:A = ring_0 f` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
          (\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))`)));
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `p:(A#A)option`; `e:A`] EC_FORD_CONST) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) o
    check (fun th -> is_comb(concl th) &&
                     is_const(fst(strip_comb(concl th))) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "ring_homomorphism")) THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`; `w:ecL`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f d)`]
   (RING_RULE
     `!r z w a b:B.
        z IN ring_carrier r /\ w IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_mul r z w) (ring_mul r a b) =
            ring_add r (ring_mul r (ring_sub r z a) (ring_sub r w b))
              (ring_add r (ring_mul r a (ring_sub r w b))
                          (ring_mul r b (ring_sub r z a)))`)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  RING_SUBTERMS_CARRIER_TAC THEN
  MATCH_MP_TAC EC_FORD_VANISH_ADD THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_FORD_VANISH_MUL THEN ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SMT_TAC[INT_LT_IMP_LE];
    MATCH_MP_TAC EC_FORD_VANISH_ADD THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_FORD_VANISH_MUL THEN ASM_SIMP_TAC[RING_SUB]]);;

let EC_FORD_VALUE_POLY = prove
 (`!f a1 a2 a3 a4 a6:A p x0 u.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ x0 IN ring_carrier f /\
        (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0)) =
         ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0)))) /\
        u IN ring_carrier(poly_ring f (:1))
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) u)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (poly_eval f u x0))) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 < ec_ford(f,a1,a2,a3,a4,a6) p
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) u)
                    (ec_fpoly(f,a1,a2,a3,a4,a6)
                      (poly_const f (poly_eval f u x0))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x0:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th ->
      rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  UNDISCH_TAC `(u:(1->num)->A) IN ring_carrier(poly_ring f (:1))` THEN
  SPEC_TAC(`u:(1->num)->A`,`u:(1->num)->A`) THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN DISJ1_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_CONST; RING_SUB_REFL];
    REWRITE_TAC[FORALL_ONE_THM; IN_UNIV] THEN
    ASM_SIMP_TAC[POLY_EVAL_VAR] THEN
    SUBGOAL_THEN
     `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_var f one) =
      ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`
    SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
     `ring_homomorphism(poly_ring f (:1),f) (\p. poly_eval f p (x0:A))`));
                 MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
     `ring_homomorphism(poly_ring f (:1),ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6))`)] THEN
    MATCH_MP_TAC EC_FORD_VALUE_ADD THEN ASM_SIMP_TAC[POLY_EVAL];
    MAP_EVERY X_GEN_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(poly_ring f (:1),f) (\p. poly_eval f p (x0:A))`));
                 MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(poly_ring f (:1),ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6))`)] THEN
    MATCH_MP_TAC EC_FORD_VALUE_MUL THEN ASM_SIMP_TAC[POLY_EVAL]]);;

(* ------------------------------------------------------------------------- *)
(* Order of an element of the coordinate ring at an affine point.            *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_EMBED = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0 g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                   (ec_fembed(f,a1,a2,a3,a4,a6) g) /\
            (ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
               (ec_fembed(f,a1,a2,a3,a4,a6) g) = &0 <=>
             ~(ec_eval f (x0,y0) g = ring_0 f))`,
  REPLICATE_TAC 8 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN ring_carrier(poly_ring f (:1)) /\
    v IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_COORDINATE_RING_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f,a1,a2,a3,a4,a6) (u,v))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ec_eval f (x0,y0) (u,v)))) =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
    &0 < ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
          (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fembed(f,a1,a2,a3,a4,a6) (u,v))
             (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
               (poly_const f (ec_eval f (x0,y0) (u,v)))))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:(1->num)->A`; `v:(1->num)->A`] EC_FEMBED_PAIR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_eval] THEN
    SUBGOAL_THEN
     `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0)) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
      &0 < ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
            (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
               (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x0)))`
    ASSUME_TAC THENL
     [DISJ2_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`; `y0:A`] EC_FORD_XMINUS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EC_FORD_VALUE_ADD THEN
    ASM_SIMP_TAC[RING_MUL; POLY_EVAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_FORD_VALUE_POLY THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_FORD_VALUE_MUL THEN ASM_SIMP_TAC[POLY_EVAL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EC_FORD_VALUE_POLY THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC EC_FORD_YMINUS THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `c = ec_eval f (x0,y0) (u:(1->num)->A,v)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[ec_eval] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; POLY_EVAL];
    ALL_TAC] THEN
  ABBREV_TAC `z = ec_fembed(f:A ring,a1,a2,a3,a4,a6) (u,v)` THEN
  SUBGOAL_THEN
   `z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                   `(u:(1->num)->A,v:(1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `c:A = ring_0 f` THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
          (\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))`))] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`; `c:A`] EC_FORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
                   `poly_const (f:A ring) c:(1->num)->A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_CONST_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_ford(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) z = &0`
  (fun th -> REWRITE_TAC[th; INT_LE_REFL]) THEN
  SUBGOAL_THEN
   `z = ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
          (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
             (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM(ISPEC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`
      (RING_RULE `!r a b:B. a IN ring_carrier r /\ b IN ring_carrier r
                            ==> ring_add r a (ring_sub r b a) = b`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
    ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  THENL [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `SOME(x0:A,y0:A)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))`]
   EC_FORD_ADD_LT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Basic facts: points above x, X - x0 and constants in L, nonzero           *)
(* elements of R and fractions, and the norm g * conj(g) in F[X].            *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_ABOVE = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
        ==> ?y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f a1 x) (a3:A)`;
    `ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) (a6:A)))`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[ec_curve] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RING_TAC);;

let EC_FPOLY_XMINUS = prove
 (`!f a1 a2 a3 a4 a6 x0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x0 IN ring_carrier f
        ==> ec_fpoly(f,a1,a2,a3,a4,a6)
              (poly_sub f (poly_var f one) (poly_const f x0)) =
            ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  DISCH_THEN(MP_TAC o SPECL [`poly_var f one:(1->num)->A`;
                             `poly_const f (x0:A):(1->num)->A`]) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST; POLY_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ec_X; ec_fpoly]);;

let EC_FPOLY_COORD = prove
 (`!f a1 a2 a3 a4 a6:A q.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ((q,poly_0 f) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
             <=> q IN ring_carrier(poly_ring f (:1))) /\
            ((q,poly_0 f) = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) <=>
             q = poly_0 f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_LINEAR_CUBIC) THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  REWRITE_TAC[POLY_0_1_IN_RING; POLY_RING_CLAUSES]);;

let EC_FPOLY_NONZERO = prove
 (`!f a1 a2 a3 a4 a6:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        q IN ring_carrier(poly_ring f (:1))
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) q IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ec_fpoly(f,a1,a2,a3,a4,a6) q =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) <=> q = poly_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `q:(1->num)->A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES]]);;

let EC_FEMBED_NONZERO = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_fembed(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ec_fembed(f,a1,a2,a3,a4,a6) g =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) <=>
             g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN ASM_REWRITE_TAC[ETA_AX]]);;

let EC_FFIELD_FRACTION_NZ = prove
 (`!f a1 a2 a3 a4 a6 (z:ecL).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  z = ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fembed(f,a1,a2,a3,a4,a6) g)
                        (ec_fembed(f,a1,a2,a3,a4,a6) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) h`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; EC_FFIELD_BASICS] THEN
  DISCH_TAC THEN
  UNDISCH_THEN `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
      (ec_fembed (f,a1,a2,a3,a4,a6) h) =
      ec_fembed (f:A ring,a1,a2,a3,a4,a6) g` (SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN
  ASM_SIMP_TAC[EC_FFIELD_BASICS]);;

let EC_FEMBED_MUL_CONJ = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> quadratic_conj (poly_ring f (:1))
              (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
            ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            ~(quadratic_conj (poly_ring f (:1))
               (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g =
              ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
            quadratic_norm (poly_ring f (:1))
              (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
            ring_carrier(poly_ring f (:1)) /\
            ~(quadratic_norm (poly_ring f (:1))
               (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g =
              poly_0 f) /\
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) g)
              (ec_fembed(f,a1,a2,a3,a4,a6)
                (quadratic_conj (poly_ring f (:1))
                  (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
                  g)) =
            ec_fpoly(f,a1,a2,a3,a4,a6)
              (quadratic_norm (poly_ring f (:1))
                (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `quadratic_conj (poly_ring f (:1))
      (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
    ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
    ring_carrier(poly_ring f (:1)) /\
    ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g
      (quadratic_conj (poly_ring f (:1))
        (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g) =
    (quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g,
     ring_0(poly_ring f (:1)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_coordinate_ring] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_coordinate_ring]) THEN
    ASM_SIMP_TAC[QUADRATIC_CONJ_IN_CARRIER; QUADRATIC_NORM_IN_CARRIER;
                 QUADRATIC_MUL_CONJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
    RING_AUTOMORPHISM_QUADRATIC_CONJ) THEN
  ASM_REWRITE_TAC[ring_automorphism; GSYM ec_coordinate_ring] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPEC `g:((1->num)->A)#((1->num)->A)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `N = quadratic_norm (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  ABBREV_TAC `h = quadratic_conj (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                   `g:((1->num)->A)#((1->num)->A)`;
                   `h:((1->num)->A)#((1->num)->A)`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING] THEN
    REWRITE_TAC[ec_coordinate_ring] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL [`g:((1->num)->A)#((1->num)->A)`;
                             `h:((1->num)->A)#((1->num)->A)`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ec_fpoly; POLY_RING_CLAUSES]);;

let ISUM_EQ_SUPPORT = prove
 (`!f:A->int s t.
        (!x. x IN s /\ ~(f x = &0) ==> x IN t) /\
        (!x. x IN t /\ ~(f x = &0) ==> x IN s)
        ==> isum s f = isum t f`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `isum (s INTER t) (f:A->int)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC ISUM_SUPERSET THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orders at affine points of elements of R and F[X].                        *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_EMBED_POS = prove
 (`!f a1 a2 a3 a4 a6:A p g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p (ec_fembed(f,a1,a2,a3,a4,a6) g)`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  SMT_TAC[EC_FORD_EMBED]);;

let EC_FORD_FPOLY_AFFINE = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0 q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        q IN ring_carrier(poly_ring f (:1)) /\ ~(q = poly_0 f)
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                          (ec_fpoly(f,a1,a2,a3,a4,a6) q) /\
            (ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) q) = &0 <=>
             ~(poly_eval f q x0 = ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fpoly] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `(q,poly_0 f):((1->num)->A)#((1->num)->A)`]
    EC_FORD_EMBED) THEN
  ASM_SIMP_TAC[EC_FPOLY_COORD] THEN DISCH_THEN(K ALL_TAC) THEN
  UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))` THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_eval; POLY_EVAL_0; RING_MUL_LZERO; RING_ADD_RZERO;
               POLY_EVAL]);;

let EC_FORD_FPOLY_MUL = prove
 (`!f a1 a2 a3 a4 a6:A p q1 q2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        q1 IN ring_carrier(poly_ring f (:1)) /\ ~(q1 = poly_0 f) /\
        q2 IN ring_carrier(poly_ring f (:1)) /\ ~(q2 = poly_0 f)
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_mul f q1 q2)) =
            ec_ford(f,a1,a2,a3,a4,a6) p (ec_fpoly(f,a1,a2,a3,a4,a6) q1) +
            ec_ford(f,a1,a2,a3,a4,a6) p (ec_fpoly(f,a1,a2,a3,a4,a6) q2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL [`q1:(1->num)->A`; `q2:(1->num)->A`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EC_FORD_MUL THEN ASM_SIMP_TAC[EC_FPOLY_NONZERO]);;

let EC_FORD_FPOLY = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0 q r m.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        r IN ring_carrier(poly_ring f (:1)) /\
        ~(poly_eval f r x0 = ring_0 f) /\
        q = poly_mul f (poly_pow f (poly_sub f (poly_var f one)
                                              (poly_const f x0)) m) r
        ==> ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
              (ec_fpoly(f,a1,a2,a3,a4,a6) q) =
            &m * (if ring_add f (ring_mul f (ring_of_num f 2) y0)
                                (ring_add f (ring_mul f a1 x0) a3) =
                     ring_0 f
                  then &2 else &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((r:(1->num)->A) = poly_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(poly_eval f (poly_0 f) x0 = ring_0(f:A ring))` THEN
    REWRITE_TAC[POLY_EVAL_0];
    ALL_TAC] THEN
  ABBREV_TAC `w = poly_sub f (poly_var f one) (poly_const f (x0:A))` THEN
  SUBGOAL_THEN
   `w IN ring_carrier(poly_ring f (:1)) /\ ~(w = poly_0(f:A ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; POLY_X_MINUS_A_NONZERO;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_pow f w m IN ring_carrier(poly_ring f (:1)) /\
    ~(poly_pow f w m = poly_0(f:A ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_CLAUSES] THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_FORD_FPOLY_MUL] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `r:(1->num)->A`] EC_FORD_FPOLY_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[INT_ADD_RID] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL [`w:(1->num)->A`; `m:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`; `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) w`;
                 `m:num`] EC_FORD_POW) THEN
  ASM_SIMP_TAC[EC_FPOLY_NONZERO] THEN DISCH_THEN(K ALL_TAC) THEN
  AP_TERM_TAC THEN EXPAND_TAC "w" THEN ASM_SIMP_TAC[EC_FPOLY_XMINUS] THEN
  MATCH_MP_TAC EC_FORD_XMINUS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The degree theorem: the orders of a nonzero polynomial q at the affine    *)
(* points add up to 2 deg q, those of iota g to w(g), and the orders of a    *)
(* nonzero element of L add up to 0.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_XMINUS_SUM = prove
 (`!f a1 a2 a3 a4 a6:A x0 t.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ x0 IN ring_carrier f /\
        (!p. p IN t ==> ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)) /\
        (!y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y)) ==> SOME(x0,y) IN t)
        ==> isum t (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                         (ec_fpoly(f,a1,a2,a3,a4,a6)
                           (poly_sub f (poly_var f one) (poly_const f x0)))) =
            &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`]
    EC_CURVE_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y0:A`) THEN
  ABBREV_TAC `y1 = ring_neg f (ring_add f y0
                     (ring_add f (ring_mul f a1 x0) (a3:A)))` THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y0:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[ec_neg];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y0:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))`) THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "y1" THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f x0) IN
    ring_carrier(poly_ring f (:1)) /\
    ~(poly_sub f (poly_var f one) (poly_const f x0) = poly_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; POLY_X_MINUS_A_NONZERO;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))
          ==> (ec_ford(f,a1,a2,a3,a4,a6) (SOME(x,y))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                  (poly_sub f (poly_var f one) (poly_const f x0))) = &0 <=>
               ~(x = x0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`;
                   `poly_sub f (poly_var f one) (poly_const f (x0:A))`]
      EC_FORD_FPOLY_AFFINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y))
        ==> ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                (poly_sub f (poly_var f one) (poly_const f x0))) =
            if ring_add f (ring_mul f (ring_of_num f 2) y)
                          (ring_add f (ring_mul f a1 x0) a3) = ring_0 f
            then &2 else &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_FPOLY_XMINUS] THEN
    MATCH_MP_TAC EC_FORD_XMINUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum {SOME(x0,y0),SOME(x0,y1)}
         (\p. ec_ford(f,a1,a2,a3,a4,a6) p
               (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_sub f (poly_var f one) (poly_const f (x0:A)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_SUPERSET THEN
    ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    ASM_SIMP_TAC[IN_INSERT; NOT_IN_EMPTY; option_INJ; PAIR_EQ] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `NONE:(A#A)option` o
        check (fun th -> is_forall(concl th) &&
               can (find_term ((=) `t:(A#A)option->bool`)) (concl th) &&
               not(can (find_term ((=) `y:A`)) (concl th)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y:A))` ASSUME_TAC
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `y:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ASSUME `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y))`) THEN
    REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(y:A = y1)` THEN EXPAND_TAC "y1" THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_add f y0 (ring_add f y (ring_add f (ring_mul f a1 x0) a3)) =
      ring_0 (f:A ring)` THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f y0 y1 =
    ring_add f (ring_mul f (ring_of_num f 2) y0)
               (ring_add f (ring_mul f a1 x0) a3) /\
    ring_add f (ring_mul f (ring_of_num f 2) y1)
               (ring_add f (ring_mul f a1 x0) a3) =
    ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) y0)
               (ring_add f (ring_mul f a1 x0) (a3:A)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y1" THEN CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_add f (ring_mul f (ring_of_num f 2) y0)
               (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)` THENL
   [SUBGOAL_THEN `y1:A = y0` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `y0:A`; `y1:A`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[INSERT_INSERT; ISUM_SING] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y0:A = y1)` ASSUME_TAC THENL
   [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `ring_sub f y0 y0 =
      ring_add f (ring_mul f (ring_of_num f 2) y0)
                 (ring_add f (ring_mul f a1 x0) (a3:A))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f (ring_of_num f 2) y0)
                 (ring_add f (ring_mul f a1 x0) (a3:A))`] RING_NEG_EQ_0) THEN
  ANTS_TAC THENL [RING_CARRIER_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

let EC_FORD_FPOLY_SUM = prove
 (`!f a1 a2 a3 a4 a6:A q t.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN ring_carrier(poly_ring f (:1)) /\ ~(q = poly_0 f) /\
        FINITE t /\
        (!p. p IN t ==> ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fpoly(f,a1,a2,a3,a4,a6) q) = &0)
             ==> p IN t)
        ==> isum t (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                          (ec_fpoly(f,a1,a2,a3,a4,a6) q)) =
            &(2 * poly_deg f q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MAP_EVERY UNDISCH_TAC
   [`!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
         ~(ec_ford(f,a1,a2,a3,a4,a6) p
             (ec_fpoly(f,a1,a2,a3,a4,a6) q) = &0)
         ==> p IN t`;
    `~((q:(1->num)->A) = poly_0 f)`;
    `(q:(1->num)->A) IN ring_carrier(poly_ring f (:1))`] THEN
  SPEC_TAC(`q:(1->num)->A`,`q:(1->num)->A`) THEN
  ONCE_REWRITE_TAC[MESON[]
   `(!q:(1->num)->A. P q) <=> (!n q. poly_deg (f:A ring) q = n ==> P q)`] THEN
  INDUCT_TAC THEN X_GEN_TAC `q:(1->num)->A` THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THEN
  DISCH_THEN(LABEL_TAC "car") THEN DISCH_THEN(LABEL_TAC "nz") THEN
  DISCH_THEN(LABEL_TAC "sup") THENL
   [MP_TAC(ISPECL [`f:A ring`; `q:(1->num)->A`] POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_CONST_EQ_0]) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC ISUM_EQ_0 THEN
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC EC_FORD_CONST THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:(1->num)->A` o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraically_closed_field] o
    check (fun th -> concl th = `algebraically_closed_field(f:A ring)`)) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f x0) IN
    ring_carrier(poly_ring f (:1)) /\
    ~(poly_sub f (poly_var f one) (poly_const f x0) = poly_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; POLY_X_MINUS_A_NONZERO;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `x0:A`; `q:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_ROOT) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o REWRITE_RULE[POLY_RING_CLAUSES] o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `q:(1->num)->A`)) THEN
  SUBGOAL_THEN `~(q1 = poly_0(f:A ring):(1->num)->A)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(poly_mul f (poly_sub f (poly_var f one) (poly_const f x0))
                   (poly_0 f) = poly_0(f:A ring):(1->num)->A)` THEN
    ASM_SIMP_TAC[POLY_MUL_0; GSYM IN_POLY_RING_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg f (q1:(1->num)->A) = n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `x0:A`; `q1:(1->num)->A`]
      POLY_DEG_MUL_X_MINUS_A) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; GSYM IN_POLY_RING_UNIV] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                (poly_mul f (poly_sub f (poly_var f one) (poly_const f x0))
                            q1)) =
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                (poly_sub f (poly_var f one) (poly_const f x0))) +
            ec_ford(f,a1,a2,a3,a4,a6) p (ec_fpoly(f,a1,a2,a3,a4,a6) q1)`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_FORD_FPOLY_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                    (ec_fpoly(f,a1,a2,a3,a4,a6)
                      (poly_sub f (poly_var f one) (poly_const f x0))) /\
            &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                    (ec_fpoly(f,a1,a2,a3,a4,a6) q1)`
  (LABEL_TAC "pos") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_FORD_FPOLY_AFFINE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q1:(1->num)->A` o
    check (fun th -> is_forall(concl th) && free_in `n:num` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    REMOVE_THEN "sup" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "pos" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                    (ec_fpoly(f,a1,a2,a3,a4,a6) q1) = &0)` THEN
    INT_ARITH_TAC;
    DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum t (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fpoly(f,a1,a2,a3,a4,a6)
                   (poly_sub f (poly_var f one) (poly_const f x0))) +
               ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (q1:(1->num)->A)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `p:(A#A)option` THEN
    DISCH_TAC THEN BETA_TAC THEN REMOVE_THEN "mul" MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_ADD] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `t:(A#A)option->bool`] EC_FORD_XMINUS_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REMOVE_THEN "sup" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[option_DISTINCT] THEN
    REMOVE_THEN "pos" (MP_TAC o SPEC `SOME(x0:A,y:A)`) THEN
    ASM_REWRITE_TAC[option_DISTINCT] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y:A`;
                   `poly_sub f (poly_var f one) (poly_const f (x0:A))`]
      EC_FORD_FPOLY_AFFINE) THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_REFL] THEN
    INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ARITH_TAC);;

let EC_FORD_EMBED_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        ~(ec_ford(f,a1,a2,a3,a4,a6) p
                            (ec_fembed(f,a1,a2,a3,a4,a6) g) = &0)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `NONE INSERT IMAGE SOME
               {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                        ec_eval f (x,y) g = ring_0 f}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_INSERT] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC EC_EVAL_ZERO_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT] THEN
  REWRITE_TAC[IN_ELIM_THM; option_DISTINCT; IN_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  EXISTS_TAC `(x:A,y:A)` THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[EC_FORD_EMBED]);;

let EC_FORD_EMBED_SUM = prove
 (`!f a1 a2 a3 a4 a6:A g t.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        FINITE t /\
        (!p. p IN t ==> ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fembed(f,a1,a2,a3,a4,a6) g) = &0)
             ==> p IN t)
        ==> isum t (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                          (ec_fembed(f,a1,a2,a3,a4,a6) g)) =
            &(ec_wdeg f g)`,
  let SIN_TAC tm =
    USE_THEN "s" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME tm))) in
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (LABEL_TAC "tsup")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_FEMBED_MUL_CONJ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_FCONJ_FEMBED) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_WDEG_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = quadratic_norm (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  ABBREV_TAC `h = quadratic_conj (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))
        ==> ec_fembed(f,a1,a2,a3,a4,a6) z IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ec_fembed(f,a1,a2,a3,a4,a6) z =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) <=>
             z = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_FEMBED_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> ec_ford(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) N) =
            ec_ford(f,a1,a2,a3,a4,a6) p (ec_fpoly(f,a1,a2,a3,a4,a6) N)`
  (LABEL_TAC "negN") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) N`] EC_FORD_CONJ) THEN
    ASM_SIMP_TAC[EC_FPOLY_NONZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fpoly(f,a1,a2,a3,a4,a6) N) = &0)}` THEN
  SUBGOAL_THEN `FINITE(s:(A#A)option->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
           ~(ec_ford(f,a1,a2,a3,a4,a6) p
               (ec_fembed(f,a1,a2,a3,a4,a6) (N,poly_0 f)) = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EC_FORD_EMBED_FINITE THEN ASM_SIMP_TAC[EC_FPOLY_COORD];
      REWRITE_TAC[ec_fpoly] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
            ec_neg(f,a1,a2,a3,a4,a6) p IN s`
  (LABEL_TAC "s") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "negN" (fun th -> ASM_SIMP_TAC[th; EC_CURVE_NEG]) THEN
    UNDISCH_TAC `~(p:(A#A)option = NONE)` THEN
    SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg;
                option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> ec_ford(f,a1,a2,a3,a4,a6) p (ec_fpoly(f,a1,a2,a3,a4,a6) N) =
            ec_ford(f,a1,a2,a3,a4,a6) p (ec_fembed(f,a1,a2,a3,a4,a6) g) +
            ec_ford(f,a1,a2,a3,a4,a6) p (ec_fembed(f,a1,a2,a3,a4,a6) h)`
  (LABEL_TAC "mulp") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) N`))
    THEN MATCH_MP_TAC EC_FORD_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum s (\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                  (ec_fpoly(f,a1,a2,a3,a4,a6) N)) = &(2 * poly_deg f N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_FORD_FPOLY_SUM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "s" (fun th -> MESON_TAC[th]);
      EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum s (\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                  (ec_fpoly(f,a1,a2,a3,a4,a6) N)) =
    isum s (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) g)) +
    isum s (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) h))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM(MATCH_MP ISUM_ADD
      (ASSUME `FINITE(s:(A#A)option->bool)`))] THEN
    MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "mulp" MATCH_MP_TAC THEN SIN_TAC `(p:(A#A)option) IN s`;
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `isum s (\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) h)) =
    isum s (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) g))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum s ((\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                    (ec_fembed(f,a1,a2,a3,a4,a6) g)) o
              ec_neg(f,a1,a2,a3,a4,a6))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN
      X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      SIN_TAC `(p:(A#A)option) IN s` THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`;
                     `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`] EC_FORD_CONJ) THEN
      ASM_SIMP_TAC[EC_CURVE_NEG; EC_NEG_NEG];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_BIJECTION THEN
    CONJ_TAC THENL [USE_THEN "s" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
    X_GEN_TAC `y:(A#A)option` THEN DISCH_TAC THEN
    SIN_TAC `(y:(A#A)option) IN s` THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `ec_neg(f:A ring,a1,a2,a3,a4,a6) y` THEN
      ASM_SIMP_TAC[EC_NEG_NEG];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x1:(A#A)option`; `x2:(A#A)option`] THEN
    STRIP_TAC THEN
    SIN_TAC `(x1:(A#A)option) IN s` THEN SIN_TAC `(x2:(A#A)option) IN s` THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                                       `a4:A`; `a6:A`; t] EC_NEG_NEG))
     [`x1:(A#A)option`; `x2:(A#A)option`] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum t (\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) g)) =
    isum s (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) g))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_EQ_SUPPORT THEN CONJ_TAC THEN
    X_GEN_TAC `p:(A#A)option` THEN BETA_TAC THEN STRIP_TAC THENL
     [USE_THEN "tin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(p:(A#A)option) IN t`))) THEN
      EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "mulp" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `ec_curve(f:A ring,a1,a2,a3,a4,a6) p`)]) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `p:(A#A)option`; `g:((1->num)->A)#((1->num)->A)`]
        EC_FORD_EMBED_POS) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `p:(A#A)option`; `h:((1->num)->A)#((1->num)->A)`]
        EC_FORD_EMBED_POS) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                      (ec_fembed(f,a1,a2,a3,a4,a6) g) = &0)` THEN
      INT_ARITH_TAC;
      SIN_TAC `(p:(A#A)option) IN s` THEN
      USE_THEN "tsup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `&(2 * poly_deg f (N:(1->num)->A)) =
    isum s (\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) g)) +
    isum s (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) h))` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;

let EC_FORD_EMBED_SUM0 = prove
 (`!f a1 a2 a3 a4 a6:A g u.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
        FINITE u /\ NONE IN u /\
        (!p. p IN u ==> ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fembed(f,a1,a2,a3,a4,a6) g) = &0)
             ==> p IN u)
        ==> isum u (\p. ec_ford(f,a1,a2,a3,a4,a6) p
                          (ec_fembed(f,a1,a2,a3,a4,a6) g)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`;
                 `(u:(A#A)option->bool) DELETE NONE`]
    EC_FORD_EMBED_SUM) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
  MP_TAC(ISPECL [`\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                        (ec_fembed(f,a1,a2,a3,a4,a6) g)`;
                 `u:(A#A)option->bool`; `NONE:(A#A)option`] ISUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_FORD_EMBED_NONE) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let EC_FORD_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        ~(ec_ford(f,a1,a2,a3,a4,a6) p z = &0)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FFIELD_FRACTION_NZ) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:((1->num)->A)#((1->num)->A)`;
                       `h:((1->num)->A)#((1->num)->A)`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
         ~(ec_ford(f,a1,a2,a3,a4,a6) p (ec_fembed(f,a1,a2,a3,a4,a6) g) =
           &0)} UNION
    {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
         ~(ec_ford(f,a1,a2,a3,a4,a6) p (ec_fembed(f,a1,a2,a3,a4,a6) h) =
           &0)}` THEN
  ASM_SIMP_TAC[FINITE_UNION; EC_FORD_EMBED_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `~(ec_ford(f,a1,a2,a3,a4,a6) p
        (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fembed(f,a1,a2,a3,a4,a6) g)
          (ec_fembed(f:A ring,a1,a2,a3,a4,a6) h)) = &0)` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) h`] EC_FORD_DIV) THEN
  ASM_SIMP_TAC[EC_FEMBED_NONZERO] THEN DISCH_THEN(K ALL_TAC) THEN
  INT_ARITH_TAC);;

let EC_FORD_SUM = prove
 (`!f a1 a2 a3 a4 a6:A z s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        FINITE s /\ (!p. p IN s ==> ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p z = &0) ==> p IN s)
        ==> isum s (\p. ec_ford(f,a1,a2,a3,a4,a6) p z) = &0`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "ssup") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FFIELD_FRACTION_NZ) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:((1->num)->A)#((1->num)->A)`;
                       `h:((1->num)->A)#((1->num)->A)`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `z:ecL`)) THEN
  SUBGOAL_THEN
   `?u. FINITE(u:(A#A)option->bool) /\ NONE IN u /\ s SUBSET u /\
        (!p. p IN u ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) p) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fembed(f,a1,a2,a3,a4,a6) g) = &0)
             ==> p IN u) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p
                 (ec_fembed(f,a1,a2,a3,a4,a6) h) = &0)
             ==> p IN u)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `NONE INSERT
      (s UNION
       {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
            ~(ec_ford(f,a1,a2,a3,a4,a6) p
                (ec_fembed(f,a1,a2,a3,a4,a6) g) = &0)} UNION
       {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
            ~(ec_ford(f,a1,a2,a3,a4,a6) p
                (ec_fembed(f,a1,a2,a3,a4,a6) h) = &0)})` THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_UNION; EC_FORD_EMBED_FINITE] THEN
    REWRITE_TAC[IN_INSERT; IN_UNION; IN_ELIM_THM; SUBSET] THEN
    SIMP_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum u (\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p z)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    BETA_TAC THEN
    ASM_CASES_TAC `ec_ford(f:A ring,a1,a2,a3,a4,a6) p z = &0` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ssup" (MP_TAC o SPEC `p:(A#A)option`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum u (\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) g) -
                ec_ford(f,a1,a2,a3,a4,a6) p
                  (ec_fembed(f,a1,a2,a3,a4,a6) h))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `p:(A#A)option` THEN
    DISCH_TAC THEN BETA_TAC THEN
    UNDISCH_THEN
     `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fembed(f,a1,a2,a3,a4,a6) g)
        (ec_fembed(f:A ring,a1,a2,a3,a4,a6) h) = z` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EC_FORD_DIV THEN ASM_SIMP_TAC[EC_FEMBED_NONZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_SUB] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`; `u:(A#A)option->bool`]
    EC_FORD_EMBED_SUM0) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:((1->num)->A)#((1->num)->A)`; `u:(A#A)option->bool`]
    EC_FORD_EMBED_SUM0) THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Functions without poles are constant, and functions with the same orders  *)
(* everywhere differ by a constant factor.                                   *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_CONSTANT = prove
 (`!f a1 a2 a3 a4 a6:A z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z)
        ==> ?c. c IN ring_carrier f /\ ~(c = ring_0 f) /\
                z = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "pos") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:((1->num)->A)#((1->num)->A)`;
                       `h:((1->num)->A)#((1->num)->A)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?x0 y0. ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
            ~(ec_eval f (x0,y0) h = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `h:((1->num)->A)#((1->num)->A)`] EC_EVAL_ZERO_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ISPEC `FST:A#A->A` FINITE_IMAGE)) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_carrier f:A->bool`;
      `IMAGE (FST:A#A->A)
         {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                  ec_eval f (x,y) h = ring_0 f}`] INFINITE_AVOID_FINITE) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x0:A` THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`] EC_CURVE_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `y0:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~((x0:A) IN IMAGE FST
         {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                  ec_eval f (x,y) h = ring_0 f})` THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_div f (ec_eval f (x0,y0) g)
                             (ec_eval f (x0:A,y0) h)` THEN
  SUBGOAL_THEN
   `ec_eval f (x0,y0) g IN ring_carrier f /\
    ec_eval f (x0,y0) h IN ring_carrier f /\ (c:A) IN ring_carrier f /\
    ring_mul f c (ec_eval f (x0,y0) h) = ec_eval f (x0,y0) g`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_EVAL_IN_CARRIER] THEN EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[RING_DIV; EC_EVAL_IN_CARRIER; FIELD_DIV_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
     ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) <=> c = ring_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FPOLY_NONZERO; POLY_CONST; POLY_CONST_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `z = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (c:A))`
  ASSUME_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` THEN
    ASM_REWRITE_TAC[POLY_CONST_0] THEN
    ASM_SIMP_TAC[EC_FPOLY_NONZERO; POLY_0_1_IN_RING]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `w = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (c:A)))` THEN
  SUBGOAL_THEN
   `w IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p w`
  (LABEL_TAC "wpos") THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    ASM_CASES_TAC `c = ring_0(f:A ring)` THENL
     [SUBGOAL_THEN `w:ecL = z` SUBST1_TAC THENL
       [EXPAND_TAC "w" THEN
        SUBGOAL_THEN
         `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (c:A)) =
          ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[RING_SUB_RZERO]];
        USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `z:ecL`;
                   `ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))`]
      EC_FORD_ADD) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; EC_FORD_NEG; EC_FORD_CONST;
                 GSYM ring_sub] THEN
    USE_THEN "pos" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `ec_curve(f:A ring,a1,a2,a3,a4,a6) p`))) THEN
    REWRITE_TAC[INT_MIN_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                      ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fembed(f:A ring,a1,a2,a3,a4,a6))`
  (LABEL_TAC "hom") THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_const f (c:A) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_COORDINATE_RING_ELEMENTS]; ALL_TAC] THEN
  ABBREV_TAC
   `k = ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g
          (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                    (ec_const f (c:A)) h)` THEN
  SUBGOAL_THEN
   `k IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) k =
    ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) w
             (ec_fembed(f,a1,a2,a3,a4,a6) h)`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
    REWRITE_TAC[GSYM EC_FPOLY_CONST] THEN EXPAND_TAC "w" THEN
    UNDISCH_THEN
     `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
        (ec_fembed(f,a1,a2,a3,a4,a6) h) =
      ec_fembed(f:A ring,a1,a2,a3,a4,a6) g` (SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN
    ASM_SIMP_TAC[EC_FEMBED_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(k = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `k:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 EC_FEMBED_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_eval f (x0,y0) k = ring_0(f:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] RING_HOMOMORPHISM_EC_EVAL) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "k" THEN
    DISCH_THEN(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
               MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL;
               ASSUME `g IN ring_carrier(ec_coordinate_ring
                         (f:A ring,a1,a2,a3,a4,a6))`;
               ASSUME `h IN ring_carrier(ec_coordinate_ring
                         (f:A ring,a1,a2,a3,a4,a6))`;
               ASSUME `ec_const f (c:A) IN ring_carrier(ec_coordinate_ring
                         (f:A ring,a1,a2,a3,a4,a6))`]) THEN
    REWRITE_TAC[ec_const; ec_eval] THEN
    ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_0; RING_MUL_LZERO;
                 RING_ADD_RZERO; RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < ec_ford(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `k:((1->num)->A)#((1->num)->A)`]
      EC_FORD_EMBED) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `h:((1->num)->A)#((1->num)->A)`]
      EC_FORD_EMBED) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y0:A)`; `w:ecL`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) h`] EC_FORD_MUL) THEN
    ASM_SIMP_TAC[EC_FEMBED_NONZERO] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `w:ecL`] EC_FORD_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `w:ecL`;
                 `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                       ~(ec_ford(f,a1,a2,a3,a4,a6) p w = &0)}`]
    EC_FORD_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p w`;
                 `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                       ~(ec_ford(f,a1,a2,a3,a4,a6) p w = &0)}`]
    ISUM_POS_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    USE_THEN "wpos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `&0 < ec_ford(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) w` THEN
    INT_ARITH_TAC]);;

let EC_FORD_EQ = prove
 (`!f a1 a2 a3 a4 a6:A z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p
             ==> ec_ford(f,a1,a2,a3,a4,a6) p z =
                 ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ?c. c IN ring_carrier f /\ ~(c = ring_0 f) /\
                z = ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z w`]
    EC_FORD_CONSTANT) THEN
  ASM_SIMP_TAC[RING_DIV; EC_FORD_DIV; INT_SUB_REFL; INT_LE_REFL] THEN
  ANTS_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`; `w:ecL`]
      FIELD_DIV_RMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slope used by ec_add, line functions with divisor (P) + (Q) - (P + Q) *)
(* - (O), and Miller functions with divisor m(T) - (mT) - (m - 1)(O).        *)
(* ------------------------------------------------------------------------- *)

let ec_slope = define
 `ec_slope(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x1:A,y1:A) (x2:A,y2:A) =
        if x1 = x2
        then ring_div f
              (ring_sub f
                (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                              a4))
                (ring_mul f a1 y1))
              (ring_add f (ring_mul f (ring_of_num f 2) y1)
                          (ring_add f (ring_mul f a1 x1) a3))
        else ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1)`;;

let ec_fline = define
 `(ec_fline(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) NONE (q:(A#A)option) =
        ring_1(ec_ffield(f,a1,a2,a3,a4,a6))) /\
  (ec_fline(f,a1,a2,a3,a4,a6) (SOME(x1:A,y1:A)) NONE =
        ring_1(ec_ffield(f,a1,a2,a3,a4,a6))) /\
  (ec_fline(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
        let l = ec_ffield(f,a1,a2,a3,a4,a6)
        and c = \t. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)
        and x = ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)
        and y = ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) in
        if x1 = x2 /\
           ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
           ring_0 f
        then ring_sub l x (c x1)
        else let m = ec_slope(f,a1,a2,a3,a4,a6) (x1,y1) (x2,y2) in
             let x3 = ring_sub f
                        (ring_add f (ring_pow f m 2) (ring_mul f a1 m))
                        (ring_add f a2 (ring_add f x1 x2)) in
             ring_div l
              (ring_sub l (ring_sub l y (ring_mul l (c m) x))
                          (c (ring_sub f y1 (ring_mul f m x1))))
              (ring_sub l x (c x3)))`;;

let ec_fmiller = define
 `(ec_fmiller(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (t:(A#A)option) 0 =
        ring_1(ec_ffield(f,a1,a2,a3,a4,a6))) /\
  (ec_fmiller(f,a1,a2,a3,a4,a6) t (SUC m) =
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fmiller(f,a1,a2,a3,a4,a6) t m)
          (ec_fline(f,a1,a2,a3,a4,a6)
             (group_pow (ec_group(f,a1,a2,a3,a4,a6)) t m) t))`;;

(* ------------------------------------------------------------------------- *)
(* The vertical line X - x1 through (x1,y1): its zeros are (x1,y1) and its   *)
(* negative, counted twice if they coincide, with a double pole at O.        *)
(* ------------------------------------------------------------------------- *)

let EC_FXMINUS = prove
 (`!f a1 a2 a3 a4 a6 c:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
            ec_fpoly(f,a1,a2,a3,a4,a6)
              (poly_sub f (poly_var f one) (poly_const f c)) /\
            ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
    ec_fpoly(f,a1,a2,a3,a4,a6)
      (poly_sub f (poly_var f one) (poly_const f (c:A)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_X; GSYM ec_fpoly] THEN REWRITE_TAC[POLY_CLAUSES] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th ->
        rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    ASM_SIMP_TAC[POLY_VAR; POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f (c:A)) IN
    ring_carrier(poly_ring f (:1)) /\
    ~(poly_sub f (poly_var f one) (poly_const f c) =
      ring_0(poly_ring f (:1)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; POLY_RING_CLAUSES;
                 POLY_X_MINUS_A_NONZERO; TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

(* EC_FEMBED_PAIR and EC_EVAL_COORDS are in Elliptic/hasse.ml. *)

let EC_FORD_VERTICAL = prove
 (`!f a1 a2 a3 a4 a6:A x1 y1 r.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) r
        ==> ec_ford(f,a1,a2,a3,a4,a6) r
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x1))) =
            ((if r = SOME(x1,y1) then &1 else &0) +
             (if r = ec_neg(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) then &1 else &0)) -
            &2 * (if r = NONE then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier f /\ y1 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x1:A`]
    EC_FXMINUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xp") STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `ec_curve(f:A ring,a1,a2,a3,a4,a6) r`)) THEN
  SPEC_TAC(`r:(A#A)option`,`r:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "xp" SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `poly_sub f (poly_var f one) (poly_const f (x1:A))`]
      EC_FORD_FPOLY_NONE) THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; POLY_RING_CLAUSES;
      POLY_X_MINUS_A_NONZERO; POLY_DEG_X_MINUS_A; TRIVIAL_RING_10;
      FIELD_NONTRIVIAL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ y0 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ASM_CASES_TAC `x0:A = x1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y0:A`] EC_FORD_XMINUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `y0:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    SUBGOAL_THEN `ring_add f (ring_mul f a1 x1) (a3:A) IN ring_carrier f`
    MP_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    SPEC_TAC(`ring_add f (ring_mul f a1 x1) (a3:A)`,`t:A`) THEN
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `y1:A`; `t:A`] (RING_RULE
       `!r x t:A. x IN ring_carrier r /\ t IN ring_carrier r ==>
          (x = ring_neg r (ring_add r x t) <=>
           ring_add r (ring_mul r (ring_of_num r 2) x) t = ring_0 r)`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(ISPECL [`f:A ring`; `y0:A`; `y1:A`; `t:A`] (RING_RULE
       `!r x y t:A. x IN ring_carrier r /\ y IN ring_carrier r /\
          t IN ring_carrier r /\ ring_add r y (ring_add r x t) = ring_0 r
          ==> (x = y <=>
               ring_add r (ring_mul r (ring_of_num r 2) x) t = ring_0 r) /\
              x = ring_neg r (ring_add r y t)`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV];
    REMOVE_THEN "xp" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `g = ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_X f)
          (ec_const f (x1:A))` THEN
  SUBGOAL_THEN `g IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [EXPAND_TAC "g" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x1)) =
    ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[EC_FPOLY_CONST] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th ->
        rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x1)) =
        ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`));
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `g:((1->num)->A)#((1->num)->A)`]
    EC_FORD_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_eval f (x0,y0) g = ring_sub f x0 (x1:A)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] RING_HOMOMORPHISM_EC_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> EXPAND_TAC "g" THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    ASM_SIMP_TAC[EC_EVAL_COORDS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A function z whose norm z * conj(z) is -(X - x1)(X - x2)(X - x3) and that *)
(* vanishes at three points Pi = (xi,yi) has divisor (P1) + (P2) + (P3) -    *)
(* 3(O), provided z does not vanish at both r and -r unless r = -r.          *)
(* ------------------------------------------------------------------------- *)

let EC_NEG_EQ_SWAP = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> (p = ec_neg(f,a1,a2,a3,a4,a6) q <=>
             ec_neg(f,a1,a2,a3,a4,a6) p = q)`,
  MESON_TAC[EC_NEG_NEG]);;

let EC_FORD_NORM = prove
 (`!f a1 a2 a3 a4 a6:A r z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) r /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) r z +
            ec_ford(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) r) z =
            ec_ford(f,a1,a2,a3,a4,a6) r
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                 (ec_fconj(f,a1,a2,a3,a4,a6) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_fconj(f,a1,a2,a3,a4,a6) z IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ec_fconj(f,a1,a2,a3,a4,a6) z =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `z:ecL`;
                 `ec_fconj(f:A ring,a1,a2,a3,a4,a6) z`]
    EC_FORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_neg(f:A ring,a1,a2,a3,a4,a6) r`; `z:ecL`]
    EC_FORD_CONJ) THEN
  ASM_SIMP_TAC[EC_CURVE_NEG; EC_NEG_NEG]);;

let EC_FORD_CUBIC_NORM = prove
 (`!f a1 a2 a3 a4 a6:A g x1 y1 x2 y2 x3 y3.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x3,y3)) /\
        ec_eval f (x1,y1) g = ring_0 f /\
        ec_eval f (x2,y2) g = ring_0 f /\
        ec_eval f (x3,y3) g = ring_0 f /\
        (!x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
               ec_eval f (x,y) g = ring_0 f /\
               ec_eval f
                (x,ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)))
                g = ring_0 f
               ==> ring_add f (ring_mul f (ring_of_num f 2) y)
                              (ring_add f (ring_mul f a1 x) a3) = ring_0 f) /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fembed(f,a1,a2,a3,a4,a6) g)
          (ec_fconj(f,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) g)) =
        ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x1)))
            (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x2)))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x3)))))
        ==> ~(ec_fembed(f,a1,a2,a3,a4,a6) g =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> ec_ford(f,a1,a2,a3,a4,a6) r
                      (ec_fembed(f,a1,a2,a3,a4,a6) g) =
                    (((if r = SOME(x1,y1) then &1 else &0) +
                      (if r = SOME(x2,y2) then &1 else &0)) +
                     (if r = SOME(x3,y3) then &1 else &0)) -
                    &3 * (if r = NONE then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "S" o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ y1 IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ y2 IN ring_carrier f /\
    (x3:A) IN ring_carrier f /\ y3 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; t]
      EC_FXMINUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))
   [`x1:A`; `x2:A`; `x3:A`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) g IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ec_fconj(f,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) g) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x2)))
       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x3))) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x1)))
       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x2)))
         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x3)))) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_fconj(f:A ring,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) g)`]
   FIELD_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(g = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ec_fembed(f,a1,a2,a3,a4,a6) g =
                   ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. ec_curve(f,a1,a2,a3,a4,a6) r
        ==> ec_ford(f,a1,a2,a3,a4,a6) r (ec_fembed(f,a1,a2,a3,a4,a6) g) +
            ec_ford(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) r)
              (ec_fembed(f,a1,a2,a3,a4,a6) g) =
            (ec_ford(f,a1,a2,a3,a4,a6) r
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x1))) +
             ec_ford(f,a1,a2,a3,a4,a6) r
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x2)))) +
            ec_ford(f,a1,a2,a3,a4,a6) r
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x3)))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:(A#A)option`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`]
      EC_FORD_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[EC_FORD_NEG; EC_FORD_MUL; RING_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. ~(ec_eval f (a,b) g = ring_0 f)
            ==> ~(SOME(a,b) = SOME(x1,y1)) /\ ~(SOME(a,b) = SOME(x2,y2)) /\
                ~(SOME(a,b) = SOME(x3,y3))`
  (LABEL_TAC "off") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `~(ec_eval f (a,b) g = ring_0(f:A ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    REMOVE_THEN "key" (MP_TAC o SPEC `NONE:(A#A)option`) THEN
    ASM_REWRITE_TAC[ec_neg] THEN
    MAP_EVERY (fun (x,y) ->
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     x; y; `NONE:(A#A)option`] EC_FORD_VERTICAL))
     [`x1:A`,`y1:A`; `x2:A`,`y2:A`; `x3:A`,`y3:A`] THEN
    ASM_REWRITE_TAC[ec_neg; option_DISTINCT] THEN
    REPLICATE_TAC 3 (DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ y0 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[option_DISTINCT] THEN
  ASM_CASES_TAC `ec_eval f (x0,y0) g = ring_0 (f:A ring)` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `g:((1->num)->A)#((1->num)->A)`]
      EC_FORD_EMBED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REMOVE_THEN "off" (MP_TAC o SPECL [`x0:A`; `y0:A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV] THEN
  REMOVE_THEN "key" (MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun (x,y) ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   x; y; `SOME(x0:A,y0:A)`] EC_FORD_VERTICAL))
   [`x1:A`,`y1:A`; `x2:A`,`y2:A`; `x3:A`,`y3:A`] THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  REPLICATE_TAC 3 (DISCH_THEN SUBST1_TAC) THEN
  MAP_EVERY (fun (x,y) ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y0:A)`; mk_comb(`SOME:A#A->(A#A)option`,
                                               mk_pair(x,y))]
      EC_NEG_EQ_SWAP))
   [`x1:A`,`y1:A`; `x2:A`,`y2:A`; `x3:A`,`y3:A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPLICATE_TAC 3 (DISCH_THEN SUBST1_TAC) THEN
  ASM_CASES_TAC
   `ring_add f (ring_mul f (ring_of_num f 2) y0)
               (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)` THENL
   [SUBGOAL_THEN
     `ec_neg(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) = SOME(x0:A,y0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
      MP_TAC(ISPECL [`f:A ring`; `y0:A`;
                     `ring_add f (ring_mul f a1 x0) (a3:A)`]
       (RING_RULE
         `!r x t:A. x IN ring_carrier r /\ t IN ring_carrier r ==>
            (ring_neg r (ring_add r x t) = x <=>
             ring_add r (ring_mul r (ring_of_num r 2) x) t = ring_0 r)`)) THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL];
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_eval f
       (x0,ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x0) a3))) g =
      ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ring_add f (ring_mul f (ring_of_num f 2) y0)
                   (ring_add f (ring_mul f a1 x0) a3) =
        ring_0 (f:A ring))` THEN
    REWRITE_TAC[] THEN REMOVE_THEN "S" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_neg] THEN
  REMOVE_THEN "off" (MP_TAC o SPECL
   [`x0:A`;
    `ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x0) a3)):A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`;
                 `ring_neg f
                   (ring_add f y0 (ring_add f (ring_mul f a1 x0) a3)):A`;
                 `g:((1->num)->A)#((1->num)->A)`]
    EC_FORD_EMBED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y0:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[ec_neg];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The line Y = m X + c through P and Q: the norm of Y - m X - c and the     *)
(* slope used by ec_add.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_LINE_NORM_RING = prove
 (`!r x y a1 a2 a3 a4 a6 m c x1 x2 x3:A.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        m IN ring_carrier r /\ c IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\ x3 IN ring_carrier r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
                      (ring_add r (ring_mul r a4 x) a6)) /\
        ring_add r x1 (ring_add r x2 x3) =
        ring_sub r (ring_add r (ring_pow r m 2) (ring_mul r a1 m)) a2 /\
        ring_add r (ring_mul r x1 x2)
          (ring_add r (ring_mul r x1 x3) (ring_mul r x2 x3)) =
        ring_sub r a4
          (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r m c))
                      (ring_add r (ring_mul r a1 c) (ring_mul r a3 m))) /\
        ring_mul r x1 (ring_mul r x2 x3) =
        ring_sub r (ring_add r (ring_pow r c 2) (ring_mul r a3 c)) a6
        ==> ring_mul r (ring_sub r (ring_sub r y (ring_mul r m x)) c)
              (ring_sub r
                (ring_sub r
                  (ring_neg r (ring_add r y (ring_add r (ring_mul r a1 x) a3)))
                  (ring_mul r m x))
                c) =
            ring_neg r
             (ring_mul r (ring_sub r x x1)
               (ring_mul r (ring_sub r x x2) (ring_sub r x x3)))`,
  RING_TAC);;

let EC_FLINE_NORM = prove
 (`!f a1 a2 a3 a4 a6 m c x1 x2 x3:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        m IN ring_carrier f /\ c IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
        ring_add f x1 (ring_add f x2 x3) =
        ring_sub f (ring_add f (ring_pow f m 2) (ring_mul f a1 m)) a2 /\
        ring_add f (ring_mul f x1 x2)
          (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)) =
        ring_sub f a4
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f m c))
                      (ring_add f (ring_mul f a1 c) (ring_mul f a3 m))) /\
        ring_mul f x1 (ring_mul f x2 x3) =
        ring_sub f (ring_add f (ring_pow f c 2) (ring_mul f a3 c)) a6
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f m))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))
              (ec_fconj(f,a1,a2,a3,a4,a6)
                (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f m))
                      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))) =
            ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x1)))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x2)))
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x3)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM
   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)` o
   check (is_eq o concl))) THEN
  FIRST_ASSUM(fun th ->
    CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV th))) THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t) IN
            ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if can (term_match [] `ring_homomorphism(r,r') (h:A->B)`) (concl th)
      then MP_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
             (CONJ th (ASSUME `(t:A) IN ring_carrier f`)))
      else failwith "") THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fconj(f,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_X (f:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_X; GSYM ec_fpoly] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[POLY_VAR; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f m) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
    CONV_TAC(LAND_CONV(RAND_CONV(RING_HOMOMORPHISM_IMAGE_CONV
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th))))) o
    check (fun th -> can (term_match [] `ring_monomorphism(r,r') (h:B->C)`)
                         (concl th) &&
                     rand(concl th) =
                     `ec_fconj(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  ASM_SIMP_TAC[POLY_CONST] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f m)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x3)`]
   EC_LINE_NORM_RING) THEN
  ASM_SIMP_TAC[]);;

let EC_FLINE_LINEAR = prove
 (`!f a1 a2 a3 a4 a6 m c:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        m IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
             (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_Y f)
               (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                 (ec_const f m) (ec_X f)))
             (ec_const f c) IN
            ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            ec_fembed(f,a1,a2,a3,a4,a6)
             (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
               (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_Y f)
                 (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                   (ec_const f m) (ec_X f)))
               (ec_const f c)) =
            ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f m))
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            (!x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
                   ==> ec_eval f (x,y)
                        (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                          (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                            (ec_Y f)
                            (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                              (ec_const f m) (ec_X f)))
                          (ec_const f c)) =
                       ring_sub f (ring_sub f y (ring_mul f m x)) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_const f m IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f c IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FFIELD_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[EC_FPOLY_CONST] THEN
    FIRST_ASSUM((fun th ->
      CONV_TAC(LAND_CONV(RING_HOMOMORPHISM_IMAGE_CONV
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)))) o
      check (fun th ->
        rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    REFL_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ y IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`] RING_HOMOMORPHISM_EC_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      CONV_TAC(LAND_CONV(RING_HOMOMORPHISM_IMAGE_CONV th))) THEN
    ASM_SIMP_TAC[EC_EVAL_COORDS]]);;

let EC_ADD_SLOPE = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
        if x1 = x2 /\
           ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
           ring_0 f
        then NONE
        else let m = ec_slope(f,a1,a2,a3,a4,a6) (x1,y1) (x2,y2) in
             let x3 = ring_sub f (ring_add f (ring_pow f m 2)
                                             (ring_mul f a1 m))
                                 (ring_add f a2 (ring_add f x1 x2)) in
             SOME(x3,ring_sub f
                      (ring_neg f
                        (ring_add f (ring_mul f (ring_add f m a1) x3)
                                    (ring_sub f y1 (ring_mul f m x1))))
                      a3)`,
  REWRITE_TAC[ec_add; ec_slope] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let EC_SLOPE = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2 /\
          ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
          ring_0 f)
        ==> ec_slope(f,a1,a2,a3,a4,a6) (x1,y1) (x2,y2) IN ring_carrier f /\
            (if x1 = x2
             then y2 = y1 /\
                  ring_mul f (ec_slope(f,a1,a2,a3,a4,a6) (x1,y1) (x2,y2))
                   (ring_add f (ring_mul f (ring_of_num f 2) y1)
                               (ring_add f (ring_mul f a1 x1) a3)) =
                  ring_sub f
                   (ring_add f
                     (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                     (ring_add f
                       (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                       a4))
                   (ring_mul f a1 y1)
             else ring_mul f (ec_slope(f,a1,a2,a3,a4,a6) (x1,y1) (x2,y2))
                    (ring_sub f x2 x1) = ring_sub f y2 y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_slope] THEN
  ASM_CASES_TAC `x1:A = x2` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `y2:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    SUBGOAL_THEN
     `~(ring_add f (ring_mul f (ring_of_num f 2) y1)
                   (ring_add f (ring_mul f a1 x1) a3) = ring_0 (f:A ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(ring_add f y1 (ring_add f y1 (ring_add f (ring_mul f a1 x1) a3)) =
          ring_0 (f:A ring))` THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN RING_CARRIER_TAC];
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    SUBGOAL_THEN `~(ring_sub f x2 x1:A = ring_0 f)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
      UNDISCH_TAC `~(x1:A = x2)` THEN
      CONV_TAC(LAND_CONV(RAND_CONV SYM_CONV)) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_SUB];
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_SIMP_TAC[RING_SUB]]]);;

let EC_LINE_VIETA = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2 m:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        m IN ring_carrier f /\
        (if x1 = x2
         then y2 = y1 /\
              ring_mul f m (ring_add f (ring_mul f (ring_of_num f 2) y1)
                                       (ring_add f (ring_mul f a1 x1) a3)) =
              ring_sub f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                             a4))
               (ring_mul f a1 y1)
         else ring_mul f m (ring_sub f x2 x1) = ring_sub f y2 y1)
        ==> let c = ring_sub f y1 (ring_mul f m x1)
            and x3 = ring_sub f (ring_add f (ring_pow f m 2) (ring_mul f a1 m))
                                (ring_add f a2 (ring_add f x1 x2)) in
            ring_add f x1 (ring_add f x2 x3) =
            ring_sub f (ring_add f (ring_pow f m 2) (ring_mul f a1 m)) a2 /\
            ring_add f (ring_mul f x1 x2)
              (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)) =
            ring_sub f a4
              (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f m c))
                          (ring_add f (ring_mul f a1 c) (ring_mul f a3 m))) /\
            ring_mul f x1 (ring_mul f x2 x3) =
            ring_sub f (ring_add f (ring_pow f c 2) (ring_mul f a3 c)) a6 /\
            y2 = ring_add f (ring_mul f m x2) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `m:A`]
    EC_SLOPE_PARAMETRIZE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier f /\ y1 IN ring_carrier f /\
                (x2:A) IN ring_carrier f /\ y2 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_cond(concl th) || can (term_match [] `ec_curve E (p:(A#A)option)`)
                                (concl th)))) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `a6:A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `a4:A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `y2:A`)) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The divisors of line functions and Miller functions.                      *)
(* ------------------------------------------------------------------------- *)

let EC_FLINE_AFFINE = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2))
        ==> ec_fline(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fline(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> ec_ford(f,a1,a2,a3,a4,a6) r
                      (ec_fline(f,a1,a2,a3,a4,a6) (SOME(x1,y1))
                                                  (SOME(x2,y2))) =
                    ((if r = SOME(x1,y1) then &1 else &0) +
                     (if r = SOME(x2,y2) then &1 else &0)) -
                    ((if r = ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1))
                                                      (SOME(x2,y2))
                      then &1 else &0) +
                     (if r = NONE then &1 else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ y1 IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ y2 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] EC_CURVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_fline; EC_ADD_SLOPE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EC_ADD_SLOPE]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)) THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
    ring_0 (f:A ring)` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC o
      check (is_conj o concl)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x2:A`]
      EC_FXMINUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun th -> REWRITE_TAC[th])) THEN
    X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x2:A`; `y1:A`; `r:(A#A)option`] EC_FORD_VERTICAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ec_neg(f,a1,a2,a3,a4,a6) (SOME(x2,y1)) = SOME(x2:A,y2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN RING_TAC;
      INT_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(rand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                 `ec_slope(f:A ring,a1,a2,a3,a4,a6) (x1,y1) (x2,y2)`]
    EC_LINE_VIETA) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> lhs(concl th) = `y2:A`)) THEN
  ABBREV_TAC `m = ec_slope(f:A ring,a1,a2,a3,a4,a6) (x1,y1) (x2,y2)` THEN
  ABBREV_TAC `c = ring_sub f y1 (ring_mul f m (x1:A))` THEN
  ABBREV_TAC `x3 = ring_sub f (ring_add f (ring_pow f m 2) (ring_mul f a1 m))
                              (ring_add f a2 (ring_add f x1 (x2:A)))` THEN
  ABBREV_TAC `y3 = ring_sub f (ring_neg f (ring_add f
                     (ring_mul f (ring_add f m a1) x3) c)) (a3:A)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f /\ x3 IN ring_carrier f /\
                y3 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["y3"; "x3"; "c"] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `g = ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
         (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_Y f)
           (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
             (ec_const f m) (ec_X f)))
         (ec_const f (c:A))` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:A`; `c:A`] EC_FLINE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "emb") (LABEL_TAC "ev"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:A`; `c:A`; `x1:A`; `x2:A`; `x3:A`] EC_FLINE_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "emb" (SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `ec_curve(f,a1,a2,a3,a4,a6)
     (SOME(x3:A,
           ring_neg f (ring_add f y3 (ring_add f (ring_mul f a1 x3) a3))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x3:A,y3:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[ec_neg];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_eval f (x1,y1) g = ring_0 f /\ ec_eval f (x2,y2) g = ring_0 f /\
    ec_eval f
     (x3,ring_neg f (ring_add f y3 (ring_add f (ring_mul f a1 x3) a3))) g =
    ring_0 (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_sub f y1 (ring_mul f m x1) = (c:A)`;
      UNDISCH_TAC `ring_add f (ring_mul f m x2) c = (y2:A)`;
      UNDISCH_TAC
       `ring_sub f
         (ring_neg f (ring_add f (ring_mul f (ring_add f m a1) x3) c))
         a3 = (y3:A)`] THEN
    PURE_GEN_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
          ec_eval f (x,y) g = ring_0 f /\
          ec_eval f
           (x,ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))) g =
          ring_0 f
          ==> ring_add f (ring_mul f (ring_of_num f 2) y)
                         (ring_add f (ring_mul f a1 x) a3) = ring_0 (f:A ring)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ y IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`ec_eval f (x,y) g = ring_0(f:A ring)`;
      `ec_eval f
        (x,ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))) g =
       ring_0(f:A ring)`] THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
    PURE_GEN_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`; `x1:A`; `y1:A`;
                 `x2:A`; `y2:A`; `x3:A`;
                 `ring_neg f
                   (ring_add f y3 (ring_add f (ring_mul f a1 x3) a3)):A`]
    EC_FORD_CUBIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ordl")) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x3:A`]
    EC_FXMINUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) g IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
  X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (x3:A)))`]
    EC_FORD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ordl" (MP_TAC o SPEC `r:(A#A)option`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x3:A`; `y3:A`; `r:(A#A)option`] EC_FORD_VERTICAL) THEN
  ASM_REWRITE_TAC[ec_neg] THEN DISCH_THEN SUBST1_TAC THEN
  INT_ARITH_TAC);;

let EC_FLINE = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_fline(f,a1,a2,a3,a4,a6) p q IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fline(f,a1,a2,a3,a4,a6) p q =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> ec_ford(f,a1,a2,a3,a4,a6) r
                      (ec_fline(f,a1,a2,a3,a4,a6) p q) =
                    ((if r = p then &1 else &0) + (if r = q then &1 else &0)) -
                    ((if r = ec_add(f,a1,a2,a3,a4,a6) p q then &1 else &0) +
                     (if r = NONE then &1 else &0))`,
  let tac =
    STRIP_TAC THEN REWRITE_TAC[ec_fline; ec_add] THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FFIELD_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; EC_FORD_1] THEN
    REPEAT STRIP_TAC THEN INT_ARITH_TAC in
  REPLICATE_TAC 6 GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  CONJ_TAC THENL [GEN_TAC THEN tac; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL [tac; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x2:A`; `y2:A`] THEN
  STRIP_TAC THEN MATCH_MP_TAC EC_FLINE_AFFINE THEN ASM_REWRITE_TAC[]);;

let EC_FMILLER = prove
 (`!f a1 a2 a3 a4 a6:A t m.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) t
        ==> ec_fmiller(f,a1,a2,a3,a4,a6) t m IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fmiller(f,a1,a2,a3,a4,a6) t m =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> ec_ford(f,a1,a2,a3,a4,a6) r
                      (ec_fmiller(f,a1,a2,a3,a4,a6) t m) =
                    (&m * (if r = t then &1 else &0) -
                     (if r = group_pow (ec_group(f,a1,a2,a3,a4,a6)) t m
                      then &1 else &0)) -
                    (&m - &1) * (if r = NONE then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ec_fmiller; group_pow; RING_1; FIELD_NONTRIVIAL;
                 EC_FORD_1] THEN
    REPEAT STRIP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ih"))) THEN
  ABBREV_TAC `s = group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) t m` THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `t:(A#A)option`;
                   `m:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) t (SUC m) =
    ec_add(f:A ring,a1,a2,a3,a4,a6) s t`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[group_pow] THEN MATCH_MP_TAC EC_ADD_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:(A#A)option`; `t:(A#A)option`] EC_FLINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "line"))) THEN
  ASM_SIMP_TAC[ec_fmiller; RING_MUL; FIELD_MUL_EQ_0] THEN
  X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `ec_fmiller(f:A ring,a1,a2,a3,a4,a6) t m`;
                 `ec_fline(f:A ring,a1,a2,a3,a4,a6) s t`] EC_FORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `r:(A#A)option`) THEN
  REMOVE_THEN "line" (MP_TAC o SPEC `r:(A#A)option`) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Elements of L with all coefficients in a subfield s of F.                 *)
(* ------------------------------------------------------------------------- *)

let ec_frat = define
 `ec_frat(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (s:A->bool) (z:ecL) <=>
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ?u v u' v'.
          (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
          (u',v') IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
          ~((u',v') = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
          (!m. u m IN s /\ v m IN s /\ u' m IN s /\ v' m IN s) /\
          ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                   (ec_fembed(f,a1,a2,a3,a4,a6) (u',v')) =
          ec_fembed(f,a1,a2,a3,a4,a6) (u,v)`;;

(* ------------------------------------------------------------------------- *)
(* Polynomials with coefficients in a subring, and the resulting subrings    *)
(* of the quadratic ring and of the coordinate ring.                         *)
(* ------------------------------------------------------------------------- *)

let POLY_SUBRING_COEFFS = prove
 (`!(f:A ring) s (v:V->bool).
        s subring_of f
        ==> {p | p IN ring_carrier(poly_ring f v) /\ !m. p m IN s}
            subring_of poly_ring f v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; poly_0; poly_1; poly_const; poly_neg;
              poly_add; poly_mul] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR] THEN
  ASM_SIMP_TAC[COND_ID; IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG;
               IN_SUBRING_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[IN_SUBRING_MUL]);;

let POLY_CONST_COEFFS = prove
 (`!(f:A ring) s (v:V->bool) c.
        s subring_of f /\ c IN s
        ==> poly_const f c IN
            {p | p IN ring_carrier(poly_ring f v) /\ !m. p m IN s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM; POLY_CONST] THEN
  REWRITE_TAC[poly_const] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0]);;

let POLY_VAR_COEFFS = prove
 (`!(f:A ring) s (v:V->bool) x.
        s subring_of f /\ x IN v
        ==> poly_var f x IN
            {p | p IN ring_carrier(poly_ring f v) /\ !m. p m IN s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM; POLY_VAR] THEN
  ASM_REWRITE_TAC[poly_var] THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]);;

let QUADRATIC_SUBRING_CROSS = prove
 (`!(r:A ring) p q t.
        t subring_of r /\ p IN t /\ q IN t
        ==> (t CROSS t) subring_of quadratic_ring r (p,q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ q IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[subring_of; SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; IN_CROSS; IN_SUBRING_0; IN_SUBRING_1;
    IN_SUBRING_NEG; IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_SUB] THEN
  ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]);;

(* Membership of a ring expression in the subring t, given t subring_of r. *)

let SUBRING_IN_TAC =
  let rules = map (REWRITE_RULE[IMP_CONJ])
    [IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_SUB; IN_SUBRING_NEG;
     IN_SUBRING_POW] in
  fun sth ->
    let ths = map (fun th -> REWRITE_RULE[IMP_IMP] (MATCH_MP th sth)) rules in
    REPEAT(CONJ_TAC ORELSE FIRST(map MATCH_MP_TAC ths));;

let EC_COEFFS_SUBRING = prove
 (`!f a1 a2 a3 a4 a6:A s.
        s subring_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s
        ==> {p | p IN ring_carrier(poly_ring f (:1)) /\ !m. p m IN s} CROSS
            {p | p IN ring_carrier(poly_ring f (:1)) /\ !m. p m IN s}
            subring_of ec_coordinate_ring(f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_coordinate_ring] THEN
  MATCH_MP_TAC QUADRATIC_SUBRING_CROSS THEN
  FIRST_ASSUM(ASSUME_TAC o ISPEC `(:1)` o MATCH_MP POLY_SUBRING_COEFFS) THEN
  ASM_REWRITE_TAC[ec_linear; ec_cubic] THEN
  FIRST_ASSUM(fun th -> SUBRING_IN_TAC th) THEN
  ASM_SIMP_TAC[POLY_CONST_COEFFS; POLY_VAR_COEFFS; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Fractions with numerator and denominator in a subring form a subfield.    *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_OF_FRACTIONS = prove
 (`!(r:A ring) (l:B ring) (h:A->B) t.
        field l /\ ring_monomorphism(r,l) h /\ t subring_of r
        ==> {z | z IN ring_carrier l /\
                 ?x y. x IN t /\ y IN t /\ ~(y = ring_0 r) /\
                       ring_mul l z (h y) = h x} subfield_of l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!a:A. a IN t ==> a IN ring_carrier r /\
                                 (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) t`]
    SUBFIELD_OF_SUBRING_QUOTIENTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_UNIT; IMP_CONJ;
                 FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `a:A`; `b:A`] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_SIMP_TAC[RING_DIV] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) b`] FIELD_MUL_LINV) THEN
    ASM_SIMP_TAC[ring_div] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`(h:A->B) a`,`u:B`) THEN SPEC_TAC(`(h:A->B) b`,`v:B`) THEN
    REPEAT STRIP_TAC THEN RING_TAC THEN ASM_SIMP_TAC[RING_INV];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(h:A->B) a`; `(h:A->B) b`; `a:A`; `b:A`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((h:A->B) b = ring_0 l)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) b`] FIELD_MUL_RINV) THEN
    ASM_SIMP_TAC[ring_div] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(h:A->B) b IN ring_carrier l` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`(h:A->B) b`,`v:B`) THEN
    REPEAT STRIP_TAC THEN RING_TAC THEN ASM_SIMP_TAC[RING_INV]]);;

let IN_SUBFIELD_DIV = prove
 (`!r h x y:A. h subfield_of r /\ x IN h /\ y IN h ==> ring_div r x y IN h`,
  SIMP_TAC[ring_div; IN_SUBFIELD_MUL; IN_SUBFIELD_INV]);;

let IN_SUBFIELD_MUL_CANCEL = prove
 (`!r h x y:A.
        h subfield_of r /\ x IN ring_carrier r /\ y IN h /\
        ~(y = ring_0 r) /\ ring_mul r x y IN h
        ==> x IN h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `h:A->bool`; `y:A`] IN_SUBFIELD_LINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `x = ring_mul r (ring_mul r x y) (ring_inv r y):A`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `y:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mul r y (ring_inv r y):A = ring_1 r` THEN
    UNDISCH_TAC `(y:A) IN ring_carrier r` THEN
    UNDISCH_TAC `(x:A) IN ring_carrier r` THEN
    SPEC_TAC(`ring_inv r y:A`,`w:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ASM_SIMP_TAC[IN_SUBFIELD_MUL]]);;

let IN_SUBFIELD_NUM = prove
 (`!(r:A ring) h n. h subfield_of r ==> ring_of_num r n IN h`,
  SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; IN_SUBRING_NUM]);;

let FORALL_UNWIND_PAIR = prove
 (`!P (a:A) (b:B). (!x y. a = x /\ b = y ==> P x y) <=> P a b`,
  MESON_TAC[]);;

let IN_SET_COND = prove
 (`!b x y (s:A->bool). x IN s /\ y IN s ==> (if b then x else y) IN s`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* Membership of a field expression in the subfields among the assumptions, *)
(* also using assumptions of the form !x. ... ==> t IN h.                   *)

let SUBFIELDS_IN_TAC : tactic =
  let rules = map (REWRITE_RULE[IMP_CONJ])
    [IN_SUBFIELD_ADD; IN_SUBFIELD_MUL; IN_SUBFIELD_SUB; IN_SUBFIELD_NEG;
     IN_SUBFIELD_POW; IN_SUBFIELD_INV; IN_SUBFIELD_DIV]
  and is_inrule tm =
    let bod = snd(strip_forall tm) in
    is_imp bod && is_binary "IN" (rand bod) in
  fun (asl,_ as g) ->
    let aths = map snd asl in
    let sths = filter (is_binary "subfield_of" o concl) aths
    and extra = filter (is_inrule o concl) aths in
    let ths = flat(map (fun sth ->
                 map (fun th -> REWRITE_RULE[IMP_IMP] (MATCH_MP th sth)) rules)
               sths)
    and facts = flat(map (fun sth ->
                   map (fun th -> MATCH_MP th sth)
                     [IN_SUBFIELD_NUM; IN_SUBFIELD_0; IN_SUBFIELD_1]) sths) in
    (REPEAT(CONJ_TAC ORELSE FIRST(map MATCH_ACCEPT_TAC facts) ORELSE
            FIRST(map MATCH_MP_TAC (IN_SET_COND::(extra @ ths)))) THEN
     ASM_REWRITE_TAC[]) g;;

(* ------------------------------------------------------------------------- *)
(* The rational elements form a subfield of L.                               *)
(* ------------------------------------------------------------------------- *)

let EC_FRAT_SUBFIELD = prove
 (`!f a1 a2 a3 a4 a6:A s.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s
        ==> {z | ec_frat(f,a1,a2,a3,a4,a6) s z} subfield_of
            ec_ffield(f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                 `{p | p IN ring_carrier(poly_ring f (:1)) /\
                       !m. p m IN (s:A->bool)} CROSS
                  {p | p IN ring_carrier(poly_ring f (:1)) /\
                       !m. p m IN (s:A->bool)}`]
         SUBFIELD_OF_FRACTIONS) THEN
  ASM_SIMP_TAC[EC_FFIELD_BASICS; EC_COEFFS_SUBRING;
               SUBFIELD_IMP_SUBRING_OF] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:ecL` THEN
  REWRITE_TAC[IN_ELIM_THM; ec_frat; EXISTS_PAIR_THM; IN_CROSS;
              FORALL_AND_THM] THEN
  ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER] THEN
  AP_TERM_TAC THEN REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN CONV_TAC TAUT);;

let EC_FRAT_EMBED = prove
 (`!f a1 a2 a3 a4 a6:A s u v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1)) /\
        (!m. u m IN s /\ v m IN s)
        ==> ec_frat(f,a1,a2,a3,a4,a6) s (ec_fembed(f,a1,a2,a3,a4,a6) (u,v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_frat] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    INTEGRAL_DOMAIN_EC_COORDINATE_RING) THEN
  ASM_REWRITE_TAC[integral_domain] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_1(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) =
                (poly_1 f,poly_0 f):((1->num)->A)#((1->num)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_coordinate_ring] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; EC_LINEAR_CUBIC;
                 POLY_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`u:(1->num)->A`; `v:(1->num)->A`; `poly_1 f:(1->num)->A`;
    `poly_0 f:(1->num)->A`] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[poly_1; poly_0; POLY_CONST; RING_0; RING_1] THEN
  REWRITE_TAC[poly_const] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBFIELD_0; IN_SUBFIELD_1];
    MATCH_MP_TAC RING_MUL_RID THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Basic rational elements and closure properties.                           *)
(* ------------------------------------------------------------------------- *)

let EC_FRAT_CONST = prove
 (`!f a1 a2 a3 a4 a6:A s c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\ c IN s
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_fpoly] THEN
  MATCH_MP_TAC EC_FRAT_EMBED THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`; `(:1)`; `c:A`]
    POLY_CONST_COEFFS) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`; `(:1)`; `ring_0 f:A`]
    POLY_CONST_COEFFS) THEN
  ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; IN_SUBFIELD_0; IN_ELIM_THM;
               GSYM poly_0] THEN
  MESON_TAC[]);;

let EC_FRAT_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A s.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) /\
            ec_frat(f,a1,a2,a3,a4,a6) s
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_X; ec_Y] THEN
  MATCH_MP_TAC EC_FRAT_EMBED THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`; `(:1)`; `one`]
    POLY_VAR_COEFFS) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`; `(:1)`; `ring_0 f:A`]
    POLY_CONST_COEFFS) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`; `(:1)`; `ring_1 f:A`]
    POLY_CONST_COEFFS) THEN
  ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; IN_SUBFIELD_0; IN_SUBFIELD_1;
               IN_ELIM_THM; GSYM poly_0; GSYM poly_1; IN_UNIV] THEN
  MESON_TAC[]);;

let EC_FRAT_SUBFIELD_TAC th tms =
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`] EC_FRAT_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL tms o MATCH_MP (REWRITE_RULE[IMP_CONJ] th)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM];;

let EC_FRAT_ADD = prove
 (`!f a1 a2 a3 a4 a6:A s z w.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_frat(f,a1,a2,a3,a4,a6) s z /\ ec_frat(f,a1,a2,a3,a4,a6) s w
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  EC_FRAT_SUBFIELD_TAC IN_SUBFIELD_ADD [`z:ecL`; `w:ecL`]);;

let EC_FRAT_NEG = prove
 (`!f a1 a2 a3 a4 a6:A s z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_frat(f,a1,a2,a3,a4,a6) s z
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z)`,
  EC_FRAT_SUBFIELD_TAC IN_SUBFIELD_NEG [`z:ecL`]);;

let EC_FRAT_SUB = prove
 (`!f a1 a2 a3 a4 a6:A s z w.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_frat(f,a1,a2,a3,a4,a6) s z /\ ec_frat(f,a1,a2,a3,a4,a6) s w
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  EC_FRAT_SUBFIELD_TAC IN_SUBFIELD_SUB [`z:ecL`; `w:ecL`]);;

let EC_FRAT_MUL = prove
 (`!f a1 a2 a3 a4 a6:A s z w.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_frat(f,a1,a2,a3,a4,a6) s z /\ ec_frat(f,a1,a2,a3,a4,a6) s w
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  EC_FRAT_SUBFIELD_TAC IN_SUBFIELD_MUL [`z:ecL`; `w:ecL`]);;

let EC_FRAT_INV = prove
 (`!f a1 a2 a3 a4 a6:A s z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_frat(f,a1,a2,a3,a4,a6) s z
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ring_inv (ec_ffield(f,a1,a2,a3,a4,a6)) z)`,
  EC_FRAT_SUBFIELD_TAC IN_SUBFIELD_INV [`z:ecL`]);;

let EC_FRAT_DIV = prove
 (`!f a1 a2 a3 a4 a6:A s z w.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_frat(f,a1,a2,a3,a4,a6) s z /\ ec_frat(f,a1,a2,a3,a4,a6) s w
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
              (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  EC_FRAT_SUBFIELD_TAC IN_SUBFIELD_DIV [`z:ecL`; `w:ecL`]);;

let EC_FRAT_CONST_IN = prove
 (`!f a1 a2 a3 a4 a6:A s c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        c IN ring_carrier f /\
        ec_frat(f,a1,a2,a3,a4,a6) s
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
        ==> c IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_frat; ec_fpoly] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`;
                       `u':(1->num)->A`; `v':(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(u:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (v:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (u':(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (v':(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_COORDINATE_RING_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(poly_const f c,poly_0 f) IN
    ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_CONST; poly_0; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))
      (poly_const f c,poly_0 f) (u',v') = (u,v)`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
                 REWRITE_RULE[ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)) o lhand o snd)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  SUBGOAL_THEN `poly_0 f = ring_0(poly_ring (f:A ring) (:1))` SUBST1_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO; RING_SUB_RZERO;
               RING_MUL; RING_0; POLY_CONST] THEN
  SUBGOAL_THEN `ring_polynomial f (u':(1->num)->A) /\
                ring_polynomial f (v':(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_POLY_RING_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_MUL_CONST] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. ~((u':(1->num)->A) m = ring_0 f) \/
                    ~((v':(1->num)->A) m = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~((u',v') = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))` THEN
    ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; POLY_RING_CLAUSES;
                 PAIR_EQ; poly_0; poly_const; FUN_EQ_THM; COND_ID] THEN
    MESON_TAC[];
    MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `(u':(1->num)->A) m`] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `(v':(1->num)->A) m`] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Points with coordinates in a subfield, line and Miller functions.        *)
(* ------------------------------------------------------------------------- *)

let EC_SUBFIELD_ADD_SOME = prove
 (`!f a1 a2 a3 a4 a6:A s x1 y1 x2 y2 x y.
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x,y) /\
        s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        x1 IN s /\ y1 IN s /\ x2 IN s /\ y2 IN s
        ==> x IN s /\ y IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_add] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  SUBFIELDS_IN_TAC);;

let EC_SUBFIELD_ADD_NEG = prove
 (`!f a1 a2 a3 a4 a6:A s p q.
        s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        (!x y. p = SOME(x,y) ==> x IN s /\ y IN s) /\
        (!x y. q = SOME(x,y) ==> x IN s /\ y IN s)
        ==> (!x y. ec_add(f,a1,a2,a3,a4,a6) p q = SOME(x,y)
                   ==> x IN s /\ y IN s) /\
            (!x y. ec_neg(f,a1,a2,a3,a4,a6) p = SOME(x,y)
                   ==> x IN s /\ y IN s)`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add); ec_neg;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[FORALL_UNWIND_PAIR] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(SUBFIELDS_IN_TAC THEN NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] EC_SUBFIELD_ADD_SOME)) THEN
  ASM_SIMP_TAC[]);;

let EC_SUBFIELD_POINTS = prove
 (`!f a1 a2 a3 a4 a6:A s p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        (!x y. p = SOME(x,y) ==> x IN s /\ y IN s) /\
        (!x y. q = SOME(x,y) ==> x IN s /\ y IN s)
        ==> (!x y. ec_add(f,a1,a2,a3,a4,a6) p q = SOME(x,y)
                   ==> x IN s /\ y IN s) /\
            (!x y. ec_neg(f,a1,a2,a3,a4,a6) p = SOME(x,y)
                   ==> x IN s /\ y IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_SUBFIELD_ADD_NEG THEN ASM_REWRITE_TAC[]);;

let EC_FRAT_FLINE_GEN = prove
 (`!f a1 a2 a3 a4 a6:A s p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        (!x y. p = SOME(x,y) ==> x IN s /\ y IN s) /\
        (!x y. q = SOME(x,y) ==> x IN s /\ y IN s)
        ==> ec_frat(f,a1,a2,a3,a4,a6) s (ec_fline(f,a1,a2,a3,a4,a6) p q)`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_fline; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[FORALL_UNWIND_PAIR] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`] EC_FRAT_GENERIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`] EC_FRAT_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN
    `!z. ec_frat(f:A ring,a1,a2,a3,a4,a6) s z <=>
         z IN {z | ec_frat(f,a1,a2,a3,a4,a6) s z}`
   (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`] EC_FRAT_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`{z | ec_frat(f:A ring,a1,a2,a3,a4,a6) s z}`,`S:ecL->bool`) THEN
  GEN_TAC THEN REPEAT STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[ec_slope] THEN SUBFIELDS_IN_TAC);;

let EC_FRAT_FLINE = prove
 (`!f a1 a2 a3 a4 a6:A s p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        (!x y. p = SOME(x,y) ==> x IN s /\ y IN s) /\
        (!x y. q = SOME(x,y) ==> x IN s /\ y IN s)
        ==> ec_frat(f,a1,a2,a3,a4,a6) s (ec_fline(f,a1,a2,a3,a4,a6) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_FRAT_FLINE_GEN THEN ASM_REWRITE_TAC[]);;

let EC_FRAT_FMILLER = prove
 (`!f a1 a2 a3 a4 a6:A s t m.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_curve(f,a1,a2,a3,a4,a6) t /\
        (!x y. t = SOME(x,y) ==> x IN s /\ y IN s)
        ==> ec_frat(f,a1,a2,a3,a4,a6) s (ec_fmiller(f,a1,a2,a3,a4,a6) t m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k x y. group_pow (ec_group(f,a1,a2,a3,a4,a6)) t k = SOME(x:A,y)
            ==> x IN s /\ y IN s`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; option_DISTINCT] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `s:A->bool`; `t:(A#A)option`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) t k`]
                  EC_SUBFIELD_ADD_NEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_fmiller] THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `s:A->bool`] EC_FRAT_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SUBFIELD_1) THEN
    REWRITE_TAC[IN_ELIM_THM];
    MATCH_MP_TAC EC_FRAT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_FRAT_FLINE_GEN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Translation by a point with coordinates in s preserves rationality.      *)
(* ------------------------------------------------------------------------- *)

let EC_FRAT_RATFUN_EVAL = prove
 (`!f a1 a2 a3 a4 a6:A s u w.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        (!m. u m IN s) /\ ec_frat(f,a1,a2,a3,a4,a6) s w
        ==> ec_frat(f,a1,a2,a3,a4,a6) s
             (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6)) u w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`] EC_FRAT_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (INST_TYPE [`:1`,`:V`; `:A`,`:A`] POLY_EXTEND_IN_SUBRING))) THEN
  REWRITE_TAC[IMP_IMP; ratfun_eval; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[EC_FRAT_CONST]);;

let EC_FRAT_FCONST = prove
 (`!f a1 a2 a3 a4 a6:A s p x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        (!x y. p = SOME(x,y) ==> x IN s /\ y IN s) /\
        ec_fconst(f,a1,a2,a3,a4,a6) p = SOME(x,y)
        ==> ec_frat(f,a1,a2,a3,a4,a6) s x /\ ec_frat(f,a1,a2,a3,a4,a6) s y`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_fconst; ec_map; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[FORALL_UNWIND_PAIR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  CONJ_TAC THEN MATCH_MP_TAC EC_FRAT_CONST THEN ASM_REWRITE_TAC[]);;

let EC_FRAT_FADD = prove
 (`!f a1 a2 a3 a4 a6:A s p q x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        (!x y. p = SOME(x,y)
               ==> ec_frat(f,a1,a2,a3,a4,a6) s x /\
                   ec_frat(f,a1,a2,a3,a4,a6) s y) /\
        (!x y. q = SOME(x,y)
               ==> ec_frat(f,a1,a2,a3,a4,a6) s x /\
                   ec_frat(f,a1,a2,a3,a4,a6) s y) /\
        ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) p q = SOME(x,y)
        ==> ec_frat(f,a1,a2,a3,a4,a6) s x /\ ec_frat(f,a1,a2,a3,a4,a6) s y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_fcurve] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
                 `{z | ec_frat(f:A ring,a1,a2,a3,a4,a6) s z}`;
                 `p:(ecL#ecL)option`; `q:(ecL#ecL)option`]
         EC_SUBFIELD_ADD_NEG) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_FRAT_SUBFIELD THEN ASM_REWRITE_TAC[];
      REPEAT CONJ_TAC THEN MATCH_MP_TAC EC_FRAT_CONST THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`x:ecL`; `y:ecL`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]]);;

let EC_FRAT_TRANS = prove
 (`!f a1 a2 a3 a4 a6:A s p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        (!x y. p = SOME(x,y) ==> x IN s /\ y IN s) /\
        ec_frat(f,a1,a2,a3,a4,a6) s z
        ==> ec_frat(f,a1,a2,a3,a4,a6) s (ec_ftrans(f,a1,a2,a3,a4,a6) p z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_generic; ec_map] THEN
  DISCH_TAC THEN
  ABBREV_TAC `tr = ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p` THEN
  SUBGOAL_THEN
   `ec_frat(f:A ring,a1,a2,a3,a4,a6) s
      (tr(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))) /\
    ec_frat(f:A ring,a1,a2,a3,a4,a6) s
      (tr(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC EC_FRAT_FADD THEN
    MAP_EVERY EXISTS_TAC
     [`SOME(ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f),
            ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f))`;
      `ec_fconst(f:A ring,a1,a2,a3,a4,a6) p`] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC EC_FRAT_GENERIC THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC EC_FRAT_FCONST THEN
      EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. (u,v) IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) /\
          (!m. u m IN s /\ v m IN s)
          ==> ec_frat(f,a1,a2,a3,a4,a6) s
                (tr(ec_fembed(f,a1,a2,a3,a4,a6) (u,v)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `u:(1->num)->A`; `v:(1->num)->A`]
      EC_FTRANS_EMBED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_FRAT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC EC_FRAT_MUL THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC EC_FRAT_RATFUN_EVAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_frat(f:A ring,a1,a2,a3,a4,a6) s z` THEN
  GEN_REWRITE_TAC LAND_CONV [ec_frat] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`;
                       `u':(1->num)->A`; `v':(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(tr:ecL->ecL) z IN {z | ec_frat(f:A ring,a1,a2,a3,a4,a6) s z}`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
  MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `(tr:ecL->ecL)(ec_fembed(f:A ring,a1,a2,a3,a4,a6) (u',v'))`] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                      ec_ffield(f,a1,a2,a3,a4,a6)) (tr:ecL->ecL) /\
    ec_fembed(f:A ring,a1,a2,a3,a4,a6) (u',v') IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ec_fembed(f:A ring,a1,a2,a3,a4,a6) (u',v') =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) ((tr:ecL->ecL) z)
      (tr(ec_fembed(f,a1,a2,a3,a4,a6) (u',v'))) =
    tr(ec_fembed(f,a1,a2,a3,a4,a6) (u,v))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`z:ecL`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (u',v')`] o
     MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_FRAT_SUBFIELD THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A common eigenvector for finitely many commuting operators of finite      *)
(* order, over an algebraically closed field.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The action of a polynomial p on V through an operator U: the vector       *)
(* sum_{i<=N} kappa(coeff i p) U^i v, for a bound N >= deg p.                *)
(* ------------------------------------------------------------------------- *)

let EIGEN_ITER_IN = prove
 (`!V (U:B->B) v.
        (!v. v IN V ==> U v IN V) /\ v IN V ==> !n. ITER n U v IN V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER]);;

let EIGEN_OPSUM_IN = prove
 (`!k (l:B ring) (kappa:A->B) V U p v N.
        ring_0 l IN V /\
        (!v w. v IN V /\ w IN V ==> ring_add l v w IN V) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> ring_mul l (kappa c) v IN V) /\
        (!v. v IN V ==> U v IN V) /\
        p IN ring_carrier(poly_ring k (:1)) /\ v IN V
        ==> ring_sum l (0..N)
              (\i. ring_mul l (kappa(coeff i p)) (ITER i U v)) IN V`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`l:B ring`; `\x:B. x IN V`]
    RING_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[EIGEN_ITER_IN] THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let EIGEN_OPSUM_CONST = prove
 (`!k (l:B ring) (kappa:A->B) V U c v N.
        ring_homomorphism(k,l) kappa /\ V SUBSET ring_carrier l /\
        (!v. v IN V ==> U v IN V) /\ c IN ring_carrier k /\ v IN V
        ==> ring_sum l (0..N)
             (\i. ring_mul l (kappa(coeff i (poly_const k c))) (ITER i U v)) =
            ring_mul l (kappa c) v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (U:B->B) v IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[EIGEN_ITER_IN; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[COEFF_POLY_CONST] THEN TRANS_TAC EQ_TRANS
   `ring_sum l (0..N)
      (\i. if i = 0 then ring_mul l ((kappa:A->B) c) v else ring_0 l)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER; SUBSET]]);;

let EIGEN_OPSUM_VARPOW = prove
 (`!k (l:B ring) (kappa:A->B) V U n v N.
        ring_homomorphism(k,l) kappa /\ V SUBSET ring_carrier l /\
        (!v. v IN V ==> U v IN V) /\ v IN V /\ n <= N
        ==> ring_sum l (0..N)
             (\i. ring_mul l (kappa(coeff i (poly_pow k (poly_var k one) n)))
                             (ITER i U v)) =
            ITER n U v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (U:B->B) v IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[EIGEN_ITER_IN; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[COEFF_POLY_VARPOW] THEN TRANS_TAC EQ_TRANS
   `ring_sum l (0..N) (\i. if i = n then ITER n (U:B->B) v else ring_0 l)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                                      MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID];
    ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0]]);;

let EIGEN_OPSUM_SUB = prove
 (`!k (l:B ring) (kappa:A->B) V U p q v N.
        ring_homomorphism(k,l) kappa /\ V SUBSET ring_carrier l /\
        (!v. v IN V ==> U v IN V) /\
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1)) /\ v IN V
        ==> ring_sum l (0..N)
             (\i. ring_mul l (kappa(coeff i (poly_sub k p q))) (ITER i U v)) =
            ring_sub l
             (ring_sum l (0..N)
                (\i. ring_mul l (kappa(coeff i p)) (ITER i U v)))
             (ring_sum l (0..N)
                (\i. ring_mul l (kappa(coeff i q)) (ITER i U v)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (U:B->B) v IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[EIGEN_ITER_IN; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN ring_carrier k /\
                    coeff i (q:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (kappa:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_SUB; FINITE_NUMSEG; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COEFF_POLY_SUB] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  ASM_SIMP_TAC[RING_SUB_RDISTRIB]);;

let EIGEN_OPSUM_LMUL = prove
 (`!k (l:B ring) (kappa:A->B) V U a p v N.
        ring_homomorphism(k,l) kappa /\ V SUBSET ring_carrier l /\
        (!v. v IN V ==> U v IN V) /\ a IN ring_carrier k /\
        p IN ring_carrier(poly_ring k (:1)) /\ v IN V
        ==> ring_sum l (0..N)
             (\i. ring_mul l (kappa(coeff i (poly_mul k (poly_const k a) p)))
                             (ITER i U v)) =
            ring_mul l (kappa a)
             (ring_sum l (0..N)
                (\i. ring_mul l (kappa(coeff i p)) (ITER i U v)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (U:B->B) v IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[EIGEN_ITER_IN; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries k (p:(1->num)->A)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COEFF_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (kappa:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COEFF_POLY_LMUL] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC]);;

let EIGEN_OPSUM_SHIFT = prove
 (`!k (l:B ring) (kappa:A->B) V U p v.
        ring_homomorphism(k,l) kappa /\ V SUBSET ring_carrier l /\
        ring_0 l IN V /\
        (!v w. v IN V /\ w IN V ==> ring_add l v w IN V) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> ring_mul l (kappa c) v IN V) /\
        (!v. v IN V ==> U v IN V) /\
        (!v w. v IN V /\ w IN V
               ==> U(ring_add l v w) = ring_add l (U v) (U w)) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> U(ring_mul l (kappa c) v) = ring_mul l (kappa c) (U v)) /\
        p IN ring_carrier(poly_ring k (:1)) /\ v IN V
        ==> !N. ring_add l
                 (ring_sum l (0..N)
                   (\i. ring_mul l
                         (kappa(coeff i (poly_mul k (poly_var k one) p)))
                         (ITER i U v)))
                 (ring_mul l (kappa(coeff N p)) (ITER (SUC N) U v)) =
                U(ring_sum l (0..N)
                   (\i. ring_mul l (kappa(coeff i p)) (ITER i U v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (U:B->B) v IN V` ASSUME_TAC THENL
   [ASM_MESON_TAC[EIGEN_ITER_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries k (p:(1->num)->A)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COEFF_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (kappa:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN V ==> x IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!N. ring_sum l (0..N)
     (\i. ring_mul l ((kappa:A->B)(coeff i p)) (ITER i (U:B->B) v)) IN V`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EIGEN_OPSUM_IN THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_VAR_MUL] THEN
  INDUCT_TAC THEN REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; NOT_SUC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THENL
   [ASM_SIMP_TAC[RING_MUL; ITER; RING_MUL_LZERO] THEN
    MATCH_MP_TAC RING_ADD_LZERO THEN ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[RING_MUL; SUC_SUB1] THEN REWRITE_TAC[ITER]]);;

let EIGEN_OPSUM_XMINUS = prove
 (`!k (l:B ring) (kappa:A->B) V U a q v N.
        ring_homomorphism(k,l) kappa /\ V SUBSET ring_carrier l /\
        ring_0 l IN V /\
        (!v w. v IN V /\ w IN V ==> ring_add l v w IN V) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> ring_mul l (kappa c) v IN V) /\
        (!v. v IN V ==> U v IN V) /\
        (!v w. v IN V /\ w IN V
               ==> U(ring_add l v w) = ring_add l (U v) (U w)) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> U(ring_mul l (kappa c) v) = ring_mul l (kappa c) (U v)) /\
        a IN ring_carrier k /\ q IN ring_carrier(poly_ring k (:1)) /\
        coeff N q = ring_0 k /\ v IN V
        ==> ring_sum l (0..N)
             (\i. ring_mul l
                   (kappa(coeff i (poly_mul k (poly_sub k (poly_var k one)
                                                 (poly_const k a)) q)))
                   (ITER i U v)) =
            ring_sub l
             (U(ring_sum l (0..N)
                 (\i. ring_mul l (kappa(coeff i q)) (ITER i U v))))
             (ring_mul l (kappa a)
               (ring_sum l (0..N)
                 (\i. ring_mul l (kappa(coeff i q)) (ITER i U v))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_mul k (poly_sub k (poly_var k one) (poly_const k a)) q =
    poly_sub k (poly_mul k (poly_var k one) q)
               (poly_mul k (poly_const k a) (q:(1->num)->A))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `poly_var (k:A ring) one`;
                   `poly_const (k:A ring) a:(1->num)->A`; `q:(1->num)->A`]
                  RING_SUB_RDISTRIB) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                 `U:B->B`; `poly_mul k (poly_var k one) (q:(1->num)->A)`;
                 `poly_mul k (poly_const k a) (q:(1->num)->A)`;
                 `v:B`; `N:num`] EIGEN_OPSUM_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `poly_mul (k:A ring) = ring_mul(poly_ring k (:1))`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; POLY_VAR_UNIV; POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                 `U:B->B`; `a:A`; `q:(1->num)->A`; `v:B`; `N:num`]
                EIGEN_OPSUM_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`;
          `V:B->bool`; `U:B->B`; `q:(1->num)->A`; `v:B`]
         EIGEN_OPSUM_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o SPEC `N:num`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  SUBGOAL_THEN `ITER (SUC N) (U:B->B) v IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[EIGEN_ITER_IN; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* One operator: a nonzero polynomial killing V gives an eigenvector.        *)
(* ------------------------------------------------------------------------- *)

let EIGEN_FROM_POLY = prove
 (`!k (l:B ring) (kappa:A->B) V U N p.
        algebraically_closed_field k /\ ring_homomorphism(k,l) kappa /\
        V SUBSET ring_carrier l /\ ring_0 l IN V /\
        (!v w. v IN V /\ w IN V ==> ring_add l v w IN V) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> ring_mul l (kappa c) v IN V) /\
        (?v. v IN V /\ ~(v = ring_0 l)) /\
        (!v. v IN V ==> U v IN V) /\
        (!v w. v IN V /\ w IN V
               ==> U(ring_add l v w) = ring_add l (U v) (U w)) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> U(ring_mul l (kappa c) v) = ring_mul l (kappa c) (U v)) /\
        p IN ring_carrier(poly_ring k (:1)) /\ ~(p = poly_0 k) /\
        poly_deg k p <= N /\
        (!v. v IN V
             ==> ring_sum l (0..N)
                   (\i. ring_mul l (kappa(coeff i p)) (ITER i U v)) =
                 ring_0 l)
        ==> ?h e. h IN V /\ ~(h = ring_0 l) /\ e IN ring_carrier k /\
                  U h = ring_mul l (kappa e) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ integral_domain k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d q. q IN ring_carrier(poly_ring k (:1)) /\ ~(q = poly_0 k) /\
          poly_deg k q = d /\ d <= N /\
          (!v. v IN V
               ==> ring_sum l (0..N)
                     (\i. ring_mul l ((kappa:A->B)(coeff i q))
                                     (ITER i (U:B->B) v)) =
                   ring_0 l)
          ==> ?h e. h IN V /\ ~(h = ring_0 l) /\ e IN ring_carrier k /\
                    U h = ring_mul l (kappa e) h`
  (fun th -> MATCH_MP_TAC th THEN
             MAP_EVERY EXISTS_TAC [`poly_deg k (p:(1->num)->A)`;
                                   `p:(1->num)->A`] THEN
             ASM_REWRITE_TAC[]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
    (fun th -> free_in `p:(1->num)->A` (concl th)))) THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_polynomial k (q:(1->num)->A)` ASSUME_TAC THENL
     [UNDISCH_TAC `(q:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_CONST_EQ_0]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:B`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                   `U:B->B`; `c:A`; `v:B`; `N:num`] EIGEN_OPSUM_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(v:B = ring_0 l)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN `(kappa:A->B) c IN ring_carrier l /\
                  kappa(ring_inv k c) IN ring_carrier l /\
                  (v:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV; SUBSET];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul l ((kappa:A->B)(ring_inv k c)) (ring_mul l (kappa c) v)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV]) THEN
      ASM_SIMP_TAC[FIELD_MUL_LINV] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN DISCH_THEN(LABEL_TAC "IH") THEN
  X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial k (q:(1->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:(1->num)->A` o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?r. r IN ring_carrier(poly_ring k (:1)) /\
        q = poly_mul k (poly_sub k (poly_var k one) (poly_const k x))
                       (r:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `q:(1->num)->A`]
      POLY_DIVIDES_X_MINUS_ROOT) THEN
    ASM_REWRITE_TAC[ring_divides] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial k (r:(1->num)->A) /\
                ring_polynomial k (poly_sub k (poly_var k one)
                                     (poly_const k (x:A)))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `poly_sub (k:A ring) (poly_var k one) (poly_const k x) IN
      ring_carrier(poly_ring k (:1))`
    MP_TAC THENL
     [SUBGOAL_THEN `poly_sub (k:A ring) = ring_sub(poly_ring k (:1))`
      SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB; POLY_VAR_UNIV; POLY_CONST];
      UNDISCH_TAC `(r:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r:(1->num)->A = poly_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(q:(1->num)->A = poly_0 k)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(CONJUNCT1 POLY_MUL_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg k (r:(1->num)->A) = d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `r:(1->num)->A`]
      POLY_DEG_MUL_X_MINUS_A) THEN
    ASM_REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN
    UNDISCH_TAC `poly_deg k (q:(1->num)->A) = SUC d` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coeff N (r:(1->num)->A) = ring_0 k` ASSUME_TAC THENL
   [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC d <= N` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!v. v IN V
        ==> ring_sum l (0..N)
              (\i. ring_mul l ((kappa:A->B)(coeff i r))
                              (ITER i (U:B->B) v)) =
            ring_0 l`
  THENL
   [REMOVE_THEN "IH" (MP_TAC o SPEC `r:(1->num)->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `SUC d <= N` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  EXISTS_TAC `ring_sum l (0..N)
               (\i. ring_mul l ((kappa:A->B)(coeff i r))
                               (ITER i (U:B->B) w))` THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC EIGEN_OPSUM_IN THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                 `U:B->B`; `x:A`; `r:(1->num)->A`; `w:B`; `N:num`]
                EIGEN_OPSUM_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(MESON[] `(a:B = b <=> c) ==> a = b ==> c`) THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN
  ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER; SUBSET]);;

let EIGEN_SINGLE = prove
 (`!k (l:B ring) (kappa:A->B) V U n c.
        algebraically_closed_field k /\ ring_homomorphism(k,l) kappa /\
        V SUBSET ring_carrier l /\ ring_0 l IN V /\
        (!v w. v IN V /\ w IN V ==> ring_add l v w IN V) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> ring_mul l (kappa c) v IN V) /\
        (?v. v IN V /\ ~(v = ring_0 l)) /\
        (!v. v IN V ==> U v IN V) /\
        (!v w. v IN V /\ w IN V
               ==> U(ring_add l v w) = ring_add l (U v) (U w)) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> U(ring_mul l (kappa c) v) = ring_mul l (kappa c) (U v)) /\
        ~(n = 0) /\ c IN ring_carrier k /\
        (!v. v IN V ==> ITER n U v = ring_mul l (kappa c) v)
        ==> ?h e. h IN V /\ ~(h = ring_0 l) /\ e IN ring_carrier k /\
                  U h = ring_mul l (kappa e) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_pow k (poly_var k one) n IN ring_carrier(poly_ring k (:1)) /\
    poly_const k c IN ring_carrier(poly_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_CONST] THEN
    SUBGOAL_THEN
     `poly_pow (k:A ring):((1->num)->A)->num->((1->num)->A) =
      ring_pow(poly_ring k (:1))`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    SIMP_TAC[RING_POW; POLY_VAR_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC EIGEN_FROM_POLY THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `poly_sub k (poly_pow k (poly_var k one) n) (poly_const k c):
     (1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `poly_sub (k:A ring) = ring_sub(poly_ring k (:1))`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB];
    DISCH_THEN(MP_TAC o AP_TERM `coeff n:((1->num)->A)->A`) THEN
    ASM_REWRITE_TAC[COEFF_POLY_SUB; COEFF_POLY_VARPOW; COEFF_POLY_CONST;
                    COEFF_POLY_0] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_1; FIELD_NONTRIVIAL];
    MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      SUBGOAL_THEN `poly_sub (k:A ring) = ring_sub(poly_ring k (:1))`
      SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
      MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
        `poly_pow k (poly_var k one) n:(1->num)->A`;
        `poly_const k c:(1->num)->A`] RING_SUB) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[POLY_RING; IN_ELIM_THM];
      X_GEN_TAC `d:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(d:num = n) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(n:num) < d` THEN UNDISCH_TAC `~(n:num = 0)` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[COEFF_POLY_SUB; COEFF_POLY_VARPOW; COEFF_POLY_CONST] THEN
      SIMP_TAC[RING_SUB_REFL; RING_0]];
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                   `U:B->B`; `(poly_pow k (poly_var k one) n):(1->num)->A`;
                   `poly_const k c:(1->num)->A`; `v:B`; `n:num`]
                  EIGEN_OPSUM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                   `U:B->B`; `n:num`; `v:B`; `n:num`]
                  EIGEN_OPSUM_VARPOW) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                   `U:B->B`; `c:A`; `v:B`; `n:num`]
                  EIGEN_OPSUM_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER; SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* Several commuting operators: induction, passing to an eigenspace.         *)
(* ------------------------------------------------------------------------- *)

let EIGEN_COMMUTING_LEMMA = prove
 (`!k (l:B ring) (kappa:A->B) (u:C->B->B) s.
        algebraically_closed_field k /\ ring_homomorphism(k,l) kappa /\
        FINITE s
        ==> !V. V SUBSET ring_carrier l /\ ring_0 l IN V /\
                (!v w. v IN V /\ w IN V ==> ring_add l v w IN V) /\
                (!c v. c IN ring_carrier k /\ v IN V
                       ==> ring_mul l (kappa c) v IN V) /\
                (?v. v IN V /\ ~(v = ring_0 l)) /\
                (!a v. a IN s /\ v IN V ==> u a v IN V) /\
                (!a v w. a IN s /\ v IN V /\ w IN V
                         ==> u a (ring_add l v w) =
                             ring_add l (u a v) (u a w)) /\
                (!a c v. a IN s /\ c IN ring_carrier k /\ v IN V
                         ==> u a (ring_mul l (kappa c) v) =
                             ring_mul l (kappa c) (u a v)) /\
                (!a b v. a IN s /\ b IN s /\ v IN V
                         ==> u a (u b v) = u b (u a v)) /\
                (!a. a IN s
                     ==> ?n c. ~(n = 0) /\ c IN ring_carrier k /\
                               !v. v IN V
                                   ==> ITER n (u a) v =
                                       ring_mul l (kappa c) v)
                ==> ?h. h IN V /\ ~(h = ring_0 l) /\
                        !a. a IN s
                            ==> ?c. c IN ring_carrier k /\
                                    u a h = ring_mul l (kappa c) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (kappa:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `s:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `V:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:C) IN a INSERT s /\ (!b. b IN s ==> b IN a INSERT s)`
  STRIP_ASSUME_TAC THENL [SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN V ==> x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:C` o
    check (free_in `ITER:num->(B->B)->B->B` o concl)) THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `V:B->bool`;
                 `(u:C->B->B) a`; `n:num`; `c:A`] EIGEN_SINGLE) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL [EXISTS_TAC `v:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:B` (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:C->B->B) a (ring_0 l) = ring_0 l` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add l ((u:C->B->B) a (ring_0 l)) (u a (ring_0 l)) =
      u a (ring_0 l)`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(u:C->B->B) a (ring_add l (ring_0 l) (ring_0 l))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
        AP_TERM_TAC THEN SIMP_TAC[RING_ADD_LZERO; RING_0]];
      ASM_SIMP_TAC[RING_ADD_EQ_RIGHT]];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC
    `{v | v IN V /\ (u:C->B->B) a v = ring_mul l ((kappa:A->B) e) v}`) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_SYM];
      EXISTS_TAC `h0:B` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`b:C`; `w:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`a:C`; `b:C`; `w:B`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `(u:C->B->B) a w = ring_mul l ((kappa:A->B) e) w` THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`b1:C`; `b2:C`; `w:B`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`b1:C`; `b2:C`; `w:B`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `b:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `b:C` o
        check (free_in `ITER:num->(B->B)->B->B` o concl)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `h:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `h:B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:C` THEN STRIP_TAC THENL
     [EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let COMMUTING_EIGENVECTOR = prove
 (`!k (l:B ring) (kappa:A->B) V (u:C->B->B) s.
        algebraically_closed_field k /\ ring_homomorphism(k,l) kappa /\
        V SUBSET ring_carrier l /\ ring_0 l IN V /\
        (!v w. v IN V /\ w IN V ==> ring_add l v w IN V) /\
        (!c v. c IN ring_carrier k /\ v IN V
               ==> ring_mul l (kappa c) v IN V) /\
        (?v. v IN V /\ ~(v = ring_0 l)) /\ FINITE s /\
        (!a v. a IN s /\ v IN V ==> u a v IN V) /\
        (!a v w. a IN s /\ v IN V /\ w IN V
                 ==> u a (ring_add l v w) = ring_add l (u a v) (u a w)) /\
        (!a c v. a IN s /\ c IN ring_carrier k /\ v IN V
                 ==> u a (ring_mul l (kappa c) v) =
                     ring_mul l (kappa c) (u a v)) /\
        (!a b v. a IN s /\ b IN s /\ v IN V ==> u a (u b v) = u b (u a v)) /\
        (!a. a IN s
             ==> ?n c. ~(n = 0) /\ c IN ring_carrier k /\
                       !v. v IN V ==> ITER n (u a) v = ring_mul l (kappa c) v)
        ==> ?h. h IN V /\ ~(h = ring_0 l) /\
                !a. a IN s
                    ==> ?c. c IN ring_carrier k /\
                            u a h = ring_mul l (kappa c) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kappa:A->B`; `u:C->B->B`;
                 `s:C->bool`] EIGEN_COMMUTING_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `v:B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Weil pairing: the commutator constant of U_P h = F_P (h o tau_P) and  *)
(* U_Q, where F_P = ec_fmiller E (-P) n has divisor n(-P) - n(O) when nP =   *)
(* O.                                                                        *)
(* ------------------------------------------------------------------------- *)

let ec_weil = define
 `ec_weil(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) n (p:(A#A)option) q =
        @c. c IN ring_carrier f /\
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) q) n)
                (ec_ftrans(f,a1,a2,a3,a4,a6) q
                  (ec_fmiller(f,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) p) n))) =
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n)
              (ec_ftrans(f,a1,a2,a3,a4,a6) p
                (ec_fmiller(f,a1,a2,a3,a4,a6)
                   (ec_neg(f,a1,a2,a3,a4,a6) q) n))`;;

(* ------------------------------------------------------------------------- *)
(* Divisors of the Miller functions F_P and of their translates.             *)
(* ------------------------------------------------------------------------- *)

let EC_GROUP_CURVE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_carrier(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_curve(f,a1,a2,a3,a4,a6) /\
            group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(f,a1,a2,a3,a4,a6)) = ec_neg(f,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(f,a1,a2,a3,a4,a6)) = ec_add(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP; FUN_EQ_THM; EC_POINTS_NONSINGULAR; ec_nonsingular]);;

let GROUP_MUL_EQ_INV_SWAP = prove
 (`!G p q r:A.
        abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G /\
        r IN group_carrier G
        ==> (group_mul G r q = group_inv G p <=>
             r = group_inv G (group_mul G p q)) /\
            (group_mul G r q = group_id G <=> r = group_inv G q)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `p:A`; `group_mul G r (q:A)`]
      GROUP_RINV_EQ) THEN
    MP_TAC(ISPECL [`G:A group`; `group_mul G p (q:A)`; `r:A`]
      GROUP_RINV_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV) [EQ_SYM_EQ] THEN
    GEN_REWRITE_TAC (RAND_CONV) [EQ_SYM_EQ] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN
    UNDISCH_TAC `abelian_group(G:A group)` THEN
    REWRITE_TAC[abelian_group] THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL [`G:A group`; `q:A`; `r:A`] GROUP_RINV_EQ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let EC_ADD_EQ_NEG_SWAP = prove
 (`!f a1 a2 a3 a4 a6:A p q r.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        ec_curve(f,a1,a2,a3,a4,a6) r
        ==> (ec_add(f,a1,a2,a3,a4,a6) r q = ec_neg(f,a1,a2,a3,a4,a6) p <=>
             r = ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)) /\
            (ec_add(f,a1,a2,a3,a4,a6) r q = NONE <=>
             r = ec_neg(f,a1,a2,a3,a4,a6) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `p:(A#A)option`; `q:(A#A)option`; `r:(A#A)option`]
    GROUP_MUL_EQ_INV_SWAP) THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN ASM_REWRITE_TAC[IN]);;

let EC_FMILLER_TORSION = prove
 (`!f a1 a2 a3 a4 a6:A n p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> ec_ford(f,a1,a2,a3,a4,a6) r
                      (ec_fmiller(f,a1,a2,a3,a4,a6)
                         (ec_neg(f,a1,a2,a3,a4,a6) p) n) =
                    &n * (if r = ec_neg(f,a1,a2,a3,a4,a6) p then &1 else &0) -
                    &n * (if r = NONE then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6))
              (ec_neg(f,a1,a2,a3,a4,a6) p) n = NONE`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_inv(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
                 ec_neg(f,a1,a2,a3,a4,a6)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                   `n:num`] GROUP_INV_POW) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th; GROUP_INV_ID]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`; `n:num`] EC_FMILLER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `r:(A#A)option = NONE` THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let EC_FMILLER_TRANS = prove
 (`!f a1 a2 a3 a4 a6:A n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
              (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_ftrans(f,a1,a2,a3,a4,a6) q
               (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> ec_ford(f,a1,a2,a3,a4,a6) r
                      (ec_ftrans(f,a1,a2,a3,a4,a6) q
                        (ec_fmiller(f,a1,a2,a3,a4,a6)
                           (ec_neg(f,a1,a2,a3,a4,a6) p) n)) =
                    &n * (if r = ec_neg(f,a1,a2,a3,a4,a6)
                                   (ec_add(f,a1,a2,a3,a4,a6) p q)
                          then &1 else &0) -
                    &n * (if r = ec_neg(f,a1,a2,a3,a4,a6) q then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`] EC_FMILLER_TORSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `q:(A#A)option`;
                 `ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) p) n`] EC_FORD_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6)
                  (ec_add(f,a1,a2,a3,a4,a6) r q)` ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `q:(A#A)option`; `r:(A#A)option`]
    EC_ADD_EQ_NEG_SWAP) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairing is a nonzero constant, independent of the choice of functions *)
(* with the right divisors; e(P,P) = 1 and e(P,Q) e(Q,P) = 1.                *)
(* ------------------------------------------------------------------------- *)

let EC_WEIL = prove
 (`!f a1 a2 a3 a4 a6:A n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n p q IN ring_carrier f /\
            ~(ec_weil(f,a1,a2,a3,a4,a6) n p q = ring_0 f) /\
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_const f (ec_weil(f,a1,a2,a3,a4,a6) n p q)))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) q) n)
                (ec_ftrans(f,a1,a2,a3,a4,a6) q
                  (ec_fmiller(f,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) p) n))) =
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n)
              (ec_ftrans(f,a1,a2,a3,a4,a6) p
                (ec_fmiller(f,a1,a2,a3,a4,a6)
                   (ec_neg(f,a1,a2,a3,a4,a6) q) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `q:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`; `p:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `q:(A#A)option`] EC_ADD_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `Fp = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) p) n` THEN
  ABBREV_TAC `Fq = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) q) n` THEN
  ABBREV_TAC `Tq = ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p Fq` THEN
  ABBREV_TAC `Tp = ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q Fp` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dTq"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dTp"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dFq"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dFp"))) THEN
  SUBGOAL_THEN `field(L:ecL ring)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN ASM_SMT_TAC[EC_FFIELD_BASICS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_mul L (Fp:ecL) Tq`; `ring_mul L (Fq:ecL) Tp`]
    EC_FORD_EQ) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN ANTS_TAC THENL
   [X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:(A#A)option`] EC_FORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "dFp" (MP_TAC o SPEC `r:(A#A)option`) THEN
    REMOVE_THEN "dFq" (MP_TAC o SPEC `r:(A#A)option`) THEN
    REMOVE_THEN "dTp" (MP_TAC o SPEC `r:(A#A)option`) THEN
    REMOVE_THEN "dTq" (MP_TAC o SPEC `r:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_weil] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `e = @c:A. c IN ring_carrier f /\
              ring_mul L (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
                (ring_mul L Fq Tp) = ring_mul L Fp Tq` THEN
  SUBGOAL_THEN
   `(e:A) IN ring_carrier f /\
    ring_mul L (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f e))
      (ring_mul L Fq Tp) = ring_mul L Fp Tq`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)) = ring_0 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_CONST_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    REWRITE_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul L (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f e))
                 (ring_mul L Fq Tp) = ring_mul L (Fp:ecL) Tq` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN ring_carrier L /\
    ~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `poly_const f (c:A) IN ring_carrier(poly_ring f (:1)) /\
                  ~(poly_const f c = ring_0(poly_ring f (:1)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_CONST; POLY_RING_CLAUSES; POLY_CONST_EQ_0];
      ALL_TAC] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; ring_monomorphism;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL]]);;

let RING_MUL_SCALE_EQ = prove
 (`!r ke ka kb x y u v:A.
     ke IN ring_carrier r /\ ka IN ring_carrier r /\ kb IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r /\ u IN ring_carrier r /\
     v IN ring_carrier r /\
     ring_mul r ke (ring_mul r y u) = ring_mul r x v
     ==> ring_mul r ke (ring_mul r (ring_mul r kb y) (ring_mul r ka u)) =
         ring_mul r (ring_mul r ka x) (ring_mul r kb v)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

let EC_WEIL_ANY = prove
 (`!f a1 a2 a3 a4 a6:A n p q u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE /\
        u IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        v IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(u = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(v = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!r. ec_curve(f,a1,a2,a3,a4,a6) r
             ==> ec_ford(f,a1,a2,a3,a4,a6) r u =
                 &n * (if r = ec_neg(f,a1,a2,a3,a4,a6) p then &1 else &0) -
                 &n * (if r = NONE then &1 else &0)) /\
        (!r. ec_curve(f,a1,a2,a3,a4,a6) r
             ==> ec_ford(f,a1,a2,a3,a4,a6) r v =
                 &n * (if r = ec_neg(f,a1,a2,a3,a4,a6) q then &1 else &0) -
                 &n * (if r = NONE then &1 else &0))
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_const f (ec_weil(f,a1,a2,a3,a4,a6) n p q)))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) v
                (ec_ftrans(f,a1,a2,a3,a4,a6) q u)) =
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) u
              (ec_ftrans(f,a1,a2,a3,a4,a6) p v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `q:(A#A)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `Fp = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) p) n` THEN
  ABBREV_TAC `Fq = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) q) n` THEN
  ABBREV_TAC `e = ec_weil(f:A ring,a1,a2,a3,a4,a6) n p q` THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:ecL`; `Fp:ecL`] EC_FORD_EQ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `v:ecL`; `Fq:ecL`] EC_FORD_EQ) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
     (lhs(concl th) = `u:ecL` || lhs(concl th) = `v:ecL`)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
    RING_MONOMORPHISM_IMP_HOMOMORPHISM) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
    RING_MONOMORPHISM_IMP_HOMOMORPHISM) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier f
                      ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                          ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER) o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    ASM_SIMP_TAC[POLY_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) o
    check (fun th ->
      rand(concl th) = `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q`)) THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) o
    check (fun th ->
      rand(concl th) = `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p`)) THEN
  MATCH_MP_TAC RING_MUL_SCALE_EQ THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let EC_FKAPPA = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
              (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) =
    ec_fpoly(f,a1,a2,a3,a4,a6) o poly_const f`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
  REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST] THEN
  ASM_MESON_TAC[EC_FFIELD_BASICS]);;

let EC_FKAPPA_CLAUSES = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> (!c. c IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!c d. c IN ring_carrier f /\ d IN ring_carrier f
                   ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d)) =
                       ec_fpoly(f,a1,a2,a3,a4,a6)
                         (poly_const f (ring_mul f c d))) /\
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_1 f)) =
            ring_1(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (!c d. c IN ring_carrier f /\ d IN ring_carrier f
                   ==> (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
                        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d) <=>
                        c = d))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_FKAPPA) THEN
  DISCH_THEN(fun th ->
    let hth = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th in
    MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL hth)) THEN
    MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 hth)) THEN
    MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_0 hth)) THEN
    MP_TAC(BETA_RULE(MATCH_MP (REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER) hth)) THEN
    MP_TAC(BETA_RULE(CONJUNCT2(REWRITE_RULE[ring_monomorphism] th)))) THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let FIELD_MUL_EQ_SELF = prove
 (`!r c x:A.
        field r /\ c IN ring_carrier r /\ x IN ring_carrier r /\
        ~(x = ring_0 r) /\ ring_mul r c x = x
        ==> c = ring_1 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul r (ring_sub r c (ring_1 r)) (x:A) = ring_0 r`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_1; RING_SUB_EQ_0]]);;

let EC_WEIL_REFL = prove
 (`!f a1 a2 a3 a4 a6:A n p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n p p = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `p:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `p:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `Fp = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) p) n` THEN
  ABBREV_TAC `Tp = ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p Fp` THEN
  ABBREV_TAC `e = ec_weil(f:A ring,a1,a2,a3,a4,a6) n p p` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f e) = ring_1 L`
  MP_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_EQ_SELF THEN
    EXISTS_TAC `ring_mul L (Fp:ecL) Tp` THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0];
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`e:A`; `ring_1 f:A`] o check (fun th ->
      is_forall(concl th) &&
      is_iff(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RING_1; ASSUME `(e:A) IN ring_carrier f`])
    THEN REWRITE_TAC[ASSUME
     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f e) = ring_1 L`;
     ASSUME `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_1 f)) =
             ring_1 L`]]);;

let EC_FKAPPA_CANCEL = prove
 (`!f a1 a2 a3 a4 a6:A x c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) x =
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d)) x
        ==> c = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) =
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d)`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `L:ecL ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
    EXISTS_TAC `x:ecL` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[]]);;

let FIELD_COMMUTATOR_SYM = prove
 (`!r k1 k2 a b:A.
        field r /\ k1 IN ring_carrier r /\ k2 IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ ~(a = ring_0 r) /\
        ring_mul r k1 b = a /\ ring_mul r k2 a = b
        ==> ring_mul r k1 k2 = ring_1 r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_MUL_EQ_SELF THEN
  EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC]);;

let EC_FKAPPA_MUL_EQ_1 = prove
 (`!f a1 a2 a3 a4 a6:A c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d)) =
        ring_1(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ring_mul f c d = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d)) =
    ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1]);;

let EC_WEIL_SYM = prove
 (`!f a1 a2 a3 a4 a6:A n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ring_mul f (ec_weil(f,a1,a2,a3,a4,a6) n p q)
                       (ec_weil(f,a1,a2,a3,a4,a6) n q p) = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `q:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`; `p:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `q:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`; `p:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_MUL_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `L:ecL ring` FIELD_COMMUTATOR_SYM) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul L (ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                  (ec_neg(f,a1,a2,a3,a4,a6) p) n)
                (ec_ftrans(f,a1,a2,a3,a4,a6) p
                  (ec_fmiller(f,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) q) n))`;
    `ring_mul L (ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                  (ec_neg(f,a1,a2,a3,a4,a6) q) n)
                (ec_ftrans(f,a1,a2,a3,a4,a6) q
                  (ec_fmiller(f,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) p) n))`] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Bilinearity, and values in the n-th roots of unity.                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_COMMUTATOR_MUL = prove
 (`!r k1 k2 k3 f1 g s1g sqf1 s1f2 s1s2g x:A.
        field r /\
        k1 IN ring_carrier r /\ k2 IN ring_carrier r /\ k3 IN ring_carrier r /\
        f1 IN ring_carrier r /\ g IN ring_carrier r /\
        s1g IN ring_carrier r /\ sqf1 IN ring_carrier r /\
        s1f2 IN ring_carrier r /\ s1s2g IN ring_carrier r /\
        x IN ring_carrier r /\
        ~(g = ring_0 r) /\ ~(sqf1 = ring_0 r) /\ ~(x = ring_0 r) /\
        ring_mul r k1 (ring_mul r g sqf1) = ring_mul r f1 s1g /\
        ring_mul r k2 (ring_mul r s1g x) = ring_mul r s1f2 s1s2g /\
        ring_mul r k3 (ring_mul r g (ring_mul r sqf1 x)) =
        ring_mul r (ring_mul r f1 s1f2) s1s2g
        ==> k3 = ring_mul r k1 k2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `r:A ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  EXISTS_TAC `ring_mul r g (ring_mul r sqf1 (x:A))` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; FIELD_MUL_EQ_0] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_WEIL_LMUL = prove
 (`!f a1 a2 a3 a4 a6:A n p1 p2 q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p1 /\ ec_curve(f,a1,a2,a3,a4,a6) p2 /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p1 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p2 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n (ec_add(f,a1,a2,a3,a4,a6) p1 p2) q =
            ring_mul f (ec_weil(f,a1,a2,a3,a4,a6) n p1 q)
                       (ec_weil(f,a1,a2,a3,a4,a6) n p2 q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p1 p2) /\
    group_pow (ec_group(f,a1,a2,a3,a4,a6))
              (ec_add(f,a1,a2,a3,a4,a6) p1 p2) n = NONE`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `ec_add(f:A ring,a1,a2,a3,a4,a6)`)) THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p1:(A#A)option`;
                     `p2:(A#A)option`; `n:num`] ABELIAN_GROUP_MUL_POW) THEN
      ASM_SIMP_TAC[ABELIAN_EC_GROUP; IN] THEN DISCH_THEN(K ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      SIMP_TAC[GROUP_MUL_LID; GROUP_ID]];
    ALL_TAC] THEN
  ABBREV_TAC `p3 = ec_add(f:A ring,a1,a2,a3,a4,a6) p1 p2` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`; `q:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p2:(A#A)option`; `q:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p2:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p2:(A#A)option`; `p1:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `F1 = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) p1) n` THEN
  ABBREV_TAC `F2 = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) p2) n` THEN
  ABBREV_TAC `Fq = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) q) n` THEN
  ABBREV_TAC `e1 = ec_weil(f:A ring,a1,a2,a3,a4,a6) n p1 q` THEN
  ABBREV_TAC `e2 = ec_weil(f:A ring,a1,a2,a3,a4,a6) n p2 q` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dS1F2"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dFq"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dF2"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dF1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E2"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E1"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p1:(A#A)option`] EC_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
    RING_MONOMORPHISM_IMP_HOMOMORPHISM) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "kq") (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(MATCH_MP
      RING_MONOMORPHISM_IMP_HOMOMORPHISM th)) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "k1") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p1
      (ec_ftrans(f,a1,a2,a3,a4,a6) p2 Fq) =
    ec_ftrans(f,a1,a2,a3,a4,a6) p3 Fq /\
    ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q
      (ec_ftrans(f,a1,a2,a3,a4,a6) p1 F2) =
    ec_ftrans(f,a1,a2,a3,a4,a6) p1
      (ec_ftrans(f,a1,a2,a3,a4,a6) q F2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FTRANS_ADD] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p1:(A#A)option`; `q:(A#A)option`] EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p3:(A#A)option`; `q:(A#A)option`;
                 `ring_mul L F1 (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p1 F2)`;
                 `Fq:ecL`] EC_WEIL_ANY) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN ANTS_TAC THENL
   [X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:(A#A)option`] EC_FORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "dF1" (MP_TAC o SPEC `r:(A#A)option`) THEN
    REMOVE_THEN "dS1F2" (MP_TAC o SPEC `r:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p1:(A#A)option`; `p2:(A#A)option`] EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    INT_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "E3")] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `p1:(A#A)option`; `q:(A#A)option`] EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `p2:(A#A)option`; `q:(A#A)option`] EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `q:(A#A)option`; `p1:(A#A)option`] EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `q:(A#A)option`; `p2:(A#A)option`] EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `q:(A#A)option`; `p3:(A#A)option`] EC_FMILLER_TRANS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) =
    `ring_monomorphism:ecL ring#ecL ring->(ecL->ecL)->bool`)) THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(MP_TAC o SPEC `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q F2` o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p1
                  (ec_ftrans(f,a1,a2,a3,a4,a6) q F2) IN ring_carrier L`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul L (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f e2))
     (ring_mul L (ec_ftrans(f,a1,a2,a3,a4,a6) p1 Fq)
       (ec_ftrans(f,a1,a2,a3,a4,a6) p1 (ec_ftrans(f,a1,a2,a3,a4,a6) q F2))) =
    ring_mul L (ec_ftrans(f,a1,a2,a3,a4,a6) p1 F2)
     (ec_ftrans(f,a1,a2,a3,a4,a6) p3 Fq)`
  ASSUME_TAC THENL
   [REMOVE_THEN "E2" (MP_TAC o AP_TERM
      `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p1`) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL;
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_MUL)
       (check (fun th -> free_in `p1:(A#A)option` (concl th) &&
                         fst(strip_comb(concl th)) =
                         `ring_homomorphism:ecL ring#ecL ring->
                          (ecL->ecL)->bool`)
              th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `p3:(A#A)option`; `q:(A#A)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "E3" MP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL;
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_MUL)
     (check (fun th -> free_in `q:(A#A)option` (concl th) &&
                       fst(strip_comb(concl th)) =
                       `ring_homomorphism:ecL ring#ecL ring->(ecL->ecL)->bool`)
            th)]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:ecL ring`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f e1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f e2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
       (poly_const f (ec_weil(f,a1,a2,a3,a4,a6) n p3 q))`;
    `F1:ecL`; `Fq:ecL`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p1 Fq`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q F1`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p1 F2`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p3 Fq`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p1 (ec_ftrans(f,a1,a2,a3,a4,a6) q F2)`]
   FIELD_COMMUTATOR_MUL) THEN
  ASM_SIMP_TAC[RING_MUL]);;

let EC_TORSION_ADD = prove
 (`!f a1 a2 a3 a4 a6:A n p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ec_curve(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6))
                      (ec_add(f,a1,a2,a3,a4,a6) p q) n = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `ec_add(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                 `q:(A#A)option`; `n:num`] ABELIAN_GROUP_MUL_POW) THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP; IN] THEN DISCH_THEN(K ALL_TAC) THEN
  UNDISCH_TAC `group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE` THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

let EC_TORSION_NEG = prove
 (`!f a1 a2 a3 a4 a6:A n p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_curve(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6))
                      (ec_neg(f,a1,a2,a3,a4,a6) p) n = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[EC_CURVE_NEG]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `ec_neg(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                 `n:num`] GROUP_INV_POW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE` THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[GROUP_INV_ID]);;

let EC_TORSION_POW = prove
 (`!f a1 a2 a3 a4 a6:A n m p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_curve(f,a1,a2,a3,a4,a6)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6))
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m) n = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                   `m:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN
    UNDISCH_TAC `group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[GROUP_POW_ID]]);;

let RING_MUL_RECIPROCALS = prove
 (`!r a b c a' b' c':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\ c' IN ring_carrier r /\
        ring_mul r a a' = ring_1 r /\ ring_mul r b b' = ring_1 r /\
        ring_mul r c c' = ring_1 r /\ c' = ring_mul r a' b'
        ==> c = ring_mul r a b`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_WEIL_RMUL = prove
 (`!f a1 a2 a3 a4 a6:A n p q1 q2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q1 /\
        ec_curve(f,a1,a2,a3,a4,a6) q2 /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q1 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q2 n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n p (ec_add(f,a1,a2,a3,a4,a6) q1 q2) =
            ring_mul f (ec_weil(f,a1,a2,a3,a4,a6) n p q1)
                       (ec_weil(f,a1,a2,a3,a4,a6) n p q2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q1:(A#A)option`; `q2:(A#A)option`]
    EC_TORSION_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `f:A ring` RING_MUL_RECIPROCALS) THEN
  MAP_EVERY EXISTS_TAC
   [`ec_weil(f:A ring,a1,a2,a3,a4,a6) n q1 p`;
    `ec_weil(f:A ring,a1,a2,a3,a4,a6) n q2 p`;
    `ec_weil(f:A ring,a1,a2,a3,a4,a6) n
       (ec_add(f,a1,a2,a3,a4,a6) q1 q2) p`] THEN
  ASM_SIMP_TAC[EC_WEIL; EC_WEIL_SYM] THEN ASM_SIMP_TAC[EC_WEIL_LMUL]);;

let EC_WEIL_ZERO = prove
 (`!f a1 a2 a3 a4 a6:A n q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n NONE q = ring_1 f /\
            ec_weil(f,a1,a2,a3,a4,a6) n q NONE = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) NONE n = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th; GROUP_POW_ID]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_weil(f:A ring,a1,a2,a3,a4,a6) n NONE q = ring_1 f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `f:A ring` FIELD_MUL_EQ_SELF) THEN
    EXISTS_TAC `ec_weil(f:A ring,a1,a2,a3,a4,a6) n NONE q` THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `NONE:(A#A)option`; `NONE:(A#A)option`;
                   `q:(A#A)option`] EC_WEIL_LMUL) THEN
    ASM_REWRITE_TAC[ec_curve; ec_add] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[EC_WEIL; ec_curve];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `NONE:(A#A)option`; `q:(A#A)option`]
    EC_WEIL_SYM) THEN
  ASM_SIMP_TAC[ec_curve; RING_MUL_LID; EC_WEIL]);;

let EC_WEIL_POW = prove
 (`!f a1 a2 a3 a4 a6:A n m p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m) q =
            ring_pow f (ec_weil(f,a1,a2,a3,a4,a6) n p q) m /\
            ec_weil(f,a1,a2,a3,a4,a6) n p
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q m) =
            ring_pow f (ec_weil(f,a1,a2,a3,a4,a6) n p q) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; ring_pow; EC_WEIL_ZERO] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `m:num`; `p:(A#A)option`] EC_TORSION_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `m:num`; `q:(A#A)option`] EC_TORSION_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EC_WEIL_LMUL; EC_WEIL_RMUL]);;

let EC_WEIL_ROOT = prove
 (`!f a1 a2 a3 a4 a6:A n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ring_pow f (ec_weil(f,a1,a2,a3,a4,a6) n p q) n = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `n:num`; `p:(A#A)option`; `q:(A#A)option`]
    EC_WEIL_POW) THEN
  ASM_SIMP_TAC[EC_WEIL_ZERO]);;

let EC_WEIL_NEG = prove
 (`!f a1 a2 a3 a4 a6:A n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n (ec_neg(f,a1,a2,a3,a4,a6) p) q =
            ring_inv f (ec_weil(f,a1,a2,a3,a4,a6) n p q) /\
            ec_weil(f,a1,a2,a3,a4,a6) n p (ec_neg(f,a1,a2,a3,a4,a6) q) =
            ring_inv f (ec_weil(f,a1,a2,a3,a4,a6) n p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`] EC_TORSION_NEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`] EC_TORSION_NEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THENL
   [MATCH_MP_TAC RING_LINV_UNIQUE; MATCH_MP_TAC RING_RINV_UNIQUE] THEN
  ASM_SIMP_TAC[EC_WEIL; GSYM EC_WEIL_LMUL; GSYM EC_WEIL_RMUL] THEN
  ASM_SIMP_TAC[EC_ADD_LNEG; EC_ADD_NEG; EC_WEIL_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The isotropic bound: a set of n-torsion points on which the pairing is    *)
(* trivial has at most n elements.                                           *)
(* ------------------------------------------------------------------------- *)

let EC_WEIL_ITER = prove
 (`!f a1 a2 a3 a4 a6:A n a m.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) a /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) a n = NONE
        ==> ?u. u IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(u = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                (!r. ec_curve(f,a1,a2,a3,a4,a6) r
                     ==> ec_ford(f,a1,a2,a3,a4,a6) r u =
                         &n * (if r = ec_neg(f,a1,a2,a3,a4,a6)
                                       (group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                                  a m)
                               then &1 else &0) -
                         &n * (if r = NONE then &1 else &0)) /\
                (!h. h IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                     ==> ITER m (\h. ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                                       (ec_fmiller(f,a1,a2,a3,a4,a6)
                                          (ec_neg(f,a1,a2,a3,a4,a6) a) n)
                                       (ec_ftrans(f,a1,a2,a3,a4,a6) a h)) h =
                         ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) u
                           (ec_ftrans(f,a1,a2,a3,a4,a6)
                              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) a m)
                              h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `a:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `Fa = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) a) n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(MATCH_MP
      RING_MONOMORPHISM_IMP_HOMOMORPHISM th)) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dFa"))) THEN
  REPEAT STRIP_TAC THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_1 L:ecL` THEN
    ASM_SIMP_TAC[RING_1; ITER; group_pow; ec_neg; RING_MUL_LID;
                 FIELD_NONTRIVIAL; EC_FTRANS_NONE; INT_SUB_REFL] THEN
    X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `ring_1 L:ecL`)) THEN
    MATCH_MP_TAC EC_FORD_CONST THEN ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    FIRST_X_ASSUM(X_CHOOSE_THEN `u:ecL` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "du")
         (LABEL_TAC "Iu"))))) THEN
    EXISTS_TAC `ring_mul L Fa (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a u)` THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `m:num`; `a:(A#A)option`] EC_TORSION_POW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) a m`]
      EC_FTRANS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
               CONJUNCT1) THEN
    SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a u IN ring_carrier L /\
                  ~(ec_ftrans(f,a1,a2,a3,a4,a6) a u = ring_0 L)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_monomorphism (L,L)
                       (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a)`) THEN
      REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; group_pow] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `r:(A#A)option`; `Fa:ecL`;
                     `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a u`]
        EC_FORD_MUL) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `r:(A#A)option`; `a:(A#A)option`; `u:ecL`]
        EC_FORD_TRANS) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) a m`;
                     `a:(A#A)option`; `r:(A#A)option`] EC_ADD_EQ_NEG_SWAP) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `a:(A#A)option`;
                     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) a m`]
        EC_ADD_SYM) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th)) THEN
      REMOVE_THEN "du"
        (MP_TAC o SPEC `ec_add(f:A ring,a1,a2,a3,a4,a6) r a`) THEN
      USE_THEN "dFa" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ASM_SIMP_TAC[EC_CURVE_ADD] THEN INT_ARITH_TAC;
      X_GEN_TAC `h:ecL` THEN DISCH_TAC THEN
      REWRITE_TAC[ITER] THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6)
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) a m) h
                    IN ring_carrier L` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `a:(A#A)option`;
                     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) a m`;
                     `h:ecL`] EC_FTRANS_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC;
        MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_MUL)
         (check (fun th -> concl th =
            `ring_homomorphism (L,L) (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a)`)
                th)]) THEN
      SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a
                      (ec_ftrans(f,a1,a2,a3,a4,a6)
                        (group_pow (ec_group(f,a1,a2,a3,a4,a6)) a m) h)
                    IN ring_carrier L` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SIMP_TAC[RING_MUL_ASSOC]]]]);;

let EC_FORD_BOUND_ADD = prove
 (`!f a1 a2 a3 a4 a6:A d v w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        v IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (v = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         !r. ec_curve(f,a1,a2,a3,a4,a6) r
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r v + d r) /\
        (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         !r. ec_curve(f,a1,a2,a3,a4,a6) r
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r w + d r)
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) v w =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r
                            (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) v w) +
                          d r`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `v = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO] THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) v w =
                 ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `v:ecL`; `w:ecL`] EC_FORD_ADD) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `r:(A#A)option` o
    check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let EC_FORD_BOUND_SCALE = prove
 (`!f a1 a2 a3 a4 a6:A d c v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        c IN ring_carrier f /\
        v IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (v = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         !r. ec_curve(f,a1,a2,a3,a4,a6) r
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r v + d r)
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) v =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r
                            (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
                              v) + d r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `c = ring_0 f:A` THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
  ASM_CASES_TAC `v = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISJ2_TAC THEN
  X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EC_FORD_MUL; EC_FORD_CONST; INT_ADD_LID]);;

let EC_FMILLER_TRANS_BOUND = prove
 (`!f a1 a2 a3 a4 a6:A n a v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) a /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) a n = NONE /\
        v IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (v = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         !r. ec_curve(f,a1,a2,a3,a4,a6) r
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r v +
                       &n * (if r = NONE then &1 else &0))
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) a) n)
              (ec_ftrans(f,a1,a2,a3,a4,a6) a v) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r
                            (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                              (ec_fmiller(f,a1,a2,a3,a4,a6)
                                 (ec_neg(f,a1,a2,a3,a4,a6) a) n)
                              (ec_ftrans(f,a1,a2,a3,a4,a6) a v)) +
                          &n * (if r = NONE then &1 else &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `a:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `Fa = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) a) n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dFa"))) THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `v = ring_0 L:ecL` THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
     `ring_homomorphism (L,L) (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a)`)) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN
  X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a v IN ring_carrier L /\
                ~(ec_ftrans(f,a1,a2,a3,a4,a6) a v = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `Fa:ecL`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a v`] EC_FORD_MUL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `a:(A#A)option`; `v:ecL`] EC_FORD_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(A#A)option`; `a:(A#A)option`; `r:(A#A)option`]
    EC_ADD_EQ_NEG_SWAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ec_add(f:A ring,a1,a2,a3,a4,a6) r a` o
    check (is_forall o concl)) THEN
  USE_THEN "dFa" (MP_TAC o SPEC `r:(A#A)option`) THEN
  ASM_SIMP_TAC[EC_CURVE_ADD] THEN INT_ARITH_TAC);;

let EC_FORD_EIGEN_INVARIANT = prove
 (`!f a1 a2 a3 a4 a6:A n a h c r.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) a /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) a n = NONE /\
        h IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(h = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        c IN ring_carrier f /\ ec_curve(f,a1,a2,a3,a4,a6) r /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) a) n)
          (ec_ftrans(f,a1,a2,a3,a4,a6) a h) =
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) h
        ==> ec_ford(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r a) h +
            &n * (if ec_add(f,a1,a2,a3,a4,a6) r a = NONE then &1 else &0) =
            ec_ford(f,a1,a2,a3,a4,a6) r h +
            &n * (if r = NONE then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `a:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  ABBREV_TAC `L = ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `Fa = ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg(f,a1,a2,a3,a4,a6) a) n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dFa"))) THEN
  STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `c:A`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o GSYM) THEN
  SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a h IN ring_carrier L /\
                ~(ec_ftrans(f,a1,a2,a3,a4,a6) a h = ring_0 L) /\
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) =
                  ring_0 L)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul L Fa (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a h) =
      ring_mul L (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) h` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ec_ford(f:A ring,a1,a2,a3,a4,a6) r` o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) =
                     `ring_mul L Fa
                        (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a h)`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `Fa:ecL`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a h`] EC_FORD_MUL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                 `h:ecL`] EC_FORD_MUL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `a:(A#A)option`; `h:ecL`] EC_FORD_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(A#A)option`; `a:(A#A)option`; `r:(A#A)option`]
    EC_ADD_EQ_NEG_SWAP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`; `c:A`] EC_FORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th)) THEN
  REMOVE_THEN "dFa" (MP_TAC o SPEC `r:(A#A)option`) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in is_eq c && type_of(lhs c) = `:int`))) THEN
  INT_ARITH_TAC);;

let EC_FORD_INVARIANT_CARD = prove
 (`!f a1 a2 a3 a4 a6:A n h s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        h IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(h = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        FINITE s /\ (!a. a IN s ==> ec_curve(f,a1,a2,a3,a4,a6) a) /\
        (!r. ec_curve(f,a1,a2,a3,a4,a6) r
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r h +
                       &n * (if r = NONE then &1 else &0)) /\
        (!a r. a IN s /\ ec_curve(f,a1,a2,a3,a4,a6) r
               ==> ec_ford(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) r a) h +
                   &n * (if ec_add(f,a1,a2,a3,a4,a6) r a = NONE
                         then &1 else &0) =
                   ec_ford(f,a1,a2,a3,a4,a6) r h +
                   &n * (if r = NONE then &1 else &0))
        ==> CARD s <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `D = \r. ec_ford(f:A ring,a1,a2,a3,a4,a6) r h +
                      &n * (if r = NONE then &1 else &0)` THEN
  SUBGOAL_THEN
   `(!r. ec_curve(f:A ring,a1,a2,a3,a4,a6) r
         ==> &0 <= (D:(A#A)option->int) r) /\
    (!a r. a IN s /\ ec_curve(f:A ring,a1,a2,a3,a4,a6) r
           ==> D(ec_add(f,a1,a2,a3,a4,a6) r a) = (D:(A#A)option->int) r)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `t = (NONE:(A#A)option) INSERT
                  {r | ec_curve(f,a1,a2,a3,a4,a6) r /\
                       ~(ec_ford(f,a1,a2,a3,a4,a6) r h = &0)}` THEN
  SUBGOAL_THEN `FINITE(t:(A#A)option->bool) /\
                (!r. r IN t ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) r)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[FINITE_INSERT; EC_FORD_FINITE; IN_INSERT; IN_ELIM_THM] THEN
    SMT_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum t (D:(A#A)option->int) = &n` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[ISUM_ADD] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `h:ecL`; `t:(A#A)option->bool`] EC_FORD_SUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
      SIMP_TAC[IN_INSERT; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COND_RAND; INT_MUL_RZERO; INT_MUL_RID; ISUM_DELTA] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_INSERT] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?r0. r0 IN t /\ &1 <= (D:(A#A)option->int) r0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `isum t (D:(A#A)option->int) = &0` MP_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
      MATCH_MP_TAC(INT_ARITH `!x:int. &0 <= x /\ ~(&1 <= x) ==> x = &0`) THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN s ==> ec_add(f:A ring,a1,a2,a3,a4,a6) r0 a IN t /\
                   &1 <= (D:(A#A)option->int) (ec_add(f,a1,a2,a3,a4,a6) r0 a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(A#A)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&1 <= (D:(A#A)option->int) (ec_add(f:A ring,a1,a2,a3,a4,a6) r0 a)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN
    ASM_CASES_TAC `ec_add(f:A ring,a1,a2,a3,a4,a6) r0 a = NONE` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `&1 <= (D:(A#A)option->int) (ec_add(f:A ring,a1,a2,a3,a4,a6) r0 a)` THEN
    EXPAND_TAC "D" THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD(s:(A#A)option->bool)) <= &n:int` MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[INT_OF_NUM_LE]] THEN
  SUBGOAL_THEN `CARD(s:(A#A)option->bool) =
                CARD(IMAGE (ec_add(f:A ring,a1,a2,a3,a4,a6) r0) s)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:(A#A)option`; `b:(A#A)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `r0:(A#A)option`;
                   `a:(A#A)option`; `b:(A#A)option`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[IN];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `isum (IMAGE (ec_add(f:A ring,a1,a2,a3,a4,a6) r0) s)
                   (D:(A#A)option->int)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `isum (IMAGE (ec_add(f:A ring,a1,a2,a3,a4,a6) r0) s)
                     (\r:(A#A)option. &1)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ISUM_CONST; FINITE_IMAGE; INT_MUL_RID; INT_LE_REFL];
      MATCH_MP_TAC ISUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE]];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&n:int`)) THEN
    MATCH_MP_TAC ISUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_DIFF]]);;

let EC_WEIL_ISOTROPIC = prove
 (`!f a1 a2 a3 a4 a6:A n s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        (!p. p IN s ==> ec_curve(f,a1,a2,a3,a4,a6) p /\
                        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE) /\
        (!p q. p IN s /\ q IN s ==> ec_weil(f,a1,a2,a3,a4,a6) n p q = ring_1 f)
        ==> FINITE s /\ CARD s <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `FINITE(s:(A#A)option->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                     group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}` THEN
    ASM_SIMP_TAC[EC_TORSION_CARD_LE; SUBSET; IN_ELIM_THM];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                 `{h | h IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
                       (h = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                        !r. ec_curve(f,a1,a2,a3,a4,a6) r
                            ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) r h +
                                      &n * (if r = NONE then &1 else &0))}`;
                 `\a h. ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                          (ec_fmiller(f,a1,a2,a3,a4,a6)
                             (ec_neg(f,a1,a2,a3,a4,a6) a) n)
                          (ec_ftrans(f,a1,a2,a3,a4,a6) a h)`;
                 `s:(A#A)option->bool`] COMMUTING_EIGENVECTOR) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FKAPPA) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FKAPPA_CLAUSES) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FFIELD_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!a. a IN s
          ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) a /\
              group_pow (ec_group(f,a1,a2,a3,a4,a6)) a n = NONE /\
              ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) a) n IN
              ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
              ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                                ec_ffield(f,a1,a2,a3,a4,a6))
                               (ec_ftrans(f,a1,a2,a3,a4,a6) a) /\
              (!c. c IN ring_carrier f
                   ==> ec_ftrans(f,a1,a2,a3,a4,a6) a
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`
    (LABEL_TAC "Sa") THENL
     [X_GEN_TAC `a:(A#A)option` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `a:(A#A)option` o check (fun th ->
        free_in `s:(A#A)option->bool` (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `n:num`; `a:(A#A)option`] EC_FMILLER_TORSION) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `a:(A#A)option`] EC_FTRANS) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_SIMP_TAC[RING_0];
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      MATCH_MP_TAC EC_FORD_BOUND_ADD THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC EC_FORD_BOUND_SCALE THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
      X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`)) THEN
      ASM_SIMP_TAC[EC_FORD_CONST; RING_1; FIELD_NONTRIVIAL] THEN
      REWRITE_TAC[INT_ADD_LID] THEN MATCH_MP_TAC INT_LE_MUL THEN
      REWRITE_TAC[INT_POS] THEN COND_CASES_TAC THEN INT_ARITH_TAC;
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      REMOVE_THEN "Sa" (MP_TAC o SPEC `a:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MATCH_MP_TAC EC_FMILLER_TRANS_BOUND THEN ASM_REWRITE_TAC[]];
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      REMOVE_THEN "Sa" (MP_TAC o SPEC `a:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a v IN
                    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                    ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a w IN
                    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_ADD_LDISTRIB;
        MATCH_MP RING_HOMOMORPHISM_ADD
         (check (fun th -> free_in `a:(A#A)option` (concl th) &&
                   fst(strip_comb(concl th)) =
                   `ring_homomorphism:ecL ring#ecL ring->(ecL->ecL)->bool`)
                th)]);
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      REMOVE_THEN "Sa" (MP_TAC o SPEC `a:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a v IN
                    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
                    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[
        MATCH_MP RING_HOMOMORPHISM_MUL
         (check (fun th -> free_in `a:(A#A)option` (concl th) &&
                   fst(strip_comb(concl th)) =
                   `ring_homomorphism:ecL ring#ecL ring->(ecL->ecL)->bool`)
                th)]) THEN
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(ISPEC
        `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` RING_MUL_AC))) THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      USE_THEN "Sa" (MP_TAC o SPEC `a:(A#A)option`) THEN
      REMOVE_THEN "Sa" (MP_TAC o SPEC `b:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a
          (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) b) n) IN
        ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ec_ftrans(f:A ring,a1,a2,a3,a4,a6) b
          (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) a) n) IN
        ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ec_ftrans(f:A ring,a1,a2,a3,a4,a6) a v IN
        ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ec_ftrans(f:A ring,a1,a2,a3,a4,a6) b v IN
        ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `n:num`; `a:(A#A)option`; `b:(A#A)option`] EC_WEIL) THEN
      ASM_SIMP_TAC[RING_MUL; RING_MUL_LID] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `a:(A#A)option`; `b:(A#A)option`] EC_ADD_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[
        MATCH_MP RING_HOMOMORPHISM_MUL
         (check (fun th -> free_in `a:(A#A)option` (concl th) &&
                   fst(strip_comb(concl th)) =
                   `ring_homomorphism:ecL ring#ecL ring->(ecL->ecL)->bool`)
                th)]) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[
        MATCH_MP RING_HOMOMORPHISM_MUL
         (check (fun th -> free_in `b:(A#A)option` (concl th) &&
                   fst(strip_comb(concl th)) =
                   `ring_homomorphism:ecL ring#ecL ring->(ecL->ecL)->bool`)
                th)]) THEN
      ASM_SIMP_TAC[EC_FTRANS_ADD] THEN
      SUBGOAL_THEN
       `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) b a) v IN
        ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `b:(A#A)option`; `a:(A#A)option`; `v:ecL`]
          EC_FTRANS_ADD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL];
      X_GEN_TAC `a:(A#A)option` THEN DISCH_TAC THEN
      REMOVE_THEN "Sa" (MP_TAC o SPEC `a:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `n:num`; `a:(A#A)option`; `n:num`] EC_WEIL_ITER) THEN
      ASM_REWRITE_TAC[ec_neg; INT_SUB_REFL] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:ecL` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `u:ecL`] EC_FORD_CONSTANT) THEN
      ASM_SIMP_TAC[INT_LE_REFL] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:ecL` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
      UNDISCH_TAC `u = ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[EC_FTRANS_NONE]];
    DISCH_THEN(X_CHOOSE_THEN `h:ecL` (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig")))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_FORD_INVARIANT_CARD THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                          `h:ecL`] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:(A#A)option`; `r:(A#A)option`] THEN STRIP_TAC THEN
    REMOVE_THEN "eig" (MP_TAC o SPEC `a:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC EC_FORD_EIGEN_INVARIANT THEN EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Independent points give a pairing value of exact order n; rationality of  *)
(* the pairing.                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_POW = prove
 (`!f a1 a2 a3 a4 a6:A p m.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(f,a1,a2,a3,a4,a6)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                 `m:num`] GROUP_POW) THEN
  ASM_REWRITE_TAC[IN]);;

let EC_WEIL_POW2 = prove
 (`!f a1 a2 a3 a4 a6:A n i j p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p i)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q j) =
            ring_pow f (ec_weil(f,a1,a2,a3,a4,a6) n p q) (i * j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `j:num`; `q:(A#A)option`] EC_TORSION_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_WEIL_POW; EC_WEIL; RING_POW_POW] THEN
  REWRITE_TAC[MULT_SYM]);;

let EC_WEIL_ORDER = prove
 (`!f a1 a2 a3 a4 a6:A n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE /\
        (!i j i' j'. i < n /\ j < n /\ i' < n /\ j' < n /\
                     ec_add(f,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p i)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q j) =
                     ec_add(f,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p i')
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q j')
                     ==> i = i' /\ j = j')
        ==> ring_order f (ec_weil(f,a1,a2,a3,a4,a6) n p q) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `q:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `q:(A#A)option`; `p:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `q:(A#A)option`] EC_WEIL_SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`; `q:(A#A)option`] EC_WEIL_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = ec_weil(f:A ring,a1,a2,a3,a4,a6) n p q` THEN
  ABBREV_TAC `z' = ec_weil(f:A ring,a1,a2,a3,a4,a6) n q p` THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     can (find_term ((=) `ec_ftrans:A ring#A#A#A#A#A->(A#A)option->ecL->ecL`))
         (concl th)))) THEN
  ABBREV_TAC `d = ring_order f (z:A)` THEN
  SUBGOAL_THEN `d divides n /\ ring_pow f (z:A) d = ring_1 f`
   STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[RING_POW_EQ_1; RING_POW_RING_ORDER]; ALL_TAC] THEN
   SUBGOAL_THEN `ring_pow f (z':A) d = ring_1 f` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`f:A ring`; `z:A`; `z':A`; `d:num`] RING_MUL_POW) THEN
     ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_LID; RING_POW] THEN MESON_TAC[];
     ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `!d n:num. d <= n /\ ~(d < n) ==> d = n`) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[DIVIDES_LE]; DISCH_TAC] THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` (ASSUME_TAC o SYM) o
     REWRITE_RULE[divides] o check (fun th -> concl th = `d divides n`)) THEN
   SUBGOAL_THEN `~(d = 0) /\ 2 <= k` STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `d:num < n` THEN UNDISCH_TAC `~(n:num = 0)` THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
       concl th = `d * k:num = n`)) THEN
     ASM_CASES_TAC `d:num = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
     ASM_CASES_TAC `k:num = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
     ASM_CASES_TAC `k:num = 1` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT_REFL] THEN
     ASM_ARITH_TAC;
     ALL_TAC] THEN
  ABBREV_TAC `q' = group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q d` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `d:num`; `q:(A#A)option`] EC_TORSION_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_weil(f:A ring,a1,a2,a3,a4,a6) n p q' = ring_1 f /\
                ec_weil(f:A ring,a1,a2,a3,a4,a6) n q' p = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `d:num`; `p:(A#A)option`; `q:(A#A)option`]
      EC_WEIL_POW) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `d:num`; `q:(A#A)option`; `p:(A#A)option`]
      EC_WEIL_POW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && is_imp(snd(strip_forall(concl th))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
     `IMAGE (\(i,j). ec_add(f:A ring,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p i)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q' j))
            ({i:num | i < n} CROSS {j:num | j < k})`] EC_WEIL_ISOTROPIC) THEN
   ASM_REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2; FORALL_PAIR_THM;
                   IN_CROSS; IN_ELIM_THM] THEN
   ANTS_TAC THENL
   [CONJ_TAC THENL
    [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
     MATCH_MP_TAC EC_TORSION_ADD THEN
     ASM_SIMP_TAC[EC_TORSION_POW; EC_CURVE_POW];
     MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
     STRIP_TAC THEN
     ASM_SIMP_TAC[EC_WEIL_LMUL; EC_WEIL_RMUL; EC_TORSION_ADD; EC_CURVE_ADD;
                  EC_TORSION_POW; EC_CURVE_POW] THEN
     ASM_SIMP_TAC[EC_WEIL_POW2; EC_WEIL_REFL; RING_POW_ONE; RING_MUL_LID;
                  RING_1]];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
   MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN DISCH_TAC THEN
   MATCH_MP_TAC(ARITH_RULE `!a b:num. a < b ==> ~(b <= a)`) THEN
   MATCH_MP_TAC LTE_TRANS THEN
   EXISTS_TAC `CARD({i:num | i < n} CROSS {j:num | j < k})` THEN
   CONJ_TAC THENL
    [SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
     GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n:num = n * 1`] THEN
     REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `2 <= k` THEN ARITH_TAC;
     MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
     MATCH_MP_TAC CARD_IMAGE_INJ THEN
     SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
     REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
     MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `d * j:num < n /\ d * j':num < n` STRIP_ASSUME_TAC THENL
      [UNDISCH_TAC `d * k:num = n` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
       ASM_REWRITE_TAC[LT_MULT_LCANCEL];
       ALL_TAC] THEN
     SUBGOAL_THEN
      `!m. group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q (d * m) =
           group_pow (ec_group(f,a1,a2,a3,a4,a6)) q' m`
     ASSUME_TAC THENL
      [GEN_TAC THEN EXPAND_TAC "q'" THEN MATCH_MP_TAC GROUP_POW_MUL THEN
       MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
         EC_GROUP_CURVE) THEN
       ASM_SIMP_TAC[IN];
       ALL_TAC] THEN
     FIRST_X_ASSUM(MP_TAC o
       SPECL [`i:num`; `d * j:num`; `i':num`; `d * j':num`] o
       check (fun th -> is_forall(concl th) &&
                        is_imp(snd(strip_forall(concl th))))) THEN
     ASM_REWRITE_TAC[EQ_MULT_LCANCEL]]]);;

let FIELD_MUL_EQ_DIV = prove
 (`!r a x y:A.
        field r /\ a IN ring_carrier r /\ x IN ring_carrier r /\
        ~(x = ring_0 r) /\ ring_mul r a x = y
        ==> a = ring_div r y x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIELD_TAC);;

let EC_WEIL_SUBFIELD = prove
 (`!f a1 a2 a3 a4 a6:A s n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ s subfield_of f /\
        a1 IN s /\ a2 IN s /\ a3 IN s /\ a4 IN s /\ a6 IN s /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE /\
        (!x y. p = SOME(x,y) ==> x IN s /\ y IN s) /\
        (!x y. q = SOME(x,y) ==> x IN s /\ y IN s)
        ==> ec_weil(f,a1,a2,a3,a4,a6) n p q IN s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`; `p:(A#A)option`; `p:(A#A)option`]
    EC_SUBFIELD_POINTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`; `q:(A#A)option`; `q:(A#A)option`]
    EC_SUBFIELD_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_CURVE_NEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_CURVE_NEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`; `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`; `n:num`]
    EC_FRAT_FMILLER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`; `ec_neg(f:A ring,a1,a2,a3,a4,a6) q`; `n:num`]
    EC_FRAT_FMILLER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`; `p:(A#A)option`;
                 `ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) q) n`] EC_FRAT_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A->bool`; `q:(A#A)option`;
                 `ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) p) n`] EC_FRAT_TRANS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `s:A->bool`; `ec_weil(f:A ring,a1,a2,a3,a4,a6) n p q`]
     EC_FRAT_CONST_IN) THEN
   MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `n:num`; `p:(A#A)option`; `q:(A#A)option`] EC_WEIL) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     ASSUME_TAC)) THEN
   DISCH_THEN MATCH_MP_TAC THEN
   MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `n:num`; `p:(A#A)option`; `q:(A#A)option`]
     EC_FMILLER_TRANS) THEN
   MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `n:num`; `q:(A#A)option`] EC_FMILLER_TORSION) THEN
   MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
     EC_FKAPPA_CLAUSES) THEN
   MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
     EC_FFIELD_BASICS) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))) THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))) THEN
  SUBGOAL_THEN
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
       (poly_const f (ec_weil(f,a1,a2,a3,a4,a6) n p q)) =
     ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n)
        (ec_ftrans(f,a1,a2,a3,a4,a6) p
          (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) q) n)))
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) q) n)
        (ec_ftrans(f,a1,a2,a3,a4,a6) q
          (ec_fmiller(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) n)))`
   SUBST1_TAC THENL
    [MATCH_MP_TAC FIELD_MUL_EQ_DIV THEN
     ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0];
     MATCH_MP_TAC EC_FRAT_DIV THEN ASM_REWRITE_TAC[] THEN
     CONJ_TAC THEN MATCH_MP_TAC EC_FRAT_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bases of E[n]: primitivity and nondegeneracy when the characteristic does *)
(* not divide n.                                                             *)
(* ------------------------------------------------------------------------- *)

let INT_REM_CONG_TAC =
  REWRITE_TAC[INT_REM_EQ] THEN
  W(fun (_,w) ->
    let rems = setify Term.(<=) (find_terms
      (fun t -> match t with
                  Comb(Comb(Const("rem",_),_),_) -> true
                | _ -> false) w) in
    MAP_EVERY (fun t -> let a = lhand t and n = rand t in
                        MP_TAC(SPECL [a;n] INT_REM_MOD_SELF)) rems) THEN
  CONV_TAC INTEGER_RULE;;

let ISOMORPHIC_PROD_INTEGER_MOD_BASIS = prove
 (`!(G:A group) m n.
        m divides n /\ ~(n = 0) /\
        G isomorphic_group
        prod_group (integer_mod_group m) (integer_mod_group n)
        ==> ?x y. x IN group_carrier G /\ y IN group_carrier G /\
                  group_pow G x m = group_id G /\
                  group_pow G y m = group_id G /\
                  (!i j i' j'.
                     i < m /\ j < m /\ i' < m /\ j' < m /\
                     group_mul G (group_pow G x i) (group_pow G y j) =
                     group_mul G (group_pow G x i') (group_pow G y j')
                     ==> i = i' /\ j = j') /\
                  (m = n
                   ==> !z. z IN group_carrier G
                           ==> ?i j. i < n /\ j < n /\
                                     z = group_mul G (group_pow G x i)
                                                     (group_pow G y j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  REWRITE_TAC[isomorphic_group; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int#int->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)) THEN
  ABBREV_TAC `H = prod_group (integer_mod_group m)
                             (integer_mod_group (m * k))` THEN
  EXISTS_TAC `(h:int#int->A)(&1 rem &m,&0)` THEN
  EXISTS_TAC `(h:int#int->A)(&0,&k rem &(m * k))` THEN
  SUBGOAL_THEN `(&1 rem &m,&0) IN group_carrier H /\
                 (&0,&k rem &(m * k)) IN group_carrier H /\
                 (!i j. (&i rem &m,&(k * j) rem &(m * k)) IN group_carrier H)`
   STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "H" THEN
     REWRITE_TAC[PROD_GROUP; IN_CROSS; INTEGER_MOD_GROUP_1R;
                 INTEGER_MOD_GROUP_0];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `!i j. group_mul G (group_pow G ((h:int#int->A)(&1 rem &m,&0)) i)
                       (group_pow G (h(&0,&k rem &(m * k))) j) =
           h(&i rem &m,&(k * j) rem &(m * k))`
   ASSUME_TAC THENL
    [REPEAT GEN_TAC THEN
     FIRST_ASSUM(fun th ->
       ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
     FIRST_ASSUM(fun th ->
       ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_MUL th); GROUP_POW]) THEN
     AP_TERM_TAC THEN EXPAND_TAC "H" THEN
     SIMP_TAC[GROUP_POW_PROD_GROUP; INTEGER_MOD_GROUP_1R;
              INTEGER_MOD_GROUP_0; PROD_GROUP; INTEGER_MOD_GROUP;
              GROUP_POW_INTEGER_MOD_GROUP; PAIR_EQ] THEN
     REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONJ_TAC THEN INT_REM_CONG_TAC;
     ALL_TAC] THEN
  SUBGOAL_THEN `(h:int#int->A)(&0,&0) = group_id G` ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
       GEN_REWRITE_RULE I [group_homomorphism]) THEN
     EXPAND_TAC "H" THEN REWRITE_TAC[PROD_GROUP; INTEGER_MOD_GROUP];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `!z. z IN group_carrier H ==> (h:int#int->A) z IN group_carrier G`
   ASSUME_TAC THENL
    [UNDISCH_TAC
      `IMAGE (h:int#int->A) (group_carrier H) = group_carrier G` THEN
     DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN SIMP_TAC[FUN_IN_IMAGE];
     ALL_TAC] THEN
  SUBGOAL_THEN `(h:int#int->A)(&1 rem &m,&0) IN group_carrier G /\
                 (h:int#int->A)(&0,&k rem &(m * k)) IN group_carrier G`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
   SUBGOAL_THEN `!i n. i < n ==> &i rem &n = &i` ASSUME_TAC THENL
    [SIMP_TAC[INT_REM_EQ_SELF; INT_ABS_NUM; INT_OF_NUM_LT; INT_POS];
     ALL_TAC] THEN
   SUBGOAL_THEN `&(k * m) rem &(m * k) = &0` ASSUME_TAC THENL
    [REWRITE_TAC[INT_REM_EQ_0; GSYM INT_OF_NUM_MUL] THEN
     CONV_TAC INTEGER_RULE;
     ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `0`] o check (fun th ->
       is_eq(snd(strip_forall(concl th))) &&
       length(fst(strip_forall(concl th))) = 2)) THEN
     REWRITE_TAC[group_pow; INT_REM_REFL; INT_REM_ZERO; MULT_CLAUSES] THEN
     ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW];
    ALL_TAC] THEN
  CONJ_TAC THENL
    [FIRST_ASSUM(MP_TAC o SPECL [`0`; `m:num`] o check (fun th ->
       is_eq(snd(strip_forall(concl th))) &&
       length(fst(strip_forall(concl th))) = 2)) THEN
     REWRITE_TAC[group_pow; INT_REM_ZERO] THEN ASM_REWRITE_TAC[] THEN
     ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW];
     ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. j < m ==> k * j < m * k` ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN
     SUBST1_TAC(ISPECL [`m:num`; `k:num`] MULT_SYM) THEN
     ASM_REWRITE_TAC[LT_MULT_LCANCEL];
     ALL_TAC] THEN
   CONJ_TAC THENL
    [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
     STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPECL
       [`(&i rem &m,&(k * j) rem &(m * k))`;
        `(&i' rem &m,&(k * j') rem &(m * k))`] o
       check (fun th -> is_forall(concl th) &&
                        type_of(hd(fst(strip_forall(concl th)))) =
                        `:int#int`)) THEN
     ASM_REWRITE_TAC[PAIR_EQ] THEN
     ASM_SIMP_TAC[INT_OF_NUM_EQ; EQ_MULT_LCANCEL];
     ALL_TAC] THEN
  DISCH_TAC THEN
   FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
     type_of(hd(fst(strip_forall(concl th)))) = `:int#int`)) THEN
   SUBGOAL_THEN `k = 1` SUBST_ALL_TAC THENL
    [UNDISCH_TAC `m:num = m * k` THEN UNDISCH_TAC `~(m:num = 0)` THEN
     REWRITE_TAC[ARITH_RULE `m = m * k <=> m * 1 = m * k`;
                 EQ_MULT_LCANCEL] THEN
     ARITH_TAC;
     ALL_TAC] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
   REWRITE_TAC[MULT_CLAUSES] THEN X_GEN_TAC `z:A` THEN
   UNDISCH_TAC
    `IMAGE (h:int#int->A) (group_carrier H) = group_carrier G` THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM] THEN
   DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
     (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
   EXPAND_TAC "H" THEN REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN
   ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM] THEN
   STRIP_TAC THEN
   MP_TAC(SPEC `a:int` INT_OF_NUM_EXISTS) THEN
   MP_TAC(SPEC `b:int` INT_OF_NUM_EXISTS) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
   DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
   MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN ASM_SIMP_TAC[]);;

let EC_TORSION_SUBGROUP = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}
            subgroup_of ec_group(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} =
    group_kernel (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
                 (\x. group_pow (ec_group(f,a1,a2,a3,a4,a6)) x n)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_kernel; EC_GROUP; EC_GROUP_NONSINGULAR;
                 ec_nonsingular] THEN
    REWRITE_TAC[IN];
    MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_EC_GROUP]]);;

let EC_TORSION_BASIS = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> ?p q. ec_curve(f,a1,a2,a3,a4,a6) p /\
                  ec_curve(f,a1,a2,a3,a4,a6) q /\
                  group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
                  group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE /\
                  (!i j i' j'.
                     i < n /\ j < n /\ i' < n /\ j' < n /\
                     ec_add(f,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p i)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q j) =
                     ec_add(f,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p i')
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q j')
                     ==> i = i' /\ j = j') /\
                  (!r. ec_curve(f,a1,a2,a3,a4,a6) r /\
                       group_pow (ec_group(f,a1,a2,a3,a4,a6)) r n = NONE
                       ==> ?i j. i < n /\ j < n /\
                                 r = ec_add(f,a1,a2,a3,a4,a6)
                                       (group_pow
                                         (ec_group(f,a1,a2,a3,a4,a6)) p i)
                                       (group_pow
                                         (ec_group(f,a1,a2,a3,a4,a6)) q j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_STRUCTURE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_SUBGROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
       {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}`;
    `n:num`; `n:num`] ISOMORPHIC_PROD_INTEGER_MOD_BASIS) THEN
  ASM_SIMP_TAC[DIVIDES_REFL; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; SUBGROUP_GENERATED;
              IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` (X_CHOOSE_THEN `y:(A#A)option`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x:(A#A)option`; `y:(A#A)option`] THEN
  ASM_REWRITE_TAC[]);;

let EC_WEIL_PRIMITIVE = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> ?p q. ec_curve(f,a1,a2,a3,a4,a6) p /\
                  ec_curve(f,a1,a2,a3,a4,a6) q /\
                  group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
                  group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE /\
                  ring_order f (ec_weil(f,a1,a2,a3,a4,a6) n p q) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_WEIL_ORDER THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_0]);;

let EC_WEIL_NONDEGENERATE = prove
 (`!f a1 a2 a3 a4 a6:A n p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE /\
        (!q. ec_curve(f,a1,a2,a3,a4,a6) q /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE
             ==> ec_weil(f,a1,a2,a3,a4,a6) n p q = ring_1 f)
        ==> p = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(A#A)option` (X_CHOOSE_THEN `v:(A#A)option`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `p:(A#A)option`)))))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `u:(A#A)option`; `v:(A#A)option`] EC_WEIL_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    length(fst(strip_forall(concl th))) = 4)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `u:(A#A)option`; `v:(A#A)option`] EC_WEIL_SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `u:(A#A)option`; `v:(A#A)option`] EC_WEIL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `v:(A#A)option`; `u:(A#A)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) `ec_ftrans:A ring#A#A#A#A#A->(A#A)option->ecL->ecL`))
        (concl th)))) THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `v:(A#A)option` th) THEN
                           MP_TAC(SPEC `u:(A#A)option` th)) o
    check (fun th -> is_forall(concl th) &&
                     length(fst(strip_forall(concl th))) = 1)) THEN
  ASM_SIMP_TAC[EC_WEIL_LMUL; EC_CURVE_POW; EC_TORSION_POW; EC_WEIL_POW;
               EC_WEIL_REFL; RING_POW_ONE; RING_MUL_LID; RING_MUL_RID;
               RING_POW; EC_WEIL] THEN
  ABBREV_TAC `z = ec_weil(f:A ring,a1,a2,a3,a4,a6) n u v` THEN
  ABBREV_TAC `z' = ec_weil(f:A ring,a1,a2,a3,a4,a6) n v u` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow f (z:A) j = ring_1 f` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `z:A`; `z':A`; `j:num`] RING_MUL_POW) THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 0 /\ j = 0` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL [`f:A ring`; `z:A`; `i:num`] RING_POW_EQ_1) THEN
    MP_TAC(ISPECL [`f:A ring`; `z:A`; `j:num`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP_CURVE) THEN
    ASM_SIMP_TAC[group_pow; ec_add]]);;

(* ------------------------------------------------------------------------- *)
(* In characteristic p the p^e-th roots of unity are trivial, so E[p^e] has  *)
(* at most p^e elements and is cyclic.                                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_POW_CHAR_EXP_EQ_1 = prove
 (`!f e (x:A).
        field f /\ prime(ring_char f) /\ x IN ring_carrier f /\
        ring_pow f x (ring_char f EXP e) = ring_1 f
        ==> x = ring_1 f`,
  (* Library/ringtheory.ml *)
  ACCEPT_TAC FIELD_CHAR_POW_EQ_1);;

let EC_TORSION_CHAR = prove
 (`!f a1 a2 a3 a4 a6:A e.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ prime(ring_char f)
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p
                                  (ring_char f EXP e) = NONE} /\
            CARD {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                      group_pow (ec_group(f,a1,a2,a3,a4,a6)) p
                                (ring_char f EXP e) = NONE}
            <= ring_char f EXP e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `ring_char(f:A ring) EXP e`] EC_WEIL_ISOTROPIC) THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `q:(A#A)option`] THEN STRIP_TAC THEN
  MATCH_MP_TAC FIELD_POW_CHAR_EXP_EQ_1 THEN EXISTS_TAC `e:num` THEN
  ASM_SIMP_TAC[EC_WEIL; EC_WEIL_ROOT]);;

let EC_TORSION_CHAR_CYCLIC = prove
 (`!f a1 a2 a3 a4 a6:A e.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ prime(ring_char f)
        ==> cyclic_group
             (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                     group_pow (ec_group(f,a1,a2,a3,a4,a6)) p
                               (ring_char f EXP e) = NONE})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_char(f:A ring) EXP e`] EC_TORSION_SUBGROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:num`]
    EC_TORSION_CHAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `1`]
    EC_TORSION_CHAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[EXP_1] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_ABELIAN_GROUP_CYCLIC_TORSION THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
               ABELIAN_EC_GROUP] THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `l = ring_char(f:A ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRANS_TAC LE_TRANS
     `CARD {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (ring_char f) =
                NONE}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    TRANS_TAC LE_TRANS `CARD {NONE:(A#A)option}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SING] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                     `l:num`; `ring_char(f:A ring) EXP e`]
        GROUP_POW_COPRIME_EQ_ID) THEN
      ASM_REWRITE_TAC[IN; COPRIME_REXP] THEN DISCH_THEN MATCH_MP_TAC THEN
      DISJ1_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[CARD_SING] THEN ASM_SMT_TAC[PRIME_GE_2; LE_TRANS;
        ARITH_RULE `1 <= 2`]]]);;

(* ------------------------------------------------------------------------- *)
(* Full m-torsion over k gives an element of order m in k: consequences for  *)
(* finite fields and for the torsion of E(Q).                                *)
(* ------------------------------------------------------------------------- *)

let EC_FULL_TORSION_ROOT = prove
 (`!k a1 a2 a3 a4 a6:A m x y.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(m = 0) /\
        ec_curve(k,a1,a2,a3,a4,a6) x /\ ec_curve(k,a1,a2,a3,a4,a6) y /\
        group_pow (ec_group(k,a1,a2,a3,a4,a6)) x m = NONE /\
        group_pow (ec_group(k,a1,a2,a3,a4,a6)) y m = NONE /\
        (!i j i' j'. i < m /\ j < m /\ i' < m /\ j' < m /\
                     ec_add(k,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) x i)
                       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) y j) =
                     ec_add(k,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) x i')
                       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) y j')
                     ==> i = i' /\ j = j')
        ==> ?c. c IN ring_carrier k /\ ring_order k c = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring`
   (INST_TYPE [`:A#num`,`:B`] ALGEBRAIC_CLOSURE_EXISTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INFINITE_CROSS_UNIV; num_INFINITE] THEN
    REWRITE_TAC[le_c; IN_UNIV] THEN EXISTS_TAC `\x:A. (x,0)` THEN
    SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->A#num) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
    h a6 IN ring_carrier l /\
    ~(ec_disc(l,h a1,h a2,h a3,h a4,h a6) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DISC_MONOMORPHISM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "h12" o check (fun th -> is_forall(concl th) &&
     length(fst(strip_forall(concl th))) = 4)) THEN
   MP_TAC(ISPECL [`k:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                  `a3:A`; `a4:A`; `a6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
   MP_TAC(ISPECL [`k:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                  `a3:A`; `a4:A`; `a6:A`; `m:num`] EC_TORSION_MAP) THEN
   MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
     EC_GROUP_CURVE) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   DISCH_THEN(LABEL_TAC "inj" o CONJUNCT2) THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `!p i. ec_curve(k,a1,a2,a3,a4,a6) p
           ==> ec_map (h:A->A#num)
                 (group_pow (ec_group(k,a1,a2,a3,a4,a6)) p i) =
               group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                 (ec_map h p) i`
   (LABEL_TAC "pow") THENL
    [REPEAT STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o
       check (fun th -> match concl th with
                          Comb(Comb(Const("group_homomorphism",_),_),_) -> true
                        | _ -> false)) THEN
     DISCH_THEN(MP_TAC o SPECL [`p:(A#A)option`; `i:num`]) THEN
     ASM_REWRITE_TAC[IN];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `!p q. ec_curve(k,a1,a2,a3,a4,a6) p /\ ec_curve(k,a1,a2,a3,a4,a6) q
           ==> ec_map (h:A->A#num) (ec_add(k,a1,a2,a3,a4,a6) p q) =
               ec_add(l,h a1,h a2,h a3,h a4,h a6) (ec_map h p) (ec_map h q)`
   (LABEL_TAC "add") THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_ADD_MAP THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) (ec_map h x) /\
    ec_curve(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) (ec_map h y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC EC_CURVE_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `group_pow (ec_group(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6))
       (ec_map h x) m = NONE /\
     group_pow (ec_group(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6))
       (ec_map h y) m = NONE`
   STRIP_ASSUME_TAC THENL
    [USE_THEN "pow" (fun th ->
       MP_TAC(SPECL [`x:(A#A)option`; `m:num`] th) THEN
       MP_TAC(SPECL [`y:(A#A)option`; `m:num`] th)) THEN
     REWRITE_TAC[ASSUME `ec_curve(k:A ring,a1,a2,a3,a4,a6) x`;
                 ASSUME `ec_curve(k:A ring,a1,a2,a3,a4,a6) y`;
                 ASSUME `group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) x m =
                         NONE`;
                 ASSUME `group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) y m =
                         NONE`;
                 ec_map] THEN
     REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REWRITE_TAC[];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                 `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                 `m:num`; `ec_map (h:A->A#num) x`; `ec_map (h:A->A#num) y`]
    EC_WEIL_ORDER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
     STRIP_TAC THEN REMOVE_THEN "h12" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
     REMOVE_THEN "inj" MATCH_MP_TAC THEN
     ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_POW];
    DISCH_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN REMOVE_THEN "h12" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                  `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                  `IMAGE (h:A->A#num) (ring_carrier k)`;
                  `m:num`; `ec_map (h:A->A#num) x`; `ec_map (h:A->A#num) y`]
     EC_WEIL_SUBFIELD) THEN
   ANTS_TAC THENL
    [ASM_SIMP_TAC[FUN_IN_IMAGE] THEN CONJ_TAC THENL
      [MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
       EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF];
       ALL_TAC] THEN
     MAP_EVERY UNDISCH_TAC [`ec_curve(k:A ring,a1,a2,a3,a4,a6) x`;
                            `ec_curve(k:A ring,a1,a2,a3,a4,a6) y`] THEN
     MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`x:(A#A)option`; `y:(A#A)option`] THEN
     REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
                 option_DISTINCT; option_INJ; PAIR_EQ] THEN
     SMT_TAC[FUN_IN_IMAGE];
     REWRITE_TAC[IN_IMAGE] THEN
     DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
     ASM_SMT_TAC[RING_ORDER_MONOMORPHIC_IMAGE]]);;

let FINITE_FIELD_POW_CARD_1 = prove
 (`!(f:A ring) x.
        field f /\ FINITE(ring_carrier f) /\ x IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> ring_pow f x (CARD(ring_carrier f) - 1) = ring_1 f`,
  SIMP_TAC[FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1; FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_FINITE_FIELD_GROUP_WEIL = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ?m n. m divides n /\ m divides (CARD(ring_carrier f) - 1) /\
                  ec_group(f,a1,a2,a3,a4,a6) isomorphic_group
                  prod_group (integer_mod_group m) (integer_mod_group n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FINITE_FIELD_GROUP_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    ASM_SIMP_TAC[EC_CARD_FIBRES; PROD_GROUP; INTEGER_MOD_GROUP;
                 FINITE_CROSS_EQ] THEN
    REWRITE_TAC[REWRITE_RULE[INFINITE] int_INFINITE; DE_MORGAN_THM;
                GSYM MEMBER_NOT_EMPTY; IN_UNIV] THEN
    EXISTS_TAC `&0:int` THEN REWRITE_TAC[INTEGER_MOD_GROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:num) divides n` THEN ASM_CASES_TAC `m = 0` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `m:num`; `n:num`]
    ISOMORPHIC_PROD_INTEGER_MOD_BASIS) THEN
  ASM_REWRITE_TAC[IN] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` (X_CHOOSE_THEN `y:(A#A)option`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:num`; `x:(A#A)option`; `y:(A#A)option`]
    EC_FULL_TORSION_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `m:num`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`; `CARD(ring_carrier(f:A ring)) - 1`]
    RING_POW_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FINITE_FIELD_POW_CARD_1 THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[RING_0; RING_POW_ZERO] THEN
  MP_TAC(MATCH_MP FIELD_NONTRIVIAL (ASSUME `field(f:A ring)`)) THEN
  MESON_TAC[]);;

let EC_RATIONAL_TORSION_SUBGROUP = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 ?k. ~(k = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P k = NONE}
            subgroup_of ec_group(rational_field,a1,a2,a3,a4,a6) /\
            FINITE {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                        ?k. ~(k = 0) /\
                            group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                      P k = NONE}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; ec_nonsingular] THEN
  ABBREV_TAC `G = ec_group(rational_field,a1,a2,a3,a4,a6)` THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPEC `G:((real#real)option)group` SUBGROUP_OF_TORSION) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `P:(real#real)option` THEN
    ASM_CASES_TAC `P IN group_carrier(G:((real#real)option)group)` THEN
    ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THENL
     [ASM_SMT_TAC[IN]; ASM_SMT_TAC[IN]];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                     ec_canheight(rational_field,a1,a2,a3,a4,a6) P <= &0}` THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_CANHEIGHT_FINITE) THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_CANHEIGHT_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_LE_REFL]]);;

let EC_RATIONAL_TORSION_WEIL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?m n. m divides n /\ m divides 2 /\
                  subgroup_generated (ec_group(rational_field,a1,a2,a3,a4,a6))
                    {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                         ?k. ~(k = 0) /\
                             group_pow
                               (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P k = NONE}
                  isomorphic_group
                  prod_group (integer_mod_group m) (integer_mod_group n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_TORSION_STRUCTURE) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_TORSION_SUBGROUP) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  ABBREV_TAC
   `t = {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
             ?k. ~(k = 0) /\
                 group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                           P k = NONE}` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; PROD_GROUP;
                 INTEGER_MOD_GROUP; FINITE_CROSS_EQ] THEN
    REWRITE_TAC[REWRITE_RULE[INFINITE] int_INFINITE; DE_MORGAN_THM;
                GSYM MEMBER_NOT_EMPTY; IN_UNIV] THEN
    EXISTS_TAC `&0:int` THEN REWRITE_TAC[INTEGER_MOD_GROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:num) divides n` THEN ASM_CASES_TAC `m = 0` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (ec_group(rational_field,a1,a2,a3,a4,a6)) t`;
    `m:num`; `n:num`] ISOMORPHIC_PROD_INTEGER_MOD_BASIS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(real#real)option`
    (X_CHOOSE_THEN `y:(real#real)option` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,a1,a2,a3,a4,a6) x /\
    ec_curve(rational_field,a1,a2,a3,a4,a6) y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:(real#real)option) IN t` THEN
    UNDISCH_TAC `(y:(real#real)option) IN t` THEN
    EXPAND_TAC "t" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `m:num`; `x:(real#real)option`;
                 `y:(real#real)option`] EC_FULL_TORSION_ROOT) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `m:num`)) THEN
  MP_TAC(ISPECL [`rational_field`; `c:real`; `2`] RING_POW_EQ_1) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `c:real`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS;
                  RATIONAL_FIELD_CLAUSES; REAL_POW_EQ_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2 is nonzero in a field of characteristic other than 2.                   *)
(* ------------------------------------------------------------------------- *)

let FIELD_TWO_NZ = prove
 (`!f:A ring. field f /\ ~(ring_char f = 2) ==> ~(ring_of_num f 2 = ring_0 f)`,
  SIMP_TAC[RING_OF_NUM_EQ_0; RING_CHAR_DIVIDES_PRIME; PRIME_2]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecweil_iface;;
type_invention_error := ellport_ecweil_tie;;
