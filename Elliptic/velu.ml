(* ========================================================================= *)
(* Velu's formulas: the isogenous curve E/G of a finite subgroup G.          *)
(*                                                                           *)
(* Over an algebraically closed field, for a finite subgroup G of E (Kohel's *)
(* form of Velu's theorem for general Weierstrass equations, Washington      *)
(* 12.3):                                                                    *)
(* - X_G = x + sum over Q in G - {O} of (x o tau_Q - x(Q)), and Y_G likewise *)
(*   (ec_velu_x, ec_velu_y), are G-invariant and regular outside G, with     *)
(*   poles of orders 2 and 3 at the points of G (VELU_INVARIANT, VELU_ORD);  *)
(* - they satisfy the Weierstrass equation of the curve E/G (ec_velu E G),   *)
(*   which has the same a1, a2, a3, and a4 - 5 t, a6 - (a1^2 + 4 a2) t - 7 w *)
(*   for sums t, w over G - {O} of polynomials in the coordinates            *)
(*   (VELU_EQUATION);                                                        *)
(* - E/G is nonsingular (VELU_NONSINGULAR).                                  *)
(*                                                                           *)
(* Tools: the translates of x and y by an affine point (EC_FTRANS_AFFINE);   *)
(* Velu's identities for an orbit {Q, -Q} (VELU_ORBIT_X, VELU_ORBIT_Y,       *)
(* VELU_ORBIT_W); the orders at O of the orbit terms, by weighted degrees    *)
(* (VELU_ORBIT_ORD); a G-invariant function whose poles lie in G and are     *)
(* at most simple is constant, by Abel's theorem and the finiteness of       *)
(* E[#G] (VELU_SIMPLE_POLES_CONSTANT); a zero discriminant gives a singular  *)
(* point over an algebraically closed field (EC_DISC_ZERO_SINGULAR).         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecdivisor.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_velu_iface = !the_interface;;
let ellport_velu_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Velu's sums, the curve E/G and the functions X_G, Y_G.                    *)
(* ------------------------------------------------------------------------- *)

(* Type abbreviation for elements of the function field, removed at the end *)
(* of the file.                                                              *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* The coordinates of an affine point, and the quantities g^x_Q and g^y_Q  *)
(* of a point Q = (x,y) of E.                                               *)

let ec_coords = define
 `ec_coords (SOME(p:A#A)) = p`;;

let ec_vgx = define
 `ec_vgx(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A,y:A) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x)) a4))
         (ring_mul f a1 y)`;;

let ec_vgy = define
 `ec_vgy(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A,y:A) =
        ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) y)
                               (ring_add f (ring_mul f a1 x) a3))`;;

(* Velu's sums t and w over G - {O}; for Q and -Q together they give      *)
(* Velu's t_Q and u_Q + x_Q t_Q, so no choice of representatives is       *)
(* needed.                                                                  *)

let ec_velu_t = define
 `ec_velu_t(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_sum f (g DELETE NONE)
                 (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q))`;;

let ec_velu_w = define
 `ec_velu_w(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_sum f (g DELETE NONE)
         (\q. ring_sub f
               (ring_mul f (FST(ec_coords q))
                           (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
               (ring_mul f (SND(ec_coords q))
                           (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q))))`;;

(* The isogenous curve E/G: a1, a2, a3 unchanged, a4 - 5 t and            *)
(* a6 - (a1^2 + 4 a2) t - 7 w.                                             *)

let ec_velu_a4 = define
 `ec_velu_a4(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_sub f a4
         (ring_mul f (ring_of_num f 5) (ec_velu_t(f,a1,a2,a3,a4,a6) g))`;;

let ec_velu_a6 = define
 `ec_velu_a6(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_sub f a6
         (ring_add f
           (ring_mul f
             (ring_add f (ring_pow f a1 2) (ring_mul f (ring_of_num f 4) a2))
             (ec_velu_t(f,a1,a2,a3,a4,a6) g))
           (ring_mul f (ring_of_num f 7) (ec_velu_w(f,a1,a2,a3,a4,a6) g)))`;;

let ec_velu = define
 `ec_velu(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        (f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
         ec_velu_a6(f,a1,a2,a3,a4,a6) g)`;;

(* The functions X_G = x + sum over Q in G - {O} of (x o tau_Q - x(Q)) and *)
(* Y_G likewise, in the function field of E.                               *)

let ec_velu_x = define
 `ec_velu_x(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
         (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
           (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_ftrans(f,a1,a2,a3,a4,a6) q
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)
                     (poly_const f (FST(ec_coords q))))))`;;

let ec_velu_y = define
 `ec_velu_y(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
         (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
           (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_ftrans(f,a1,a2,a3,a4,a6) q
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)
                     (poly_const f (SND(ec_coords q))))))`;;

(* ------------------------------------------------------------------------- *)
(* Translates of x and y, and Velu's identities for an orbit {Q, -Q}.        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The translate of the generic point by an affine point (x,y): the chord    *)
(* case of ec_add over the function field, since X is not a constant.       *)
(* ------------------------------------------------------------------------- *)

let EC_FTRANS_AFFINE = prove
 (`!f a1 a2 a3 a4 a6:A x y X Y l.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        X = ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) /\
        Y = ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) /\
        l = ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y)) Y)
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) X)
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x,y)) X =
            ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) l 2)
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) l))
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a2))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) X
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)))) /\
            ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x,y)) Y =
            ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) l
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)))
                   (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x,y)) X))
                 (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) Y
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) l X))))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x:A,y:A)`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    ECFTRANS_X_NONCONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_generic; ec_fconst; ec_map; ec_fcurve] THEN
  ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the orbit {Q, -Q}, and the orbit value of w.                   *)
(* ------------------------------------------------------------------------- *)

let VTR_RING_SUM_PAIR = prove
 (`!r (g:K->A) a b.
        g a IN ring_carrier r /\ g b IN ring_carrier r
        ==> ring_sum r {a,b} g =
            if a = b then g a else ring_add r (g a) (g b)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[INSERT_INSERT; RING_SUM_SING];
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; RING_SUM_SING]]);;

let VTR_VG_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_vgx(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f /\
            ec_vgy(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_vgx; ec_vgy] THEN RING_CARRIER_TAC);;

let VELU_ORBIT_W = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
             (\q. ring_sub f
                   (ring_mul f (FST(ec_coords q))
                               (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
                   (ring_mul f (SND(ec_coords q))
                               (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)))) =
            ring_add f (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2)
             (ring_mul f x
               (ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                  (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[ec_neg] THEN
  ABBREV_TAC `y' = ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x)
                                                         (a3:A)))` THEN
  SUBGOAL_THEN `(y':A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VTR_VG_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y':A`] VTR_VG_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VTR_RING_SUM_PAIR; ec_coords; RING_SUB; RING_MUL] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ec_vgx; ec_vgy] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The chord through the generic point (X,Y) and an affine point (x,y), and  *)
(* Velu's orbit identities in an arbitrary field, solved for the inverse v   *)
(* of X - x so that each identity is one RING_TAC modulo (X - x) v = 1.     *)
(* ------------------------------------------------------------------------- *)

let VTR_CHORD_LEMMA = prove
 (`!f a1 a2 a3 a4 a6 x y X Y l X1 Y1:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(X,Y)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(X = x) /\
        l = ring_div f (ring_sub f y Y) (ring_sub f x X) /\
        X1 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f X x)) /\
        Y1 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) X1)
                                      (ring_sub f Y (ring_mul f l X)))) a3
        ==> l IN ring_carrier f /\ X1 IN ring_carrier f /\
            Y1 IN ring_carrier f /\
            ring_mul f l (ring_sub f X x) = ring_sub f Y y /\
            ring_mul f (ring_sub f X1 x) (ring_sub f X x) =
            ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                       (ring_mul f l (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))) /\
            ring_sub f Y1 y =
            ring_sub f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))
                       (ring_mul f (ring_add f l a1) (ring_sub f X1 x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_mul f (ring_div f (ring_sub f y Y) (ring_sub f x X))
               (ring_sub f X x) = ring_sub f Y (y:A)`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    FIELD_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ec_vgx; ec_vgy] THEN FIELD_TAC;
    REWRITE_TAC[ec_vgy] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) = `ring_mul:A ring->A->A->A`)) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    SUBGOAL_THEN
     `ring_div f (ring_sub f y Y) (ring_sub f x X) IN ring_carrier (f:A ring)`
    MP_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    SPEC_TAC(`ring_div f (ring_sub f y Y) (ring_sub f x (X:A))`,`l:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC]);;

let VTR_DIV_POW = prove
 (`!r d v:A.
        d IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r d v = ring_1 r
        ==> !a n. ring_div r a (ring_pow r d n) =
                  ring_mul r a (ring_pow r v n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW] THEN
  SUBGOAL_THEN `ring_inv r d = (v:A)` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

let VTR_CHORD = prove
 (`!f a1 a2 a3 a4 a6 x y X Y v l X1 Y1:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(X,Y)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        v IN ring_carrier f /\ ring_mul f (ring_sub f X x) v = ring_1 f /\
        l = ring_div f (ring_sub f y Y) (ring_sub f x X) /\
        X1 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f X x)) /\
        Y1 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) X1)
                                      (ring_sub f Y (ring_mul f l X)))) a3
        ==> l = ring_mul f (ring_sub f Y y) v /\
            X1 = ring_add f x
                  (ring_mul f
                    (ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                      (ring_mul f l (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))) v) /\
            Y1 = ring_add f y
                  (ring_sub f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))
                    (ring_mul f (ring_add f l a1) (ring_sub f X1 x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f /\
    (X:A) IN ring_carrier f /\ (Y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `~(X:A = x)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul f (ring_sub f x x) v = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VTR_VG_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `X:A`; `Y:A`; `l:A`; `X1:A`; `Y1:A`]
                VTR_CHORD_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ring_mul f (ring_sub f X x) v = ring_1 (f:A ring)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let VTR_ORBIT_2 = prove
 (`!f a1 a2 a3 a4 a6 x y y' X Y D l l' X1 Y1 X2 Y2 t u w:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(X,Y)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(X = x) /\
        D = ring_sub f X x /\
        y' = ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)) /\
        l = ring_div f (ring_sub f y Y) (ring_sub f x X) /\
        l' = ring_div f (ring_sub f y' Y) (ring_sub f x X) /\
        X1 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f X x)) /\
        Y1 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) X1)
                                      (ring_sub f Y (ring_mul f l X)))) a3 /\
        X2 = ring_sub f (ring_add f (ring_pow f l' 2) (ring_mul f a1 l'))
                        (ring_add f a2 (ring_add f X x)) /\
        Y2 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l' a1) X2)
                                      (ring_sub f Y (ring_mul f l' X)))) a3 /\
        t = ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                       (ec_vgx(f,a1,a2,a3,a4,a6) (x,y')) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2 /\
        w = ring_sub f (ring_mul f a1 u)
             (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                         (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))
        ==> ring_add f (ring_sub f X1 x) (ring_sub f X2 x) =
            ring_div f (ring_add f (ring_mul f t D) u) (ring_pow f D 2) /\
            ring_add f (ring_sub f Y1 y) (ring_sub f Y2 y') =
            ring_neg f
             (ring_div f
               (ring_add f
                 (ring_mul f u
                   (ring_add f (ring_mul f (ring_of_num f 2) Y)
                     (ring_add f (ring_mul f a1 X) a3)))
                 (ring_add f
                   (ring_mul f
                     (ring_mul f t
                       (ring_add f (ring_mul f a1 D) (ring_sub f Y y)))
                     D)
                   (ring_mul f w D)))
               (ring_pow f D 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check ((=) `y':A` o lhs o concl)) THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f /\
    (X:A) IN ring_carrier f /\ (Y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y'))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `y':A` o rhs o concl)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[ec_neg];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v:A. v IN ring_carrier f /\ ring_mul f (ring_sub f X x) v = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv f (ring_sub f X (x:A))` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `X:A`; `Y:A`; `v:A`; `l:A`; `X1:A`; `Y1:A`]
                VTR_CHORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(K ALL_TAC o check ((=) v o lhs o concl)))
   [`l:A`; `X1:A`; `Y1:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y':A`; `X:A`; `Y:A`; `v:A`; `l':A`; `X2:A`; `Y2:A`]
                VTR_CHORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(K ALL_TAC o check ((=) v o lhs o concl)))
   [`l':A`; `X2:A`; `Y2:A`] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f X (x:A)`; `v:A`] VTR_DIV_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  UNDISCH_TAC `ring_mul f (ring_sub f X x) v = ring_1 (f:A ring)` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check ((=) `y':A` o rhs o concl)) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[ec_vgx; ec_vgy] THEN DISCH_TAC THEN CONJ_TAC THEN RING_TAC);;

let VTR_ORBIT_1 = prove
 (`!f a1 a2 a3 a4 a6 x y X Y D l X1 Y1 t u w:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(X,Y)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(X = x) /\
        ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)) = y /\
        D = ring_sub f X x /\
        l = ring_div f (ring_sub f y Y) (ring_sub f x X) /\
        X1 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f X x)) /\
        Y1 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) X1)
                                      (ring_sub f Y (ring_mul f l X)))) a3 /\
        t = ec_vgx(f,a1,a2,a3,a4,a6) (x,y) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2 /\
        w = ring_sub f (ring_mul f a1 u)
             (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                         (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))
        ==> ring_sub f X1 x =
            ring_div f (ring_add f (ring_mul f t D) u) (ring_pow f D 2) /\
            ring_sub f Y1 y =
            ring_neg f
             (ring_div f
               (ring_add f
                 (ring_mul f u
                   (ring_add f (ring_mul f (ring_of_num f 2) Y)
                     (ring_add f (ring_mul f a1 X) a3)))
                 (ring_add f
                   (ring_mul f
                     (ring_mul f t
                       (ring_add f (ring_mul f a1 D) (ring_sub f Y y)))
                     D)
                   (ring_mul f w D)))
               (ring_pow f D 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f /\
    (X:A) IN ring_carrier f /\ (Y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?v:A. v IN ring_carrier f /\ ring_mul f (ring_sub f X x) v = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv f (ring_sub f X (x:A))` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `X:A`; `Y:A`; `v:A`; `l:A`; `X1:A`; `Y1:A`]
                VTR_CHORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(K ALL_TAC o check ((=) v o lhs o concl)))
   [`l:A`; `X1:A`; `Y1:A`] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f X (x:A)`; `v:A`] VTR_DIV_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `a3 = ring_neg f (ring_add f y (ring_add f y (ring_mul f a1 (x:A))))`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `y:A`)) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul f (ring_sub f X x) v = ring_1 (f:A ring)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[ec_vgx; ec_vgy] THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Transfer to any field k receiving a homomorphism h, with translations tr  *)
(* given by the chord formulas; the orbit {Q, -Q} has one or two points.     *)
(* ------------------------------------------------------------------------- *)

let VTR_HOM_VG = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_homomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> h(ec_vgx(f,a1,a2,a3,a4,a6) (x,y)) =
            ec_vgx(k,h a1,h a2,h a3,h a4,h a6) (h x,h y) /\
            h(ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) =
            ec_vgy(k,h a1,h a2,h a3,h a4,h a6) (h x,h y) /\
            h(ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))) =
            ring_neg k (ring_add k (h y) (ring_add k (ring_mul k (h a1) (h x))
                                                     (h a3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_vgx; ec_vgy] THEN
  REPEAT CONJ_TAC THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let VTR_ORBIT_HOM = prove
 (`!f a1 a2 a3 a4 a6:A x y (k:B ring) h tr X Y D t u.
        field f /\ field k /\ ring_homomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ec_curve(k,h a1,h a2,h a3,h a4,h a6) (SOME(X,Y)) /\
        ~(X = h x) /\
        (!x0 y0.
           ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
           ==> tr (SOME(x0,y0)) X =
               ring_sub k
                (ring_add k
                  (ring_pow k
                    (ring_div k (ring_sub k (h y0) Y) (ring_sub k (h x0) X))
                    2)
                  (ring_mul k (h a1)
                    (ring_div k (ring_sub k (h y0) Y) (ring_sub k (h x0) X))))
                (ring_add k (h a2) (ring_add k X (h x0))) /\
               tr (SOME(x0,y0)) Y =
               ring_sub k
                (ring_neg k
                  (ring_add k
                    (ring_mul k
                      (ring_add k
                        (ring_div k (ring_sub k (h y0) Y)
                                    (ring_sub k (h x0) X))
                        (h a1))
                      (tr (SOME(x0,y0)) X))
                    (ring_sub k Y
                      (ring_mul k
                        (ring_div k (ring_sub k (h y0) Y)
                                    (ring_sub k (h x0) X))
                        X))))
                (h a3)) /\
        D = ring_sub k X (h x) /\
        t = ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2
        ==> ring_sum k {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ring_sub k (tr q X) (h (FST(ec_coords q)))) =
            ring_div k (ring_add k (ring_mul k (h t) D) (h u))
                       (ring_pow k D 2) /\
            ring_sum k {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ring_sub k (tr q Y) (h (SND(ec_coords q)))) =
            ring_neg k
             (ring_div k
               (ring_add k
                 (ring_mul k (h u)
                   (ring_add k (ring_mul k (ring_of_num k 2) Y)
                     (ring_add k (ring_mul k (h a1) X) (h a3))))
                 (ring_add k
                   (ring_mul k
                     (ring_mul k (h t)
                       (ring_add k (ring_mul k (h a1) D) (ring_sub k Y (h y))))
                     D)
                   (ring_mul k
                     (h (ring_sub f (ring_mul f a1 u)
                          (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                                      (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))))
                     D)))
               (ring_pow k D 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v ->
    FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) v o lhs o concl)))
   [`D:B`; `t:A`; `u:A`] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `(X:B) IN ring_carrier k /\ (Y:B) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
  ASM_REWRITE_TAC[ec_neg] THEN DISCH_TAC THEN
  ABBREV_TAC `y' = ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x)
                                                         (a3:A)))` THEN
  SUBGOAL_THEN `(y':A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VTR_VG_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y':A`] VTR_VG_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y:A`] VTR_HOM_VG) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y':A`] VTR_HOM_VG) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier f ==> (h:A->B) z IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
    MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l th))
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_NEG]) o
    check (fun th -> is_comb(concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "ring_homomorphism")) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\
    h a6 IN ring_carrier k /\ h x IN ring_carrier k /\
    h y IN ring_carrier k /\ h y' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPECL [`x:A`; `y':A`] th) THEN
                           MP_TAC(SPECL [`x:A`; `y:A`] th)) o
    check (fun th -> is_forall(concl th) &&
                     free_in `tr:(A#A)option->B->B` (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN
   `(tr:(A#A)option->B->B) (SOME(x,y)) X IN ring_carrier k /\
    tr (SOME(x,y)) Y IN ring_carrier k /\
    tr (SOME(x,y')) X IN ring_carrier k /\
    tr (SOME(x,y')) Y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    SIMP_TAC([VTR_RING_SUM_PAIR; ec_coords; RING_SUB] @
             filter (fun th -> can (term_match [] `(z:C) IN ring_carrier r`)
                                   (concl th)) (map snd asl))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> concl th = `y:A = y'`)) THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(h:A->B) y`)) THEN
    MP_TAC(ISPECL
     [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
      `(h:A->B) a4`; `(h:A->B) a6`; `(h:A->B) x`; `(h:A->B) y`;
      `X:B`; `Y:B`; `ring_sub k (X:B) ((h:A->B) x)`;
      `ring_div k (ring_sub k ((h:A->B) y) (Y:B)) (ring_sub k (h x) (X:B))`;
      `(tr:(A#A)option->B->B) (SOME(x,y)) X`;
      `(tr:(A#A)option->B->B) (SOME(x,y)) Y`;
      `(h:A->B) (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))`;
      `(h:A->B) (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2)`;
      `(h:A->B) (ring_sub f
         (ring_mul f a1 (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2))
         (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                     (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))))`]
     VTR_ORBIT_1) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_ADD];
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
      `(h:A->B) a4`; `(h:A->B) a6`; `(h:A->B) x`; `(h:A->B) y`;
      `(h:A->B) y'`; `X:B`; `Y:B`; `ring_sub k (X:B) ((h:A->B) x)`;
      `ring_div k (ring_sub k ((h:A->B) y) (Y:B)) (ring_sub k (h x) (X:B))`;
      `ring_div k (ring_sub k ((h:A->B) y') (Y:B)) (ring_sub k (h x) (X:B))`;
      `(tr:(A#A)option->B->B) (SOME(x,y)) X`;
      `(tr:(A#A)option->B->B) (SOME(x,y)) Y`;
      `(tr:(A#A)option->B->B) (SOME(x,y')) X`;
      `(tr:(A#A)option->B->B) (SOME(x,y')) Y`;
      `(h:A->B) (ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                            (ec_vgx(f,a1,a2,a3,a4,a6) (x,y')))`;
      `(h:A->B) (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2)`;
      `(h:A->B) (ring_sub f
         (ring_mul f a1 (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2))
         (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                     (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))))`]
     VTR_ORBIT_2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_ADD];
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The function field: k = ec_ffield E, h the constants, tr = ec_ftrans E.   *)
(* ------------------------------------------------------------------------- *)

let VTR_ORBIT_FFIELD = prove
 (`!f a1 a2 a3 a4 a6:A x y X D t u.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        X = ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) /\
        D = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) /\
        t = ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2
        ==> (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
              {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q X)
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (FST(ec_coords q))))) =
            ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) D)
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)))
             (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) D 2)) /\
            (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
              {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (SND(ec_coords q))))) =
            ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                     (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) X)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))
                 (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) D)
                         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y)))))
                     D)
                   (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                       (poly_const f
                         (ring_sub f (ring_mul f a1 u)
                           (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                                       (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))))))
                     D)))
               (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) D 3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    ECFTRANS_X_NONCONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`;
    `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\z. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f z)`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
    `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))`;
    `t:A`; `u:A`] VTR_ORBIT_HOM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC EC_FTRANS_AFFINE THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let VELU_ORBIT_X = prove
 (`!f a1 a2 a3 a4 a6:A x y X D t u.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        X = ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) /\
        D = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) /\
        t = ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2
        ==> ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
              {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q X)
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (FST(ec_coords q))))) =
            ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) D)
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)))
             (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) D 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP VTR_ORBIT_FFIELD));;

let VELU_ORBIT_Y = prove
 (`!f a1 a2 a3 a4 a6:A x y X Y D t u.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        X = ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) /\
        Y = ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) /\
        D = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) /\
        t = ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2
        ==> ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
              {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q Y)
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (SND(ec_coords q))))) =
            ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2) Y)
                     (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) X)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))
                 (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) D)
                         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) Y
                            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y)))))
                     D)
                   (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                       (poly_const f
                         (ring_sub f (ring_mul f a1 u)
                           (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                                       (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))))))
                     D)))
               (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) D 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`)) THEN
  MP_TAC(SPEC_ALL VTR_ORBIT_FFIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* G-invariance and orders of X_G and Y_G.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Subgroups of E(k): closure, cancellation and cosets.                      *)
(* ------------------------------------------------------------------------- *)

let VIN_SUBGROUP_LEMMA = prove
 (`!G (g:A->bool).
        g subgroup_of G
        ==> (!p r. p IN group_carrier G /\ r IN g /\ group_mul G p r IN g
                   ==> p IN g) /\
            (!q r. q IN g /\ r IN g
                   ==> group_mul G q (group_mul G (group_inv G q) r) = r /\
                       group_mul G (group_inv G q) (group_mul G q r) = r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(r:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `p:A = group_mul G (group_mul G p r) (group_inv G r)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    SUBGOAL_THEN `(q:A) IN group_carrier G /\ (r:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LINV;
                 GROUP_MUL_LID]]);;

let VIN_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6)
        ==> NONE IN g /\
            (!p. p IN g ==> ec_curve(f,a1,a2,a3,a4,a6) p) /\
            (!p. p IN g ==> ec_neg(f,a1,a2,a3,a4,a6) p IN g) /\
            (!p q. p IN g /\ q IN g ==> ec_add(f,a1,a2,a3,a4,a6) p q IN g) /\
            (!p r. ec_curve(f,a1,a2,a3,a4,a6) p /\ r IN g /\
                   ec_add(f,a1,a2,a3,a4,a6) p r IN g
                   ==> p IN g) /\
            (!q r. q IN g /\ r IN g
                   ==> ec_add(f,a1,a2,a3,a4,a6) q
                         (ec_add(f,a1,a2,a3,a4,a6)
                           (ec_neg(f,a1,a2,a3,a4,a6) q) r) = r /\
                       ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) q)
                         (ec_add(f,a1,a2,a3,a4,a6) q r) = r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(f,a1,a2,a3,a4,a6) /\
    group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE /\
    group_inv(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_neg(f,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_add(f,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VIN_SUBGROUP_LEMMA) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  ASM_REWRITE_TAC[SUBSET] THEN REWRITE_TAC[IN] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Translations: ring homomorphisms of the function field fixing constants.  *)
(* ------------------------------------------------------------------------- *)

let VIN_FTRANS = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_ftrans(f,a1,a2,a3,a4,a6) q) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> (ec_ftrans(f,a1,a2,a3,a4,a6) q z =
                      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) <=>
                      z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))) /\
            (!c. c IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ec_ftrans(f,a1,a2,a3,a4,a6) q
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            (!z c. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                   c IN ring_carrier f
                   ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_ftrans(f,a1,a2,a3,a4,a6) q z)
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                       ec_ftrans(f,a1,a2,a3,a4,a6) q
                         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th])]);;

(* ------------------------------------------------------------------------- *)
(* Invariance: z + sum over g - {O} of (z o tau_r - c(r)) is fixed by tau_q  *)
(* for q in g, for any z and constants c(r).                                 *)
(* ------------------------------------------------------------------------- *)

let VIN_RING_SUM_SPLIT = prove
 (`!r s a (h:K->A) w x.
        FINITE s /\ a IN s /\ h a = x /\
        (!i. i IN s ==> h i IN ring_carrier r) /\
        (!i. i IN s /\ ~(i = a) ==> w i IN ring_carrier r)
        ==> ring_add r x (ring_sum r (s DELETE a)
                           (\i. ring_sub r (h i) (w i))) =
            ring_sub r (ring_sum r s h) (ring_sum r (s DELETE a) w)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_SUM_SUB; FINITE_DELETE; IN_DELETE] THEN
  MP_TAC(ISPECL [`r:A ring`; `h:K->A`; `s:K->bool`; `a:K`]
    RING_SUM_DELETE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(h:K->A) a IN ring_carrier r` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `h:K->A`] RING_SUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s DELETE (a:K)`; `w:K->A`] RING_SUM) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC);;

let VIN_INVARIANT_GEN = prove
 (`!f a1 a2 a3 a4 a6:A g q z c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ q IN g /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!r. r IN g /\ ~(r = NONE) ==> c r IN ring_carrier f)
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
               (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
                 (\r. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_ftrans(f,a1,a2,a3,a4,a6) r z)
                        (ec_fpoly(f,a1,a2,a3,a4,a6)
                          (poly_const f (c r)))))) =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
                 (\r. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_ftrans(f,a1,a2,a3,a4,a6) r z)
                        (ec_fpoly(f,a1,a2,a3,a4,a6)
                          (poly_const f (c r)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!r. r IN g
        ==> ring_homomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_ftrans(f,a1,a2,a3,a4,a6) r) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) r z IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!c. c IN ring_carrier f
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) r
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:(A#A)option`] VIN_FTRANS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->bool`;
    `NONE:(A#A)option`;
    `\r. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) r z`;
    `\r. ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
           (poly_const f ((c:(A#A)option->A) r))`;
    `z:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`]
   VIN_RING_SUM_SPLIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[EC_FTRANS_NONE; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; RING_SUM]) THEN
  BINOP_TAC THENL
   [FIRST_ASSUM(MP_TAC o ISPECL
     [`\r. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) r z`;
      `g:(A#A)option->bool`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC
     [`\r. ec_add(f:A ring,a1,a2,a3,a4,a6) q r`;
      `\r. ec_add(f:A ring,a1,a2,a3,a4,a6)
             (ec_neg(f,a1,a2,a3,a4,a6) q) r`] THEN
    ASM_SIMP_TAC[EC_FTRANS_ADD];
    FIRST_ASSUM(MP_TAC o ISPECL
     [`\r. ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
             (poly_const f ((c:(A#A)option->A) r))`;
      `g DELETE (NONE:(A#A)option)`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM; IN_DELETE]]);;

let VIN_COORDS = prove
 (`!f a1 a2 a3 a4 a6:A p.
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
        ==> p = SOME(FST(ec_coords p),SND(ec_coords p)) /\
            FST(ec_coords p) IN ring_carrier f /\
            SND(ec_coords p) IN ring_carrier f`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_coords; ec_curve] THEN
  SIMP_TAC[]);;

let VELU_INVARIANT = prove
 (`!f a1 a2 a3 a4 a6:A g q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ q IN g
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) q (ec_velu_x(f,a1,a2,a3,a4,a6) g) =
            ec_velu_x(f,a1,a2,a3,a4,a6) g /\
            ec_ftrans(f,a1,a2,a3,a4,a6) q (ec_velu_y(f,a1,a2,a3,a4,a6) g) =
            ec_velu_y(f,a1,a2,a3,a4,a6) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. r IN g /\ ~(r = NONE)
        ==> FST(ec_coords r) IN ring_carrier f /\
            SND(ec_coords r) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:(A#A)option`] VIN_COORDS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_X(f:A ring)`] EC_FEMBED_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_Y(f:A ring)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_velu_x; ec_velu_y] THENL
   [MP_TAC(ISPECL
     [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `g:(A#A)option->bool`; `q:(A#A)option`;
      `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
      `\r:(A#A)option. FST(ec_coords r):A`] VIN_INVARIANT_GEN);
    MP_TAC(ISPECL
     [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `g:(A#A)option->bool`; `q:(A#A)option`;
      `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
      `\r:(A#A)option. SND(ec_coords r):A`] VIN_INVARIANT_GEN)] THEN
  REWRITE_TAC[] THEN ANTS_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orders: x and y are nonzero, lower bounds for orders are preserved by     *)
(* sums, and a term of larger order does not change the order.               *)
(* ------------------------------------------------------------------------- *)

let VIN_XY = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_X f IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            ~(ec_X f = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
            ec_Y f IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            ~(ec_Y f = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WDEG_0_1) THEN
  MP_TAC(ISPEC `f:A ring` EC_WDEG_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ec_X f = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))) /\
    ~(ec_Y f = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `ec_wdeg (f:A ring)`) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_X(f:A ring)`] EC_FEMBED_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_Y(f:A ring)`] EC_FEMBED_NONZERO) THEN
  ASM_SIMP_TAC[]);;

let VIN_FORD_GE_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p m z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            m <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO] THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z w =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `z:((((1->num)->A)#((1->num)->A))#
                   (((1->num)->A)#((1->num)->A))->bool)`;
                 `w:((((1->num)->A)#((1->num)->A))#
                   (((1->num)->A)#((1->num)->A))->bool)`] EC_FORD_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`m <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p z`;
    `m <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p w`] THEN
  INT_ARITH_TAC);;

let VIN_FORD_SUM_GE = prove
 (`!f a1 a2 a3 a4 a6:A p m (s:K->bool) w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        (!i. i IN s
             ==> (w i = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                  m <= ec_ford(f,a1,a2,a3,a4,a6) p (w i)))
        ==> ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s w =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            m <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\x. x = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p x`;
    `w:K->((((1->num)->A)#((1->num)->A))#
           (((1->num)->A)#((1->num)->A))->bool)`;
    `s:K->bool`] RING_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VIN_FORD_GE_ADD THEN
  ASM_REWRITE_TAC[]);;

let VIN_FORD_ADD_DOM = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         ec_ford(f,a1,a2,a3,a4,a6) p z < ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
            ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_FORD_ADD_LT THEN ASM_REWRITE_TAC[]);;

let VIN_ORD_DOM_SUM = prove
 (`!f a1 a2 a3 a4 a6:A p (s:K->bool) w z m n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) p z = m /\ m < n /\
        (!i. i IN s
             ==> (w i = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                  n <= ec_ford(f,a1,a2,a3,a4,a6) p (w i)))
        ==> ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
               (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s w) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
                (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s w)) = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `n:int`; `s:K->bool`;
                 `w:K->((((1->num)->A)#((1->num)->A))#
                        (((1->num)->A)#((1->num)->A))->bool)`]
    VIN_FORD_SUM_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `z:((((1->num)->A)#((1->num)->A))#
                     (((1->num)->A)#((1->num)->A))->bool)`;
                 `ring_sum (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) s
                    (w:K->((((1->num)->A)#((1->num)->A))#
                           (((1->num)->A)#((1->num)->A))->bool))`]
    VIN_FORD_ADD_DOM) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `m:int < n` THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let VIN_ORD_GE_SUM = prove
 (`!f a1 a2 a3 a4 a6:A p (s:K->bool) w z m.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (!i. i IN s
             ==> (w i = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                  m <= ec_ford(f,a1,a2,a3,a4,a6) p (w i)))
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s w) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            m <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
                     (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC VIN_FORD_GE_ADD THEN ASM_REWRITE_TAC[RING_SUM] THEN
  MATCH_MP_TAC VIN_FORD_SUM_GE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The terms x o tau_r - x(r) and y o tau_r - y(r): positive order at O, and *)
(* regular at p when p + r is affine.                                        *)
(* ------------------------------------------------------------------------- *)

let VIN_TERM_NONE = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0)) =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                    (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0)))) /\
            (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0)) =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                    (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_ftrans(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve] o check
   (fun th -> rator(concl th) = `ec_curve(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`] VIN_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  ASM_SIMP_TAC[EC_FORD_TRANS; RING_SUB; CONJUNCT1 ec_curve;
               CONJUNCT1 ec_add] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] EC_FORD_XMINUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] EC_FORD_YMINUS) THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[INT_ARITH `!x:int. &0 < x ==> &1 <= x`]]);;

let VIN_TERM_REGULAR = prove
 (`!f a1 a2 a3 a4 a6:A p r u c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r /\
        ~(ec_add(f,a1,a2,a3,a4,a6) p r = NONE) /\
        u IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        c IN ring_carrier f
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_ftrans(f,a1,a2,a3,a4,a6) r (ec_fembed(f,a1,a2,a3,a4,a6) u))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) r
                        (ec_fembed(f,a1,a2,a3,a4,a6) u))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`] VIN_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th ->
      rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  SUBGOAL_THEN
   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) u IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[EC_FPOLY_CONST] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
  SUBGOAL_THEN
   `ring_sub (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) u (ec_const f c)
    IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
  MP_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SPEC_TAC(`ring_sub (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) u
                     (ec_const f c)`,
           `v:((1->num)->A)#((1->num)->A)`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `v = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_0];
    DISJ2_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_CURVE_ADD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `r:(A#A)option`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) v`] EC_FORD_TRANS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EC_FORD_EMBED_POS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orders of X_G and Y_G: -2 and -3 on g (at O by the strict ultrametric     *)
(* inequality, elsewhere on g by invariance), regular outside g.             *)
(* ------------------------------------------------------------------------- *)

let VIN_VELU_NONE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ec_velu_x(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_velu_y(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_velu_x(f,a1,a2,a3,a4,a6) g =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ~(ec_velu_y(f,a1,a2,a3,a4,a6) g =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_velu_x(f,a1,a2,a3,a4,a6) g) =
            --(&2) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_velu_y(f,a1,a2,a3,a4,a6) g) =
            --(&3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_x; ec_velu_y] THEN ASM_SIMP_TAC[RING_ADD; RING_SUM];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(~(ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g =
       ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
     ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_velu_x(f,a1,a2,a3,a4,a6) g) =
     --(&2)) /\
    (~(ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g =
       ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
     ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_velu_y(f,a1,a2,a3,a4,a6) g) =
     --(&3))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FORD_GENERIC_NONE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ec_velu_x; ec_velu_y] THEN
    CONJ_TAC THEN MATCH_MP_TAC VIN_ORD_DOM_SUM THEN
    EXISTS_TAC `&1:int` THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN_DELETE;
                option_DISTINCT; ec_coords] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] VIN_TERM_NONE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let VELU_ORD = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_velu_x(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_velu_y(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (p IN g
             ==> ec_ford(f,a1,a2,a3,a4,a6) p (ec_velu_x(f,a1,a2,a3,a4,a6) g) =
                 --(&2) /\
                 ec_ford(f,a1,a2,a3,a4,a6) p (ec_velu_y(f,a1,a2,a3,a4,a6) g) =
                 --(&3)) /\
            (~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                         (ec_velu_x(f,a1,a2,a3,a4,a6) g) /\
                 &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                         (ec_velu_y(f,a1,a2,a3,a4,a6) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `p:(A#A)option`;
                   `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`] EC_FORD_TRANS) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `p:(A#A)option`;
                   `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`] EC_FORD_TRANS) THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(p:(A#A)option = NONE)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN g ==> ~(ec_add(f:A ring,a1,a2,a3,a4,a6) p r = NONE)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g =
     ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
     &0 <= ec_ford(f,a1,a2,a3,a4,a6) p (ec_velu_x(f,a1,a2,a3,a4,a6) g)) /\
    (ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g =
     ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
     &0 <= ec_ford(f,a1,a2,a3,a4,a6) p (ec_velu_y(f,a1,a2,a3,a4,a6) g))`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[ec_velu_x; ec_velu_y] THEN
  CONJ_TAC THEN MATCH_MP_TAC VIN_ORD_GE_SUM THEN
  ASM_SIMP_TAC[EC_FORD_EMBED_POS] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN_DELETE;
              option_DISTINCT; ec_coords] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))`
   ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
  MATCH_MP_TAC VIN_TERM_REGULAR THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trivial group gives back E, x and y.                                  *)
(* ------------------------------------------------------------------------- *)

let VELU_TRIVIAL = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_velu(f,a1,a2,a3,a4,a6) {NONE} = (f,a1,a2,a3,a4,a6) /\
            ec_velu_x(f,a1,a2,a3,a4,a6) {NONE} =
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) /\
            ec_velu_y(f,a1,a2,a3,a4,a6) {NONE} =
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu; ec_velu_a4; ec_velu_a6; ec_velu_t; ec_velu_w;
              ec_velu_x; ec_velu_y; PAIR_EQ; RING_SUM_CLAUSES;
              SET_RULE `{a:B} DELETE a = {}`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_X(f:A ring)`] EC_FEMBED_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_Y(f:A ring)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Orders at O of the orbit terms.                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The linear Velu term times (x - x0)^3, reduced modulo the curve equation *)
(* to c0 + c1 D + c2 D^2 + d1 D y with D = x - x0 (identities in any ring). *)
(* ------------------------------------------------------------------------- *)

let VOR_GQ_SPLIT = prove
 (`!r a1 a2 a3 a4 x t u X Y D A B:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ x IN ring_carrier r /\
        t IN ring_carrier r /\ u IN ring_carrier r /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\ D IN ring_carrier r /\
        A IN ring_carrier r /\ B IN ring_carrier r
        ==> ring_mul r
              (ring_add r
                (ring_add r
                  (ring_mul r
                    (ring_add r (ring_mul r (ring_of_num r 2) Y)
                      (ring_add r (ring_mul r a1 X) a3))
                    B)
                  (ring_mul r
                    (ring_sub r (ring_mul r a1 Y)
                      (ring_add r
                        (ring_mul r (ring_of_num r 3) (ring_pow r X 2))
                        (ring_add r
                          (ring_mul r (ring_of_num r 2) (ring_mul r a2 X))
                          a4)))
                    A))
                (ring_add r (ring_mul r (ring_mul r (ring_of_num r 5) t) X)
                  (ring_add r
                    (ring_mul r
                      (ring_add r (ring_pow r a1 2)
                        (ring_mul r (ring_of_num r 4) a2))
                      t)
                    (ring_mul r (ring_of_num r 7)
                      (ring_add r u (ring_mul r x t))))))
              (ring_pow r D 3) =
            ring_add r
              (ring_add r
                (ring_mul r
                  (ring_add r (ring_mul r (ring_of_num r 2) Y)
                    (ring_add r (ring_mul r a1 X) a3))
                  (ring_mul r B (ring_pow r D 3)))
                (ring_mul r
                  (ring_sub r (ring_mul r a1 Y)
                    (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r X 2))
                      (ring_add r
                        (ring_mul r (ring_of_num r 2) (ring_mul r a2 X))
                        a4)))
                  (ring_mul r (ring_mul r A (ring_pow r D 2)) D)))
              (ring_mul r
                (ring_add r (ring_mul r (ring_mul r (ring_of_num r 5) t) X)
                  (ring_add r
                    (ring_mul r
                      (ring_add r (ring_pow r a1 2)
                        (ring_mul r (ring_of_num r 4) a2))
                      t)
                    (ring_mul r (ring_of_num r 7)
                      (ring_add r u (ring_mul r x t)))))
                (ring_pow r D 3))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VOR_GQ_RED = prove
 (`!r a1 a2 a3 a4 a6 x y t u m X Y D:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        t IN ring_carrier r /\ u IN ring_carrier r /\ m IN ring_carrier r /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\
        ring_add r (ring_pow r Y 2)
          (ring_add r (ring_mul r a1 (ring_mul r X Y)) (ring_mul r a3 Y)) =
        ring_add r (ring_pow r X 3)
          (ring_add r (ring_mul r a2 (ring_pow r X 2))
                      (ring_add r (ring_mul r a4 X) a6)) /\
        D = ring_sub r X x
        ==> ring_add r
              (ring_add r
                (ring_mul r
                  (ring_add r (ring_mul r (ring_of_num r 2) Y)
                    (ring_add r (ring_mul r a1 X) a3))
                  (ring_neg r
                    (ring_add r
                      (ring_mul r u
                        (ring_add r (ring_mul r (ring_of_num r 2) Y)
                          (ring_add r (ring_mul r a1 X) a3)))
                      (ring_add r
                        (ring_mul r
                          (ring_mul r t
                            (ring_add r (ring_mul r a1 D) (ring_sub r Y y)))
                          D)
                        (ring_mul r m D)))))
                (ring_mul r
                  (ring_sub r (ring_mul r a1 Y)
                    (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r X 2))
                      (ring_add r
                        (ring_mul r (ring_of_num r 2) (ring_mul r a2 X))
                        a4)))
                  (ring_mul r (ring_add r (ring_mul r t D) u) D)))
              (ring_mul r
                (ring_add r (ring_mul r (ring_mul r (ring_of_num r 5) t) X)
                  (ring_add r
                    (ring_mul r
                      (ring_add r (ring_pow r a1 2)
                        (ring_mul r (ring_of_num r 4) a2))
                      t)
                    (ring_mul r (ring_of_num r 7)
                      (ring_add r u (ring_mul r x t)))))
                (ring_pow r D 3)) =
            ring_add r
              (ring_neg r
                (ring_mul r u
                  (ring_add r (ring_pow r a3 2)
                    (ring_add r (ring_mul r (ring_of_num r 4) a6)
                      (ring_add r
                        (ring_mul r (ring_of_num r 4) (ring_pow r x 3))
                        (ring_add r
                          (ring_mul r (ring_pow r a1 2) (ring_pow r x 2))
                          (ring_add r
                            (ring_mul r (ring_of_num r 4)
                              (ring_mul r a2 (ring_pow r x 2)))
                            (ring_add r
                              (ring_mul r (ring_of_num r 4) (ring_mul r a4 x))
                              (ring_mul r (ring_of_num r 2)
                                (ring_mul r a1 (ring_mul r a3 x)))))))))))
              (ring_add r
                (ring_mul r
                  (ring_sub r
                    (ring_mul r t
                      (ring_sub r
                        (ring_add r (ring_mul r a3 y)
                          (ring_mul r a1 (ring_mul r x y)))
                        (ring_add r (ring_mul r (ring_of_num r 2) a6)
                          (ring_add r
                            (ring_mul r (ring_of_num r 2) (ring_pow r x 3))
                            (ring_add r
                              (ring_mul r (ring_of_num r 2)
                                (ring_mul r a2 (ring_pow r x 2)))
                              (ring_mul r (ring_of_num r 2)
                                (ring_mul r a4 x)))))))
                    (ring_add r
                      (ring_mul r u
                        (ring_add r (ring_mul r (ring_of_num r 5) a4)
                          (ring_add r
                            (ring_mul r (ring_of_num r 15) (ring_pow r x 2))
                            (ring_add r
                              (ring_mul r (ring_of_num r 2) (ring_mul r a1 a3))
                              (ring_add r
                                (ring_mul r (ring_of_num r 2)
                                  (ring_mul r (ring_pow r a1 2) x))
                                (ring_mul r (ring_of_num r 10)
                                  (ring_mul r a2 x)))))))
                      (ring_mul r m (ring_add r a3 (ring_mul r a1 x)))))
                  D)
                (ring_add r
                  (ring_mul r
                    (ring_sub r
                      (ring_mul r t
                        (ring_sub r (ring_mul r a1 y)
                          (ring_add r
                            (ring_mul r (ring_of_num r 9) (ring_pow r x 2))
                            (ring_add r (ring_mul r (ring_of_num r 3) a4)
                              (ring_add r (ring_mul r a1 a3)
                                (ring_add r (ring_mul r (ring_pow r a1 2) x)
                                  (ring_mul r (ring_of_num r 6)
                                    (ring_mul r a2 x))))))))
                      (ring_add r
                        (ring_mul r u
                          (ring_add r (ring_pow r a1 2)
                            (ring_add r (ring_mul r (ring_of_num r 6) a2)
                              (ring_mul r (ring_of_num r 18) x))))
                        (ring_mul r a1 m)))
                    (ring_pow r D 2))
                  (ring_mul r
                    (ring_mul r
                      (ring_sub r
                        (ring_add r
                          (ring_mul r t
                            (ring_add r a3
                              (ring_add r (ring_mul r (ring_of_num r 2) y)
                                (ring_mul r a1 x))))
                          (ring_mul r a1 u))
                        (ring_mul r (ring_of_num r 2) m))
                      D)
                    Y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lower bounds for orders at O: "z = 0 or k <= ord_O z", closed under the  *)
(* ring operations of the function field, with weights 0 for constants, -2  *)
(* for x and -3 for y.                                                      *)
(* ------------------------------------------------------------------------- *)

let VOR_QCONST = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !c. c IN ring_carrier f
                ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
                     ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                     &0 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `c:A = ring_0 f` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FPOLY_CONST_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[];
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `c:A`] EC_FORD_CONST) THEN
    ASM_REWRITE_TAC[ec_curve] THEN INT_ARITH_TAC]);;

let VOR_QNUM = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !n. ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n IN
                ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n =
                 ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                 &0 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                         (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
  FIRST_ASSUM STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP VOR_QCONST) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM]);;

let VOR_QGEN = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
             ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
              --(&2) <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))) /\
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
             ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
              --(&3) <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FORD_GENERIC_NONE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN INT_ARITH_TAC);;

let VOR_QMONO = prove
 (`!f a1 a2 a3 a4 a6:A k l z.
        (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          k <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)) /\
        l <= k
        ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             l <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_INT_ARITH_TAC);;

let VOR_QADD = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !k z w.
              (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)) /\
              (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE w))
              ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w IN
                  ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   k <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                          (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `z:ecL`; `w:ecL`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ASM_CASES_TAC `z:ecL = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO] THEN
  ASM_CASES_TAC `w:ecL = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
    ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `z:ecL`; `w:ecL`] EC_FORD_ADD) THEN
  ASM_REWRITE_TAC[ec_curve] THEN ASM_INT_ARITH_TAC);;

let VOR_QNEG = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !k z.
              (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE z))
              ==> ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z IN
                  ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                  (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   k <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                          (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `z:ecL`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
  ASM_CASES_TAC `z:ecL = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `z:ecL`] EC_FORD_NEG) THEN
  ASM_REWRITE_TAC[ec_curve] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let VOR_QSUB = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !k z w.
              (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)) /\
              (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE w))
              ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w IN
                  ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   k <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                          (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_sub] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP VOR_QADD th)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP VOR_QNEG th)) THEN
  ASM_REWRITE_TAC[]);;

let VOR_QMUL = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !k l z w.
              (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)) /\
              (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                l <= ec_ford(f,a1,a2,a3,a4,a6) NONE w))
              ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w IN
                  ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   k + l <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `l:int`; `z:ecL`; `w:ecL`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  ASM_CASES_TAC `z:ecL = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  ASM_CASES_TAC `w:ecL = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN REPEAT DISCH_TAC THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `z:ecL`; `w:ecL`] EC_FORD_MUL) THEN
  ASM_REWRITE_TAC[ec_curve] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_INT_ARITH_TAC);;

let VOR_QPOW = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !k z n.
              (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE z))
              ==> ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z n IN
                  ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                  (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z n =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   &n * k <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                               (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VOR_QMUL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  X_GEN_TAC `k:int` THEN X_GEN_TAC `z:ecL` THEN
  INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[ring_pow; RING_1; INT_MUL_LZERO] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`] EC_FORD_1) THEN
    ASM_REWRITE_TAC[ec_curve] THEN INT_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `&(SUC n) * k:int = k + &n * k` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let VOR_QDIV = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !k n z w d.
              z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
              d IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
              ~(d = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) d n) = w /\
              (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                k <= ec_ford(f,a1,a2,a3,a4,a6) NONE w))
              ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                  (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   k - &n * ec_ford(f,a1,a2,a3,a4,a6) NONE d <=
                   ec_ford(f,a1,a2,a3,a4,a6) NONE z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `n:num`; `z:ecL`; `w:ecL`; `d:ecL`] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 3 DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z:ecL = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) d n IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) d n =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `z:ecL`;
                 `ring_pow (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) d n`]
    EC_FORD_MUL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `d:ecL`; `n:num`] EC_FORD_POW) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC);;

let VOR_XMINUS = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        x IN ring_carrier f
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))) = --(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    EC_FPOLY_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f x) IN
    ring_carrier(poly_ring (f:A ring) (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_POLY_RING_UNIV] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_sub f (poly_var f one) (poly_const f (x:A))) = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_X_MINUS_A THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_sub f (poly_var f one) (poly_const f x) = poly_0 (f:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_NONCONSTANT_IMP_NZ THEN ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `poly_sub f (poly_var f one) (poly_const f (x:A))`]
    EC_FPOLY_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `poly_sub f (poly_var f one) (poly_const f (x:A))`]
    EC_FORD_FPOLY_NONE) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let VOR_NEG_DIV_RMUL = prove
 (`!r a b:A.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r)
        ==> ring_mul r (ring_neg r (ring_div r a b)) b = ring_neg r a`,
  SIMP_TAC[RING_MUL_LNEG; RING_DIV; FIELD_DIV_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* VOR_QTHM eth atoms cars tm proves "tm = 0 or k <= ord_O tm" for a ring  *)
(* expression tm in the function field, with k computed from the weights:  *)
(* the theorems in atoms for some atoms (x, y, x - x0), 0 for constants    *)
(* (cars gives c IN ring_carrier f) and numerals; eth is the curve's       *)
(* hypotheses.                                                             *)
(* ------------------------------------------------------------------------- *)

let VOR_QLOWER =
  let int_le = `(<=):int->int->bool` in
  fun k th ->
    let k0 = lhand(rand(rand(concl th))) in
    if k0 = k then th else
    MATCH_MP VOR_QMONO
     (CONJ th (EQT_ELIM(INT_REDUCE_CONV(mk_comb(mk_comb(int_le,k),k0)))));;

let VOR_QTHM (eth:thm) (atoms:thm list) (cars:thm list) =
  let rules =
    map (fun th -> MATCH_MP th eth)
      [VOR_QCONST; VOR_QNUM; VOR_QADD; VOR_QSUB; VOR_QNEG; VOR_QMUL;
       VOR_QPOW] in
  let qconst = el 0 rules and qnum = el 1 rules and qadd = el 2 rules
  and qsub = el 3 rules and qneg = el 4 rules and qmul = el 5 rules
  and qpow = el 6 rules in
  let subj th = lhand(lhand(concl th))
  and wt th = lhand(rand(rand(concl th))) in
  let norm = CONV_RULE(RAND_CONV(RAND_CONV(LAND_CONV INT_REDUCE_CONV))) in
  let kmin th1 th2 =
    let k1 = wt th1 and k2 = wt th2 in
    if dest_intconst k1 <=/ dest_intconst k2 then k1 else k2 in
  let rec qthm tm =
    try find (fun th -> subj th = tm) atoms with Failure _ ->
    match tm with
      Comb(Comb(Comb(Const("ring_add",_),_),s),t) ->
        let th1 = qthm s and th2 = qthm t in
        let k = kmin th1 th2 in
        MATCH_MP qadd (CONJ (VOR_QLOWER k th1) (VOR_QLOWER k th2))
    | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) ->
        let th1 = qthm s and th2 = qthm t in
        let k = kmin th1 th2 in
        MATCH_MP qsub (CONJ (VOR_QLOWER k th1) (VOR_QLOWER k th2))
    | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) ->
        norm(MATCH_MP qmul (CONJ (qthm s) (qthm t)))
    | Comb(Comb(Comb(Const("ring_pow",_),_),s),n) ->
        norm(SPEC n (MATCH_MP qpow (qthm s)))
    | Comb(Comb(Const("ring_neg",_),_),s) ->
        MATCH_MP qneg (qthm s)
    | Comb(Comb(Const("ring_of_num",_),_),n) ->
        SPEC n qnum
    | Comb(Comb(Const("ec_fpoly",_),_),
           Comb(Comb(Const("poly_const",_),_),c)) ->
        MATCH_MP qconst
         (find (fun th -> match concl th with
                  Comb(Comb(Const("IN",_),e),_) -> e = c
                | _ -> false) cars)
    | _ -> failwith "VOR_QTHM" in
  qthm;;

(* ------------------------------------------------------------------------- *)
(* Expanding a constant ec_fpoly E (poly_const f c), c a ring expression in *)
(* f, into the corresponding expression in the constants of the atoms.     *)
(* ------------------------------------------------------------------------- *)

let VOR_CC_CONV (hth:thm) (asms:thm list) : conv =
  fun tm ->
    match tm with
      Comb(Comb(Const("ec_fpoly",_),_),
           Comb(Comb(Const("poly_const",_),_),c)) when not(is_var c) ->
        let th = itlist PROVE_HYP asms
                   (BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hth c)) in
        if rand(concl th) = tm ||
           exists (fun h -> not(exists (fun a -> concl a = h) asms)) (hyp th)
        then failwith "VOR_CC_CONV" else th
    | _ -> failwith "VOR_CC_CONV";;

(* ------------------------------------------------------------------------- *)
(* VOR_FINISH_TAC lab proves z = 0 \/ k <= ord_O z from the labelled       *)
(* equation z * d^n = w, the bound for w from VOR_QTHM, and the facts      *)
(* d IN carrier, d <> 0 and ord_O d = c among the assumptions; "E" labels  *)
(* the curve's hypotheses and "qX", "qY", "qD" the bounds for the atoms.   *)
(* ------------------------------------------------------------------------- *)

let VOR_FINISH_TAC (lab:string) : tactic =
  fun (asl,w as gl) ->
    let asms = map snd asl in
    let eth = assoc "E" asl and eq = assoc lab asl in
    let atoms = map (fun s -> assoc s asl) ["qX"; "qY"; "qD"] in
    let z = lhand(lhs(concl eq)) and d = lhand(rand(lhs(concl eq))) in
    let elt th = lhand(concl th) in
    let zcar = find (fun th -> is_comb(concl th) && can elt th &&
                               elt th = z && is_comb(rand(concl th))) asms
    and dcar = find (fun th -> is_comb(concl th) && can elt th &&
                               elt th = d && is_comb(rand(concl th)) &&
                               not(is_eq(concl th))) asms
    and dnz = find (fun th -> is_neg(concl th) &&
                              is_eq(rand(concl th)) &&
                              lhs(rand(concl th)) = d) asms
    and dord = find (fun th -> is_eq(concl th) &&
                               is_comb(lhs(concl th)) &&
                               rand(lhs(concl th)) = d &&
                               can (term_match []
                                 `ec_ford E (NONE:(A#A)option) z`)
                                 (lhs(concl th))) asms in
    let qw = VOR_QTHM eth atoms asms (rand(concl eq)) in
    let th1 = MATCH_MP (MATCH_MP VOR_QDIV eth)
                (end_itlist CONJ [zcar; dcar; dnz; eq; qw]) in
    let th2 = CONV_RULE(RAND_CONV(RAND_CONV(LAND_CONV
                (REWRITE_CONV[dord] THENC INT_REDUCE_CONV)))) th1 in
    ACCEPT_TAC(CONJUNCT2(VOR_QLOWER (lhand(rand w)) th2)) gl;;

(* ------------------------------------------------------------------------- *)
(* The orders of Velu's orbit terms at O.                                    *)
(* ------------------------------------------------------------------------- *)

let VELU_ORBIT_ORD = prove
 (`!f a1 a2 a3 a4 a6:A x y X Y D t u A B Gq.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        X = ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) /\
        Y = ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) /\
        D = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) /\
        t = ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2 /\
        A = ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) D)
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)))
             (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) D 2) /\
        B = ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2) Y)
                     (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) X)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))
                 (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) D)
                         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) Y
                            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y)))))
                     D)
                   (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                       (poly_const f
                         (ring_sub f (ring_mul f a1 u)
                           (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                                       (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))))))
                     D)))
               (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) D 3)) /\
        Gq = ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2) Y)
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) X)
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))
                  B)
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) Y)
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 3)
                        (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) X 2))
                      (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a2)) X))
                        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a4)))))
                  A))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)
                     (poly_const f (ring_mul f (ring_of_num f 5) t)))
                  X)
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                  (poly_const f
                    (ring_add f
                      (ring_mul f
                        (ring_add f (ring_pow f a1 2)
                                    (ring_mul f (ring_of_num f 4) a2))
                        t)
                      (ring_mul f (ring_of_num f 7)
                         (ring_add f u (ring_mul f x t)))))))
        ==> (A = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE A) /\
            (B = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE B) /\
            (Gq = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE Gq)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 8 DISCH_TAC THEN
  MAP_EVERY (fun s -> DISCH_THEN(LABEL_TAC s o SYM))
   ["X"; "Y"; "D"; "t"; "u"; "A"; "B"; "G"] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
  REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `algebraically_closed_field (f:A ring) /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)`
  (LABEL_TAC "E") THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_vgx(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f /\
    ec_vgy(f,a1,a2,a3,a4,a6) (x:A,y) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_vgx; ec_vgy] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier f /\ (u:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "t" (SUBST1_TAC o SYM) THEN USE_THEN "u" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_SUM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f (ring_mul f a1 u)
     (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                 (ec_vgy(f,a1,a2,a3,a4,a6) (x,y))) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN DISCH_THEN(LABEL_TAC "C") THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    VOR_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "E" (fun eth -> USE_THEN "X" (fun xth -> USE_THEN "Y" (fun yth ->
    let th = REWRITE_RULE[xth; yth] (MATCH_MP VOR_QGEN eth) in
    LABEL_TAC "qX" (CONJUNCT1 th) THEN LABEL_TAC "qY" (CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `D IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    (D = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
     --(&2) <= ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE D)`
  (LABEL_TAC "qD") THENL [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hom") THEN
  USE_THEN "A" (fun th ->
    let l = lhs(concl th) in
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; rand(rator l);
                   rand l] FIELD_DIV_RMUL) THEN
    REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC THEN ASM_SIMP_TAC[];
      RING_CARRIER_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]];
    DISCH_THEN(LABEL_TAC "eqA")] THEN
  USE_THEN "B" (fun th ->
    let l = rand(lhs(concl th)) in
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; rand(rator l);
                   rand l] VOR_NEG_DIV_RMUL) THEN
    REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC THEN ASM_SIMP_TAC[];
      RING_CARRIER_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]];
    DISCH_THEN(LABEL_TAC "eqB")] THEN
  USE_THEN "hom" (fun hth -> W(fun (asl,w) ->
    REMOVE_THEN "G" (LABEL_TAC "G" o
      CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV
        (VOR_CC_CONV hth (map snd asl))))))) THEN
  SUBGOAL_THEN
   `A IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    B IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    Gq IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "G" (fun gth ->
    MP_TAC(PART_MATCH (lhand o rand) VOR_GQ_SPLIT
      (mk_comb(mk_comb(`ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))`,
                       lhs(concl gth)),
               `ring_pow (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) D 3`)))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "G" (fun th -> PURE_REWRITE_TAC[th]) THEN
  USE_THEN "eqA" (fun th -> PURE_REWRITE_TAC[th]) THEN
  USE_THEN "eqB" (fun th -> PURE_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f y)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
       (poly_const f (ring_sub f (ring_mul f a1 u)
          (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                      (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))))`;
    `X:ecL`; `Y:ecL`; `D:ecL`] VOR_GQ_RED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> PURE_REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "eqG") THEN
  REPEAT CONJ_TAC THENL
   [VOR_FINISH_TAC "eqA"; VOR_FINISH_TAC "eqB"; VOR_FINISH_TAC "eqG"]);;

(* ------------------------------------------------------------------------- *)
(* Velu's equation.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: the expansion of the Weierstrass equation at (X + SA,     *)
(* Y + SB), sums over the orbits of an involution, and linearity.           *)
(* ------------------------------------------------------------------------- *)

let VEQ_IDENTITY = prove
 (`!r X Y SA SB c1 c2 c3 c4 c6 P Q:A.
        X IN ring_carrier r /\ Y IN ring_carrier r /\
        SA IN ring_carrier r /\ SB IN ring_carrier r /\
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\ c3 IN ring_carrier r /\
        c4 IN ring_carrier r /\ c6 IN ring_carrier r /\
        P IN ring_carrier r /\ Q IN ring_carrier r /\
        ring_add r (ring_pow r Y 2)
          (ring_add r (ring_mul r c1 (ring_mul r X Y)) (ring_mul r c3 Y)) =
        ring_add r (ring_pow r X 3)
          (ring_add r (ring_mul r c2 (ring_pow r X 2))
                      (ring_add r (ring_mul r c4 X) c6))
        ==> ring_sub r
             (ring_add r (ring_pow r (ring_add r Y SB) 2)
               (ring_add r
                 (ring_mul r c1
                   (ring_mul r (ring_add r X SA) (ring_add r Y SB)))
                 (ring_mul r c3 (ring_add r Y SB))))
             (ring_add r (ring_pow r (ring_add r X SA) 3)
               (ring_add r (ring_mul r c2 (ring_pow r (ring_add r X SA) 2))
                 (ring_add r
                   (ring_mul r (ring_sub r c4 P) (ring_add r X SA))
                   (ring_sub r c6 Q)))) =
            ring_add r
             (ring_add r
               (ring_add r
                 (ring_mul r
                   (ring_add r (ring_mul r (ring_of_num r 2) Y)
                               (ring_add r (ring_mul r c1 X) c3))
                   SB)
                 (ring_mul r
                   (ring_sub r (ring_mul r c1 Y)
                     (ring_add r
                       (ring_mul r (ring_of_num r 3) (ring_pow r X 2))
                       (ring_add r
                         (ring_mul r (ring_of_num r 2) (ring_mul r c2 X))
                         c4)))
                   SA))
               (ring_add r (ring_mul r P X) Q))
             (ring_sub r
               (ring_add r (ring_pow r SB 2)
                 (ring_add r (ring_mul r c1 (ring_mul r SA SB))
                             (ring_mul r P SA)))
               (ring_add r
                 (ring_mul r (ring_of_num r 3)
                             (ring_mul r X (ring_pow r SA 2)))
                 (ring_add r (ring_pow r SA 3)
                             (ring_mul r c2 (ring_pow r SA 2)))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VEQ_PARTITION = prove
 (`!r (n:K->K) s.
        FINITE s /\ (!a. a IN s ==> n a IN s /\ n(n a) = a)
        ==> !h:K->A.
              ring_sum r s h =
              ring_sum r (IMAGE (\a. {a, n a}) s) (\b. ring_sum r b h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `\a:K. {a, (n:K->K) a}`; `h:K->A`;
                 `s:K->bool`] RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:K` THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `\u:K->bool. (x:K) IN u` o CONJUNCT2) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY];
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[]]);;

let VEQ_HOM_SUM = prove
 (`!r k (c:A->B) (u:K->A) s.
        ring_homomorphism(r,k) c /\ FINITE s /\
        (!i. i IN s ==> u i IN ring_carrier r)
        ==> ring_sum k s (\i. c(u i)) = c(ring_sum r s u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `c:A->B`] RING_HOMOMORPHISM_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:K->A`; `s:K->bool`]) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Carrier goals with implicational assumptions, and rewriting with the     *)
(* linearity rules for ring_sum, side conditions by the carrier tactic.     *)
(* ------------------------------------------------------------------------- *)

let rec VEQ_CARRIER_TAC g =
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   MATCH_ACCEPT_TAC RING_0 ORELSE MATCH_ACCEPT_TAC RING_1 ORELSE
   MATCH_ACCEPT_TAC RING_OF_NUM ORELSE MATCH_ACCEPT_TAC RING_SUM ORELSE
   (MATCH_MP_TAC RING_NEG THEN VEQ_CARRIER_TAC) ORELSE
   (MATCH_MP_TAC RING_POW THEN VEQ_CARRIER_TAC) ORELSE
   ((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
     MATCH_MP_TAC RING_MUL) THEN CONJ_TAC THEN VEQ_CARRIER_TAC) ORELSE
   FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN VEQ_CARRIER_TAC)) g;;

let VEQ_SIDE_TAC =
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(GEN_TAC THEN DISCH_THEN(fun th ->
        ASSUM_LIST(fun ths -> MAP_EVERY (fun th' ->
          TRY(W(fun _ -> STRIP_ASSUME_TAC(MATCH_MP th' th)))) ths) THEN
        ASSUME_TAC th)) THEN
  BETA_TAC THEN REPEAT CONJ_TAC THEN VEQ_CARRIER_TAC;;

let VEQ_SUM_RULE_TAC (side:tactic) (th:thm) : tactic = fun (asl,w as g) ->
  let pat = lhand(rand(snd(strip_forall(concl th)))) in
  let tms = find_terms (fun t -> can (term_match [] pat) t) w in
  tryfind (fun tm ->
    let ith = PART_MATCH (lhand o rand) th tm in
    (MP_TAC ith THEN ANTS_TAC THENL
      [side THEN NO_TAC; DISCH_THEN SUBST1_TAC]) g) tms;;

let VEQ_LIN_SUM = prove
 (`!r k (c:A->B) (s:K->bool) fa fb ft fw L1 L2 X n5 b2 n7.
        ring_homomorphism(r,k) c /\ FINITE s /\
        L1 IN ring_carrier k /\ L2 IN ring_carrier k /\ X IN ring_carrier k /\
        n5 IN ring_carrier r /\ b2 IN ring_carrier r /\ n7 IN ring_carrier r /\
        (!i. i IN s ==> fa i IN ring_carrier k /\ fb i IN ring_carrier k /\
                        ft i IN ring_carrier r /\ fw i IN ring_carrier r)
        ==> ring_sum k s
             (\i. ring_add k
                   (ring_add k (ring_mul k L1 (fb i)) (ring_mul k L2 (fa i)))
                   (ring_add k (ring_mul k (c(ring_mul r n5 (ft i))) X)
                      (c(ring_add r (ring_mul r b2 (ft i))
                                    (ring_mul r n7 (fw i)))))) =
            ring_add k
             (ring_add k (ring_mul k L1 (ring_sum k s fb))
                         (ring_mul k L2 (ring_sum k s fa)))
             (ring_add k (ring_mul k (c(ring_mul r n5 (ring_sum r s ft))) X)
                (c(ring_add r (ring_mul r b2 (ring_sum r s ft))
                              (ring_mul r n7 (ring_sum r s fw)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (c:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REPEAT(FIRST(map (VEQ_SUM_RULE_TAC VEQ_SIDE_TAC)
    [RING_SUM_ADD; RING_SUM_LMUL; RING_SUM_RMUL; VEQ_HOM_SUM])) THEN
  REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Lower bounds for orders at a point p: z = 0 or n <= ord_p z, through ring *)
(* expressions (the order of 0 is junk, so 0 is allowed separately).        *)
(* ------------------------------------------------------------------------- *)

let VEQ_OB_MONO = prove
 (`!(k:B ring) (v:B->int) z m.
        z IN ring_carrier k /\ (z = ring_0 k \/ m <= v z)
        ==> !n. n <= m ==> z IN ring_carrier k /\ (z = ring_0 k \/ n <= v z)`,
  MESON_TAC[INT_LE_TRANS]);;

let VEQ_OB_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p m n z w.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          m <= ec_ford(f,a1,a2,a3,a4,a6) p z)) /\
        (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          n <= ec_ford(f,a1,a2,a3,a4,a6) p w))
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             min m n <= ec_ford(f,a1,a2,a3,a4,a6) p
                          (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
                    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0] THENL
   [INT_ARITH_TAC; INT_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z w =
                 ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `z:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                    ((1->num)->A)->bool`;
                 `w:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                    ((1->num)->A)->bool`] EC_FORD_ADD) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let VEQ_OB_NEG = prove
 (`!f a1 a2 a3 a4 a6:A p m z.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          m <= ec_ford(f,a1,a2,a3,a4,a6) p z))
        ==> ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             m <= ec_ford(f,a1,a2,a3,a4,a6) p
                    (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `z:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                    ((1->num)->A)->bool`] EC_FORD_NEG) THEN
  ASM_SIMP_TAC[]);;

let VEQ_OB_SUB = prove
 (`!f a1 a2 a3 a4 a6:A p m n z w.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          m <= ec_ford(f,a1,a2,a3,a4,a6) p z)) /\
        (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          n <= ec_ford(f,a1,a2,a3,a4,a6) p w))
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             min m n <= ec_ford(f,a1,a2,a3,a4,a6) p
                          (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP VEQ_OB_ADD
     (CONJ (CONJUNCT1 th)
       (CONJ (CONJUNCT1(CONJUNCT2 th))
             (MATCH_MP VEQ_OB_NEG
                (CONJ (CONJUNCT1 th) (CONJUNCT2(CONJUNCT2 th)))))))) THEN
  REWRITE_TAC[ring_sub]);;

let VEQ_OB_MUL = prove
 (`!f a1 a2 a3 a4 a6:A p m n z w.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          m <= ec_ford(f,a1,a2,a3,a4,a6) p z)) /\
        (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          n <= ec_ford(f,a1,a2,a3,a4,a6) p w))
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             m + n <= ec_ford(f,a1,a2,a3,a4,a6) p
                        (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
                    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `z:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                    ((1->num)->A)->bool`;
                 `w:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                    ((1->num)->A)->bool`] EC_FORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let VEQ_OB_POW = prove
 (`!f a1 a2 a3 a4 a6:A p m z.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          m <= ec_ford(f,a1,a2,a3,a4,a6) p z))
        ==> !k. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z k IN
                ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z k =
                 ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                 &k * m <= ec_ford(f,a1,a2,a3,a4,a6) p
                             (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN X_GEN_TAC `k:num` THEN ASM_SIMP_TAC[RING_POW] THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
   [ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_MUL_LZERO] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`] EC_FORD_1) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`;
                   `z:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                      ((1->num)->A)->bool`; `k:num`] EC_FORD_POW) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN
    ASM_REWRITE_TAC[INT_POS]]);;

let VEQ_OB_CONST = prove
 (`!f a1 a2 a3 a4 a6:A p.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p)
        ==> !c. c IN ring_carrier f
                ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
                     ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                     &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `c:A = ring_0 f` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `c:A`] EC_FORD_CONST) THEN
  ASM_SIMP_TAC[INT_LE_REFL]);;

let VEQ_OB_NUM = prove
 (`!f a1 a2 a3 a4 a6:A p.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p)
        ==> !n. ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n IN
                ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n =
                 ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                 &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                         (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) n =
    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_of_num f n))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FKAPPA) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    FIRST_ASSUM(MP_TAC o MATCH_MP VEQ_OB_CONST) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM]]);;

let VEQ_OB_SUM = prove
 (`!f a1 a2 a3 a4 a6:A p n h (s:K->bool).
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (!i. i IN s
             ==> h i IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 (h i = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                  n <= ec_ford(f,a1,a2,a3,a4,a6) p (h i)))
        ==> ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s h IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s h =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             n <= ec_ford(f,a1,a2,a3,a4,a6) p
                    (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM] THEN
  MATCH_MP_TAC VIN_FORD_SUM_GE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Forward rule: given |- H(E,p), theorems for atoms and a carrier prover,   *)
(* derive |- z IN K /\ (z = 0 \/ b <= ord_p z) for a ring expression z with  *)
(* a computed bound b. The tactic proves such a goal with a numeral bound.  *)
(* ------------------------------------------------------------------------- *)

let VEQ_OB_RULE (hth:thm) (atoms:thm list) (cprove:term->thm) =
  let cth = MATCH_MP VEQ_OB_CONST hth
  and nth = MATCH_MP VEQ_OB_NUM hth in
  let rec ob tm =
    try find (fun th -> aconv (lhand(lhand(concl th))) tm) atoms
    with Failure _ ->
    match tm with
      Comb(Comb(Comb(Const("ring_add",_),_),s),t) ->
        MATCH_MP VEQ_OB_ADD (CONJ hth (CONJ (ob s) (ob t)))
    | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) ->
        MATCH_MP VEQ_OB_SUB (CONJ hth (CONJ (ob s) (ob t)))
    | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) ->
        MATCH_MP VEQ_OB_MUL (CONJ hth (CONJ (ob s) (ob t)))
    | Comb(Comb(Const("ring_neg",_),_),s) ->
        MATCH_MP VEQ_OB_NEG (CONJ hth (ob s))
    | Comb(Comb(Comb(Const("ring_pow",_),_),s),n) ->
        SPEC n (MATCH_MP VEQ_OB_POW (CONJ hth (ob s)))
    | Comb(Comb(Const("ring_of_num",_),_),n) -> SPEC n nth
    | Comb(Comb(Const("ec_fpoly",_),_),
           Comb(Comb(Const("poly_const",_),_),c)) ->
        let th = SPEC c cth in MP th (cprove (lhand(concl th)))
    | _ -> failwith ("VEQ_OB_RULE: " ^ string_of_term tm) in
  ob;;

let VEQ_OB_TAC : tactic =
  let hpat = `ec_ford(f:A ring,a1,a2,a3,a4,a6) p`
  and htm =
   `algebraically_closed_field (f:A ring) /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
    a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
    a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) p` in
  fun (asl,w as g) ->
    let ford = rator(rand(rand(rand w))) in
    let htm' = instantiate (term_match [] hpat ford) htm in
    let pasm tm =
      TAC_PROOF((asl,tm),
                FIRST_ASSUM ACCEPT_TAC ORELSE REWRITE_TAC[ec_curve]) in
    let hth = end_itlist CONJ (map pasm (conjuncts htm')) in
    let isob th =
      let c = concl th in
      is_conj c &&
      (let r = rand c in
       is_disj r &&
       (let b = rand r in
        is_comb b && is_comb (rand b) && rator(rand b) = ford)) in
    let atoms = filter isob (map snd asl) in
    let cprove tm = TAC_PROOF((asl,tm),VEQ_CARRIER_TAC) in
    let th = VEQ_OB_RULE hth atoms cprove (lhand(lhand w)) in
    (MATCH_MP_TAC (MATCH_MP VEQ_OB_MONO th) THEN INT_ARITH_TAC) g;;

let VEQ_OB_ADD1 = prove
 (`!f a1 a2 a3 a4 a6:A p n z w.
        (algebraically_closed_field f /\
         a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
         a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
         a6 IN ring_carrier f /\
         ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
         ec_curve(f,a1,a2,a3,a4,a6) p) /\
        (z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          n <= ec_ford(f,a1,a2,a3,a4,a6) p z)) /\
        (w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
         (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
          n <= ec_ford(f,a1,a2,a3,a4,a6) p w))
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             n <= ec_ford(f,a1,a2,a3,a4,a6) p
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP VEQ_OB_ADD) THEN
  REWRITE_TAC[INT_ARITH `min n n:int = n`]);;

let VEQ_FPOLY_SUB = prove
 (`!f a1 a2 a3 a4 a6:A a b.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_sub f a b)) =
            ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`] o
    MATCH_MP RING_HOMOMORPHISM_SUB o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

let VEQ_NEG_CLOSED = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6)
        ==> !a. a IN g DELETE NONE
                ==> ec_neg(f,a1,a2,a3,a4,a6) a IN g DELETE NONE /\
                    ec_neg(f,a1,a2,a3,a4,a6)
                      (ec_neg(f,a1,a2,a3,a4,a6) a) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `a:(A#A)option` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_NEG_NEG] THEN
  UNDISCH_TAC `~(a:(A#A)option = NONE)` THEN
  SPEC_TAC(`a:(A#A)option`,`a:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg] THEN
  REWRITE_TAC[option_DISTINCT]);;

let VEQ_INVARIANT_ZERO = prove
 (`!f a1 a2 a3 a4 a6:A g z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                  &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)
        ==> z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE z`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                    ((1->num)->A)->bool`] EC_FORD_CONSTANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:(A#A)option) IN g` THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `NONE:(A#A)option`; `p:(A#A)option`;
                     `z:(((1->num)->A)#((1->num)->A))#((1->num)->A)#
                        ((1->num)->A)->bool`] EC_FORD_TRANS) THEN
      ASM_SIMP_TAC[ec_curve; ec_add] THEN
      UNDISCH_TAC `&1 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE z` THEN
      INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `p:(A#A)option`) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE z = &0` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_FORD_CONST THEN
      ASM_REWRITE_TAC[ec_curve];
      UNDISCH_TAC `&1 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE z` THEN
      INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Instantiate the variables of !v1 .. vn. hyps ==> concl that are defined  *)
(* by conjuncts vi = ei of hyps, in order, and drop the trivial equations.  *)
(* ------------------------------------------------------------------------- *)

let VEQ_SPEC_EQS =
  let rec go th =
    let vs,body = strip_forall(concl th) in
    if vs = [] || not(is_imp body) then th else
    let v = hd vs and hs = conjuncts(lhand body) in
    (try let e = rhs(find (fun h -> is_eq h && lhs h = v) hs) in
         go (SPEC e th)
     with Failure _ -> th) in
  fun th -> CONV_RULE (RATOR_CONV(RAND_CONV(REWRITE_CONV[]))) (go th);;

(* ------------------------------------------------------------------------- *)
(* The order at O of Velu's equation at (X_G,Y_G). With X_G = X + SA and    *)
(* Y_G = Y + SB, it is the curve equation of (X,Y), which is 0, plus the    *)
(* sum over the orbits {Q,-Q} of the linear terms G_Q, plus terms quadratic *)
(* in SA and SB (VEQ_IDENTITY). The orbit tactics work in the context of    *)
(* VEQ_ORD_O: the curve (f,a1,a2,a3,a4,a6) and the orbit of SOME(x,y).      *)
(* ------------------------------------------------------------------------- *)

let VEQ_INST_EQ th =
  let v,body = dest_forall(concl th) in
  let e = rand(lhand body) in MP (SPEC e th) (REFL e);;

let VEQ_ORBIT_TAC : tactic = fun (asl,w as g) ->
  let sp th = SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`] th in
  let disch th =
    let h = lhand(concl th) in
    MP th (TAC_PROOF((asl,h),
                     ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD])) in
  let thX = disch(VEQ_SPEC_EQS(sp VELU_ORBIT_X))
  and thY = disch(VEQ_SPEC_EQS(sp VELU_ORBIT_Y))
  and thW = disch(sp VELU_ORBIT_W)
  and thO = disch(VEQ_SPEC_EQS(sp VELU_ORBIT_ORD)) in
  (CONJ_TAC THENL
    [VEQ_CARRIER_TAC;
     REWRITE_TAC[thX; thY; thW] THEN REWRITE_TAC[thO]]) g;;

let VEQ_ORBITS_TAC =
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_OPTION_THM; FORALL_PAIR_THM;
              IN_DELETE; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  VEQ_ORBIT_TAC;;

let VEQ_ORD_O = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> !z. z =
                ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_velu_y(f,a1,a2,a3,a4,a6) g) 2)
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                          (ec_velu_y(f,a1,a2,a3,a4,a6) g)))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))
                       (ec_velu_y(f,a1,a2,a3,a4,a6) g))))
                 (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_velu_x(f,a1,a2,a3,a4,a6) g) 3)
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a2))
                       (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_velu_x(f,a1,a2,a3,a4,a6) g) 2))
                     (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6)
                           (poly_const f (ec_velu_a4(f,a1,a2,a3,a4,a6) g)))
                         (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                       (ec_fpoly(f,a1,a2,a3,a4,a6)
                         (poly_const f (ec_velu_a6(f,a1,a2,a3,a4,a6) g))))))
                ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                    (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                     &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `field(f:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "curve"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FORD_GENERIC_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VEQ_NEG_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE((g:(A#A)option->bool) DELETE NONE)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (\a. {a, ec_neg(f:A ring,a1,a2,a3,a4,a6) a})
                 (g DELETE NONE))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_neg(f:A ring,a1,a2,a3,a4,a6)`;
                 `(g:(A#A)option->bool) DELETE NONE`] VEQ_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "PK") THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_neg(f:A ring,a1,a2,a3,a4,a6)`;
                 `(g:(A#A)option->bool) DELETE NONE`] VEQ_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "Pf") THEN
  SUBGOAL_THEN `ec_velu_t(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f /\
                ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z = ring_sum (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) (g DELETE NONE)
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (FST(ec_coords q)))))
        ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)`
  (ASSUME_TAC o VEQ_INST_EQ) THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "PK" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC VEQ_OB_SUM THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ec_curve]; VEQ_ORBITS_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z = ring_sum (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) (g DELETE NONE)
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (SND(ec_coords q)))))
        ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)`
  (ASSUME_TAC o VEQ_INST_EQ) THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "PK" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC VEQ_OB_SUM THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ec_curve]; VEQ_ORBITS_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
     ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
     --(&2) <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[ec_velu_x; ec_velu_y; ec_velu_a4; ec_velu_a6] THEN
  REPEAT(VEQ_SUM_RULE_TAC VEQ_SIDE_TAC VEQ_FPOLY_SUB) THEN
  VEQ_SUM_RULE_TAC VEQ_SIDE_TAC VEQ_IDENTITY THEN
  MATCH_MP_TAC VEQ_OB_ADD1 THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; VEQ_OB_TAC] THEN
  REWRITE_TAC[ec_velu_t; ec_velu_w] THEN
  USE_THEN "PK" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "Pf" (fun th -> REWRITE_TAC[th]) THEN
  W(fun (asl,w) ->
     let lth = BETA_RULE(ISPECL
       [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
        `\c:A. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
       VEQ_LIN_SUM) in
     let ith = PART_MATCH (rand o rand) lth (lhand(lhand w)) in
     MP_TAC ith THEN ANTS_TAC THENL
      [VEQ_SIDE_TAC; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  MATCH_MP_TAC VEQ_OB_SUM THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ec_curve]; VEQ_ORBITS_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Velu's equation: the function vanishes at O and is G-invariant and       *)
(* regular outside G (VELU_INVARIANT, VELU_ORD), so it has no poles and a  *)
(* zero, hence it is 0 (VEQ_INVARIANT_ZERO).                                *)
(* ------------------------------------------------------------------------- *)

let VELU_EQUATION = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ec_curve(ec_ffield(f,a1,a2,a3,a4,a6),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a2),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3),
                     ec_fpoly(f,a1,a2,a3,a4,a6)
                       (poly_const f (ec_velu_a4(f,a1,a2,a3,a4,a6) g)),
                     ec_fpoly(f,a1,a2,a3,a4,a6)
                       (poly_const f (ec_velu_a6(f,a1,a2,a3,a4,a6) g)))
                    (SOME(ec_velu_x(f,a1,a2,a3,a4,a6) g,
                          ec_velu_y(f,a1,a2,a3,a4,a6) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(f:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_a4; ec_velu_a6; ec_velu_t; ec_velu_w] THEN
    CONJ_TAC THEN VEQ_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_curve] THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
     MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; lhs w; rhs w]
              RING_SUB_EQ_0)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN VEQ_CARRIER_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC VEQ_INVARIANT_ZERO THEN
  EXISTS_TAC `g:(A#A)option->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [VEQ_CARRIER_TAC;
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`] VIN_FTRANS) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      VELU_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIND_ASSUM (fun hth -> W(fun (asl,w) ->
       let th = RING_HOMOMORPHISM_IMAGE_RULE hth (rand(lhand w)) in
       let hs = filter (fun h -> not(exists (fun (_,a) -> concl a = h) asl))
                       (hyp th) in
       MP_TAC(itlist DISCH hs th)))
     `ring_homomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                        ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_ftrans(f,a1,a2,a3,a4,a6) q)` THEN
    REPEAT(ANTS_TAC THENL [VEQ_CARRIER_TAC; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g IN
      ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
      (ec_velu_x(f,a1,a2,a3,a4,a6) g =
       ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
       &0 <= ec_ford(f,a1,a2,a3,a4,a6) p (ec_velu_x(f,a1,a2,a3,a4,a6) g))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g IN
      ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
      (ec_velu_y(f,a1,a2,a3,a4,a6) g =
       ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
       &0 <= ec_ford(f,a1,a2,a3,a4,a6) p (ec_velu_y(f,a1,a2,a3,a4,a6) g))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    VEQ_OB_TAC;
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VEQ_ORD_O) THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) -> DISCH_THEN(MP_TAC o SPEC (lhs(lhand(rand w))))) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* G-invariant functions with at most simple poles on G are constant.        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An integer function d of finite support and sum 0 with d = -1 on a        *)
(* finite nonempty set g, d >= 0 elsewhere, and d invariant along injective *)
(* maps h p from g where d p > 0, is 1 exactly on the "coset" IMAGE (h p) g  *)
(* and -1 on g, for every p with d p > 0; and such a p exists.               *)
(* ------------------------------------------------------------------------- *)

let VKY_DIVISOR_SHAPE = prove
 (`!(d:B->int) (g:B->bool) (h:B->B->B).
        FINITE g /\ ~(g = {}) /\
        FINITE {p | ~(d p = &0)} /\ isum {p | ~(d p = &0)} d = &0 /\
        (!q. q IN g ==> d q = --(&1)) /\
        (!p. ~(p IN g) ==> &0 <= d p) /\
        (!p q. &0 < d p /\ q IN g ==> d(h p q) = d p) /\
        (!p q q'. &0 < d p /\ q IN g /\ q' IN g /\ h p q = h p q' ==> q = q')
        ==> (?p. &0 < d p) /\
            (!p. &0 < d p
                 ==> !x. d x = (if x IN IMAGE (h p) g then &1 else &0) -
                               (if x IN g then &1 else &0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sum") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "inj")) THEN
  ABBREV_TAC `Z = {p | &0 < (d:B->int) p}` THEN
  SUBGOAL_THEN `FINITE(Z:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | ~((d:B->int) p = &0)}` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Z" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `isum Z (d:B->int) = &(CARD(g:B->bool))`
  (LABEL_TAC "zsum") THENL
   [SUBGOAL_THEN `{p | ~((d:B->int) p = &0)} = g UNION Z` SUBST_ALL_TAC THENL
     [EXPAND_TAC "Z" THEN REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN g` THEN
      ASM_REWRITE_TAC[] THENL
       [USE_THEN "g" (MP_TAC o SPEC `x:B`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC];
        USE_THEN "pos" (MP_TAC o SPEC `x:B`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC]];
      ALL_TAC] THEN
    REMOVE_THEN "sum" MP_TAC THEN
    MP_TAC(ISPECL [`d:B->int`; `g:B->bool`; `Z:B->bool`] ISUM_UNION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Z" THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                  NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN g` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "g" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `isum g (d:B->int) = isum g (\q. --(&1))` SUBST1_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[] THEN
      REMOVE_THEN "g" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_CONST] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(g:B->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `~(Z:B->bool = {})` MP_TAC THENL
     [DISCH_THEN(fun th -> USE_THEN "zsum" (MP_TAC o REWRITE_RULE[th])) THEN
      ASM_REWRITE_TAC[ISUM_CLAUSES; INT_OF_NUM_EQ] THEN
      ASM_ARITH_TAC;
      EXPAND_TAC "Z" THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]];
    ALL_TAC] THEN
  X_GEN_TAC `p:B` THEN DISCH_TAC THEN
  ABBREV_TAC `C = IMAGE ((h:B->B->B) p) g` THEN
  SUBGOAL_THEN `!x:B. x IN C ==> d x = (d:B->int) p` (LABEL_TAC "cval") THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:B` THEN DISCH_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(C:B->bool) SUBSET Z` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "cval" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum C (d:B->int) = &(CARD(g:B->bool)) * d p`
  (LABEL_TAC "csum") THENL
   [EXPAND_TAC "C" THEN
    MP_TAC(ISPECL [`(h:B->B->B) p`; `d:B->int`; `g:B->bool`] ISUM_IMAGE) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:B`; `q':B`] THEN STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN EXISTS_TAC `p:B` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS `isum g (\q:B. (d:B->int) p)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:B` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN USE_THEN "inv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ISUM_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= isum (Z DIFF C) (d:B->int)` ASSUME_TAC THENL
   [MATCH_MP_TAC ISUM_POS_LE THEN EXPAND_TAC "Z" THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:B->int`; `Z:B->bool`; `C:B->bool`] ISUM_DIFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&(CARD(g:B->bool)):int`; `(d:B->int) p`;
                 `isum (Z DIFF C) (d:B->int)`]
   (INT_ARITH `!N:int e:int r:int.
                 &1 <= N /\ &1 <= e /\ &0 <= r /\ r = N - N * e /\
                 &0 <= (N - &1) * (e - &1) ==> e = &1 /\ r = &0`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ASM_INT_ARITH_TAC;
      MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_INT_ARITH_TAC]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `!x:B. &0 < (d:B->int) x ==> x IN C` (LABEL_TAC "zc") THENL
   [MP_TAC(ISPECL [`d:B->int`; `Z DIFF C:B->bool`] ISUM_POS_EQ_0) THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN ANTS_TAC THENL
     [EXPAND_TAC "Z" THEN REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "Z" THEN REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
    MESON_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN g` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~((x:B) IN C)` (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_TAC THEN REMOVE_THEN "cval" (MP_TAC o SPEC `x:B`) THEN
      REMOVE_THEN "g" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      REMOVE_THEN "g" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC];
    ASM_CASES_TAC `(x:B) IN C` THEN ASM_REWRITE_TAC[] THENL
     [REMOVE_THEN "cval" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      REMOVE_THEN "zc" (MP_TAC o SPEC `x:B`) THEN
      REMOVE_THEN "pos" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Sums in an abelian group: a constant summed over a finite set, and the    *)
(* sum of the divisor (x + g) - (g) for a finite subgroup g and x outside g. *)
(* ------------------------------------------------------------------------- *)

let VKY_GROUP_SUM_COSET = prove
 (`!G g (x:A) d.
        abelian_group G /\ g subgroup_of G /\ FINITE g /\
        x IN group_carrier G /\ ~(x IN g) /\
        (!p. d p = (if p IN IMAGE (group_mul G x) g then &1 else &0) -
                   (if p IN g then &1 else &0))
        ==> group_sum G {p | ~(d p = &0)} (\p. group_zpow G p (d p)) =
            group_pow G x (CARD g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `C = IMAGE (group_mul G (x:A)) g` THEN
  SUBGOAL_THEN `(g:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(C:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(C:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p:A. p IN C ==> ~(p IN g)` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:A` THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC `~((x:A) IN g)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `x = group_mul G (group_mul G x q) (group_inv G (q:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ASM_MESON_TAC[subgroup_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN `{p:A | ~((d:A->int) p = &0)} = C UNION g` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN X_GEN_TAC `p:A` THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(p:A) IN C` THENL
     [SUBGOAL_THEN `~((p:A) IN g)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      ASM_CASES_TAC `(p:A) IN g` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (C UNION g)
      (\p:A. group_mul G (if p IN C then p else group_id G)
                         (if p IN g then group_inv G p else group_id G))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:A` THEN
    REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `~((p:A) IN g) /\ p IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_MUL_RID];
      SUBGOAL_THEN `~((p:A) IN C) /\ p IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GROUP_MUL_LID; GROUP_INV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `C UNION g:A->bool`;
                 `\p:A. if p IN C then p else group_id G`;
                 `\p:A. if p IN g then group_inv G p else group_id G`]
    ABELIAN_GROUP_SUM_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_UNION] THEN
    X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_sum G (C UNION g) (\p:A. if p IN C then p else group_id G) =
    group_sum G C (\p. p) /\
    group_sum G (C UNION g)
      (\p:A. if p IN g then group_inv G p else group_id G) =
    group_sum G g (\p. group_inv G p)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `C UNION g:A->bool`; `C:A->bool`;
                     `\p:A. if p IN C then p else group_id G`]
        GROUP_SUM_SUPERSET);
      MP_TAC(ISPECL [`G:A group`; `C UNION g:A->bool`; `g:A->bool`;
                     `\p:A. if p IN g then group_inv G p else group_id G`]
        GROUP_SUM_SUPERSET)] THEN
    REWRITE_TAC[SUBSET_UNION] THEN SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum G C (\p:A. p) = group_sum G g (\q. group_mul G x q)`
  SUBST1_TAC THENL
   [EXPAND_TAC "C" THEN
    MP_TAC(ISPECL [`G:A group`; `group_mul G (x:A)`; `\p:A. p`; `g:A->bool`]
      GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(u:A) IN group_carrier G /\ v IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[GROUP_MUL_LCANCEL];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `\q:A. (x:A)`; `\q:A. q`]
    ABELIAN_GROUP_SUM_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `\p:A. p`]
    ABELIAN_GROUP_SUM_INV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_CONST] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_SUM; GROUP_INV;
               GROUP_MUL_RINV; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* A g-invariant function whose poles are exactly simple poles at the points *)
(* of g has a zero, and each zero P has divisor (P + g) - (g), so by Abel's  *)
(* theorem #g P = O.                                                         *)
(* ------------------------------------------------------------------------- *)

let VKY_ZERO_TORSION = prove
 (`!f a1 a2 a3 a4 a6:A g w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q w = w) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p w) /\
        (!q. q IN g ==> ec_ford(f,a1,a2,a3,a4,a6) q w = --(&1))
        ==> (?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                 &0 < ec_ford(f,a1,a2,a3,a4,a6) p w) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                 &0 < ec_ford(f,a1,a2,a3,a4,a6) p w
                 ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (CARD g) =
                     NONE)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "pole")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!q. q IN g ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) q`
  (LABEL_TAC "gcurve") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "subgroup_of")) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN g` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "subgroup_of")) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `w:ecL`] EC_FDIV_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "div") (LABEL_TAC "deg")) THEN
  MP_TAC(ISPECL [`ec_fdiv(f:A ring,a1,a2,a3,a4,a6) w`; `g:(A#A)option->bool`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6)`] VKY_DIVISOR_SHAPE) THEN
  ANTS_TAC THENL
   [USE_THEN "div" (MP_TAC o REWRITE_RULE[ec_divisor]) THEN
    USE_THEN "deg" (MP_TAC o REWRITE_RULE[ec_divdeg]) THEN
    SIMP_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(NONE:(A#A)option) IN g` THEN SET_TAC[];
      X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
      REWRITE_TAC[ec_fdiv] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
      REWRITE_TAC[ec_fdiv] THEN COND_CASES_TAC THEN
      REWRITE_TAC[INT_LE_REFL] THEN USE_THEN "pos" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `q:(A#A)option`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` ASSUME_TAC THENL
       [UNDISCH_TAC `&0 < ec_fdiv(f:A ring,a1,a2,a3,a4,a6) w p` THEN
        REWRITE_TAC[ec_fdiv] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[INT_LT_REFL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `q:(A#A)option`; `w:ecL`] EC_FDIV_TRANS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `p:(A#A)option`) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC
       [`p:(A#A)option`; `q:(A#A)option`; `q':(A#A)option`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` ASSUME_TAC THENL
       [UNDISCH_TAC `&0 < ec_fdiv(f:A ring,a1,a2,a3,a4,a6) w p` THEN
        REWRITE_TAC[ec_fdiv] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[INT_LT_REFL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                     `q:(A#A)option`; `q':(A#A)option`] GROUP_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p0:(A#A)option`)
   (LABEL_TAC "shape")) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `p0:(A#A)option` THEN
    UNDISCH_TAC `&0 < ec_fdiv(f:A ring,a1,a2,a3,a4,a6) w p0` THEN
    REWRITE_TAC[ec_fdiv] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
  REMOVE_THEN "shape" (MP_TAC o SPEC `p:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ec_fdiv]; DISCH_TAC] THEN
  SUBGOAL_THEN `~((p:(A#A)option) IN g)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "pole" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < ec_ford(f:A ring,a1,a2,a3,a4,a6) p w` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_fdiv(f:A ring,a1,a2,a3,a4,a6) w`] EC_ABEL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_principal] THEN EXISTS_TAC `w:ecL` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_divsum] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->bool`;
                 `p:(A#A)option`; `ec_fdiv(f:A ring,a1,a2,a3,a4,a6) w`]
    VKY_GROUP_SUM_COSET) THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* For z g-invariant, not constant, with simple poles exactly on g, each     *)
(* z - a has the same properties.                                            *)
(* ------------------------------------------------------------------------- *)

let VKY_SHIFT = prove
 (`!f a1 a2 a3 a4 a6:A g z a.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        a IN ring_carrier f /\
        (!c. c IN ring_carrier f
             ==> ~(z = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (!q. q IN g ==> ec_ford(f,a1,a2,a3,a4,a6) q z = --(&1))
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a)) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!q. q IN g
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
                       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))) =
                     ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
                 ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                             (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                               (ec_fpoly(f,a1,a2,a3,a4,a6)
                                 (poly_const f a)))) /\
            (!q. q IN g
                 ==> ec_ford(f,a1,a2,a3,a4,a6) q
                       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))) =
                     --(&1))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nc") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "pole")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kappa") (LABEL_TAC "kin")) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!q. q IN g ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) q`
  (LABEL_TAC "gcurve") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "subgroup_of")) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)) =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6))`
  (LABEL_TAC "c0") THENL
   [USE_THEN "kappa" (MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` ASSUME_TAC THENL
   [USE_THEN "c0" (SUBST1_TAC o SYM) THEN USE_THEN "nc" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> (ec_ford(f,a1,a2,a3,a4,a6) p z < &0
             ==> ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))) =
                 ec_ford(f,a1,a2,a3,a4,a6) p z) /\
            (&0 <= ec_ford(f,a1,a2,a3,a4,a6) p z
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))))`
  (LABEL_TAC "ordw") THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    ASM_CASES_TAC `a = ring_0(f:A ring)` THENL
     [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `poly_const f a:(1->num)->A`] EC_FPOLY_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `a:A`] EC_FORD_CONST) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_CONST_EQ_0] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `p:(A#A)option`; `z:ecL`;
        `ring_neg (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))`]
        EC_FORD_ADD_LT) THEN
      ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; EC_FORD_NEG];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `p:(A#A)option`; `z:ecL`;
        `ring_neg (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))`]
        EC_FORD_ADD) THEN
      ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; EC_FORD_NEG] THEN
      REWRITE_TAC[GSYM ring_sub] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB] THEN
      UNDISCH_TAC `&0 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p z` THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB];
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`] EC_FTRANS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `a:A` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (CONJUNCT1 th)))) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    USE_THEN "ordw" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "ordw" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    USE_THEN "pole" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* z - a and z - b have no common zero for a <> b: their difference is a     *)
(* nonzero constant.                                                         *)
(* ------------------------------------------------------------------------- *)

let VKY_ZEROS_DISJOINT = prove
 (`!f a1 a2 a3 a4 a6:A p z a b.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(z = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a)) /\
        ~(z = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b)) /\
        &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))) /\
        &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b)))
        ==> a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kappa") (LABEL_TAC "kin")) THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `p:(A#A)option`;
    `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))`;
    `ring_neg (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b)))`]
    EC_FORD_ADD) THEN
  ASM_SIMP_TAC[RING_SUB; RING_NEG; RING_NEG_EQ_0; RING_SUB_EQ_0;
               EC_FORD_NEG] THEN
  REWRITE_TAC[GSYM ring_sub] THEN
  ASM_SIMP_TAC[RING_RULE
   `!r x y w:B. x IN ring_carrier r /\ y IN ring_carrier r /\
                w IN ring_carrier r
                ==> ring_sub r (ring_sub r x y) (ring_sub r x w) =
                    ring_sub r w y`] THEN
  USE_THEN "kappa" (MP_TAC o SPECL [`b:A`; `a:A`] o BETA_RULE o
    MATCH_MP RING_HOMOMORPHISM_SUB o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `poly_const f (ring_sub f b a):(1->num)->A`]
    EC_FPOLY_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `ring_sub f b a:A`] EC_FORD_CONST) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_CONST_EQ_0; RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `&0:int < x`) o concl))) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The key lemma: a g-invariant function with at most simple poles, all of   *)
(* them in g, is constant. Otherwise its poles are exactly simple poles on   *)
(* g, and a |-> (a zero of z - a) maps the infinite field injectively into   *)
(* the finite E[#g].                                                         *)
(* ------------------------------------------------------------------------- *)

let VELU_SIMPLE_POLES_CONSTANT = prove
 (`!f a1 a2 a3 a4 a6:A g z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (!p. p IN g ==> --(&1) <= ec_ford(f,a1,a2,a3,a4,a6) p z)
        ==> ?c. c IN ring_carrier f /\
                z = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "ge")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "nc" o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kappa") (LABEL_TAC "kin")) THEN
  SUBGOAL_THEN `!q. q IN g ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) q`
  (LABEL_TAC "gcurve") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "subgroup_of")) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN g` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "subgroup_of")) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` ASSUME_TAC THENL
   [USE_THEN "kappa" (SUBST1_TAC o SYM o BETA_RULE o
      MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    USE_THEN "nc" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN g ==> ec_ford(f:A ring,a1,a2,a3,a4,a6) q z =
                   ec_ford(f,a1,a2,a3,a4,a6) NONE z`
  (LABEL_TAC "same") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `q:(A#A)option`; `z:ecL`]
      EC_FORD_TRANS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ec_curve]; ALL_TAC] THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_add];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE z = --(&1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `!x:int. --(&1) <= x /\ ~(&0 <= x) ==> x = --(&1)`) THEN
    CONJ_TAC THENL
     [USE_THEN "ge" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `z:ecL`] EC_FORD_CONSTANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(p:(A#A)option) IN g` THENL
       [USE_THEN "same" (MP_TAC o SPEC `p:(A#A)option`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "nc" (MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN g ==> ec_ford(f:A ring,a1,a2,a3,a4,a6) q z = --(&1)`
  (LABEL_TAC "pole") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "same" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "same" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier f
        ==> ?P. ec_curve(f:A ring,a1,a2,a3,a4,a6) P /\
                &0 < ec_ford(f,a1,a2,a3,a4,a6) P
                       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))) /\
                group_pow (ec_group(f,a1,a2,a3,a4,a6)) P
                          (CARD(g:(A#A)option->bool)) = NONE`
  MP_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `z:ecL`; `a:A`] VKY_SHIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`;
                   `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))`]
      VKY_ZERO_TORSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->(A#A)option` (LABEL_TAC "P") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `FINITE(ring_carrier(f:A ring))` MP_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPEC `f:A ring` ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE) THEN
    ASM_REWRITE_TAC[INFINITE] THEN CONV_TAC TAUT] THEN
  MP_TAC(ISPECL [`P:A->(A#A)option`; `ring_carrier(f:A ring)`]
    FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
    USE_THEN "P" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "P" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `(P:A->(A#A)option) a`; `z:ecL`; `a:A`; `b:A`]
      VKY_ZEROS_DISJOINT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                   group_pow (ec_group(f,a1,a2,a3,a4,a6)) p
                             (CARD(g:(A#A)option->bool)) = NONE}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `CARD(g:(A#A)option->bool)`] EC_TORSION_CARD_LE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `NONE:(A#A)option` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "P" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The curve E/G is nonsingular.                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Roots over an algebraically closed field: a cubic with zero               *)
(* discriminant has a double root (characteristic not 2).                    *)
(* ------------------------------------------------------------------------- *)

let VNS_CUBIC_ROOT = prove
 (`!f:A ring b c d.
        algebraically_closed_field f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_pow f x 3)
                  (ring_add f (ring_mul f b (ring_pow f x 2))
                    (ring_add f (ring_mul f c x) d)) = ring_0 f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_polynomial f (poly_pow f (poly_var f one) 2:(1->num)->A) /\
    ring_polynomial f (poly_pow f (poly_var f one) 3:(1->num)->A) /\
    ring_polynomial f
     (poly_mul f (poly_const f b) (poly_pow f (poly_var f one) 2):
      (1->num)->A) /\
    ring_polynomial f
     (poly_mul f (poly_const f c) (poly_var f one):(1->num)->A) /\
    ring_polynomial f
     (poly_add f (poly_mul f (poly_const f c) (poly_var f one))
                 (poly_const f d):(1->num)->A) /\
    ring_polynomial f
     (poly_add f (poly_mul f (poly_const f b) (poly_pow f (poly_var f one) 2))
       (poly_add f (poly_mul f (poly_const f c) (poly_var f one))
                   (poly_const f d)):(1->num)->A) /\
    ring_polynomial f
     (poly_add f (poly_pow f (poly_var f one) 3)
       (poly_add f
         (poly_mul f (poly_const f b) (poly_pow f (poly_var f one) 2))
         (poly_add f (poly_mul f (poly_const f c) (poly_var f one))
                     (poly_const f d))):(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC RING_POLYNOMIAL_ADD ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_MUL ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_POW) THEN TRY CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `poly_add f (poly_pow f (poly_var f one) 3)
     (poly_add f (poly_mul f (poly_const f b) (poly_pow f (poly_var f one) 2))
       (poly_add f (poly_mul f (poly_const f c) (poly_var f one))
                   (poly_const f d))):(1->num)->A` o
   CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_REWRITE_TAC[IN_POLY_RING_UNIV] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `3 <= n ==> ~(n:num = 0)`) THEN
    MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `3:num` THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_VARPOW; COEFF_POLY_LMUL;
                 COEFF_POLY_VAR; COEFF_POLY_CONST; RING_POWERSERIES_VAR;
                 RING_POWERSERIES_POW; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0; RING_1;
                 FIELD_NONTRIVIAL];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_MUL;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_CONST;
                 RING_POLYNOMIAL_VAR]]);;
let VNS_CUBIC_FACTOR_ID = prove
 (`!f:A ring b c d r.
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        r IN ring_carrier f /\
        ring_add f (ring_pow f r 3)
          (ring_add f (ring_mul f b (ring_pow f r 2))
            (ring_add f (ring_mul f c r) d)) = ring_0 f
        ==> ring_add f
             (ring_sub f
               (ring_sub f
                 (ring_sub f (ring_mul f (ring_pow f b 2) (ring_pow f c 2))
                             (ring_mul f (ring_of_num f 4) (ring_pow f c 3)))
                 (ring_mul f (ring_of_num f 4)
                             (ring_mul f (ring_pow f b 3) d)))
               (ring_mul f (ring_of_num f 27) (ring_pow f d 2)))
             (ring_mul f (ring_of_num f 18) (ring_mul f b (ring_mul f c d))) =
            ring_mul f
             (ring_sub f (ring_pow f (ring_add f b r) 2)
               (ring_mul f (ring_of_num f 4)
                 (ring_add f c (ring_add f (ring_mul f b r)
                                           (ring_pow f r 2)))))
             (ring_pow f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f r 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f b r))
                             c))
               2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `d = ring_neg f (ring_add f (ring_pow f r 3)
          (ring_add f (ring_mul f b (ring_pow f r 2))
                      (ring_mul f c r))):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_add f (ring_pow f r 3)
        (ring_add f (ring_mul f b (ring_pow f r 2))
          (ring_add f (ring_mul f c r) d)) = ring_0 (f:A ring)` THEN
    RING_TAC;
    RING_TAC]);;

let VNS_CUBIC_DOUBLE_ID = prove
 (`!f:A ring b c d r h.
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        r IN ring_carrier f /\ h IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f /\
        ring_add f (ring_pow f r 3)
          (ring_add f (ring_mul f b (ring_pow f r 2))
            (ring_add f (ring_mul f c r) d)) = ring_0 f
        ==> ring_add f
             (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_neg f (ring_mul f (ring_add f b r) h)) 2))
             (ring_add f
               (ring_mul f (ring_of_num f 2)
                 (ring_mul f b (ring_neg f (ring_mul f (ring_add f b r) h))))
               c) =
            ring_mul f (ring_neg f (ring_pow f h 2))
             (ring_sub f (ring_pow f (ring_add f b r) 2)
               (ring_mul f (ring_of_num f 4)
                 (ring_add f c (ring_add f (ring_mul f b r)
                                           (ring_pow f r 2))))) /\
            ring_add f
             (ring_pow f (ring_neg f (ring_mul f (ring_add f b r) h)) 3)
             (ring_add f
               (ring_mul f b
                 (ring_pow f (ring_neg f (ring_mul f (ring_add f b r) h)) 2))
               (ring_add f
                 (ring_mul f c (ring_neg f (ring_mul f (ring_add f b r) h)))
                 d)) =
            ring_mul f
             (ring_mul f (ring_add f (ring_mul f (ring_add f b r) h) r)
                         (ring_pow f h 2))
             (ring_sub f (ring_pow f (ring_add f b r) 2)
               (ring_mul f (ring_of_num f 4)
                 (ring_add f c (ring_add f (ring_mul f b r)
                                           (ring_pow f r 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `d = ring_neg f (ring_add f (ring_pow f r 3)
          (ring_add f (ring_mul f b (ring_pow f r 2))
                      (ring_mul f c r))):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_add f (ring_pow f r 3)
        (ring_add f (ring_mul f b (ring_pow f r 2))
          (ring_add f (ring_mul f c r) d)) = ring_0 (f:A ring)` THEN
    RING_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul f (ring_of_num f 2) h = ring_1 (f:A ring)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_TAC THEN CONJ_TAC THEN RING_TAC);;

let VNS_CUBIC_FACTOR = prove
 (`!f:A ring b c d r.
        integral_domain f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        r IN ring_carrier f /\
        ring_add f (ring_pow f r 3)
          (ring_add f (ring_mul f b (ring_pow f r 2))
            (ring_add f (ring_mul f c r) d)) = ring_0 f /\
        ring_add f
         (ring_sub f
           (ring_sub f
             (ring_sub f (ring_mul f (ring_pow f b 2) (ring_pow f c 2))
                         (ring_mul f (ring_of_num f 4) (ring_pow f c 3)))
             (ring_mul f (ring_of_num f 4)
                         (ring_mul f (ring_pow f b 3) d)))
           (ring_mul f (ring_of_num f 27) (ring_pow f d 2)))
         (ring_mul f (ring_of_num f 18) (ring_mul f b (ring_mul f c d))) =
        ring_0 f
        ==> ring_sub f (ring_pow f (ring_add f b r) 2)
              (ring_mul f (ring_of_num f 4)
                (ring_add f c (ring_add f (ring_mul f b r)
                                          (ring_pow f r 2)))) =
            ring_0 f \/
            ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f r 2))
              (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f b r))
                          c) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`; `r:A`]
    VNS_CUBIC_FACTOR_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  SUBGOAL_THEN
   `(ring_sub f (ring_pow f (ring_add f b r) 2)
      (ring_mul f (ring_of_num f 4)
        (ring_add f c (ring_add f (ring_mul f b r) (ring_pow f r 2)))):A)
    IN ring_carrier f /\
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f r 2))
      (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f b r)) c):A)
    IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW;
               ARITH_EQ]);;

let VNS_CUBIC_DOUBLE_ROOT = prove
 (`!f:A ring b c d.
        algebraically_closed_field f /\ ~(ring_char f = 2) /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        ring_add f
         (ring_sub f
           (ring_sub f
             (ring_sub f (ring_mul f (ring_pow f b 2) (ring_pow f c 2))
                         (ring_mul f (ring_of_num f 4) (ring_pow f c 3)))
             (ring_mul f (ring_of_num f 4)
                         (ring_mul f (ring_pow f b 3) d)))
           (ring_mul f (ring_of_num f 27) (ring_pow f d 2)))
         (ring_mul f (ring_of_num f 18) (ring_mul f b (ring_mul f c d))) =
        ring_0 f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                  (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f b x))
                              c) = ring_0 f /\
                ring_add f (ring_pow f x 3)
                  (ring_add f (ring_mul f b (ring_pow f x 2))
                    (ring_add f (ring_mul f c x) d)) = ring_0 f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "disc")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `f:A ring` FIELD_TWO_NZ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`] RING_INV) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  SPEC_TAC(`ring_inv f (ring_of_num f 2):A`,`h:A`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`] VNS_CUBIC_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`; `r:A`]
    VNS_CUBIC_FACTOR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `ring_neg f (ring_mul f (ring_add f b r) h):A` THEN
    MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`; `d:A`; `r:A`; `h:A`]
      VNS_CUBIC_DOUBLE_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC RING_MUL_RZERO THEN RING_CARRIER_TAC;
      MATCH_MP_TAC RING_MUL_RZERO THEN RING_CARRIER_TAC];
    EXISTS_TAC `r:A` THEN ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* A singular point from a zero discriminant, odd characteristic:            *)
(* complete the square with h = 1/2.                                         *)
(* ------------------------------------------------------------------------- *)

let VNS_SING_FROM_EQS = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f /\
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x)) a4))
         (ring_mul f a1 y) = ring_0 f /\
        ring_sub f
         (ring_add f (ring_pow f x 3)
           (ring_add f (ring_mul f a2 (ring_pow f x 2))
                       (ring_add f (ring_mul f a4 x) a6)))
         (ring_add f (ring_pow f y 2)
           (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y))) =
        ring_0 f
        ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
            ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "x")
    (LABEL_TAC "c"))) THEN
  REWRITE_TAC[ec_points; ec_curve] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ b ==> a /\ ~(a /\ ~b)`) THEN CONJ_TAC THENL
   [REMOVE_THEN "c" MP_TAC; REMOVE_THEN "x" MP_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let VNS_SING_ODD_DISC = prove
 (`!f:A ring a1 a2 a3 a4 a6 h b c d.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ h IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f /\
        b = ring_add f a2 (ring_mul f (ring_pow f a1 2) (ring_pow f h 2)) /\
        c = ring_add f a4 (ring_mul f (ring_mul f a1 a3) h) /\
        d = ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2))
        ==> ring_add f
             (ring_sub f
               (ring_sub f
                 (ring_sub f (ring_mul f (ring_pow f b 2) (ring_pow f c 2))
                             (ring_mul f (ring_of_num f 4) (ring_pow f c 3)))
                 (ring_mul f (ring_of_num f 4)
                             (ring_mul f (ring_pow f b 3) d)))
               (ring_mul f (ring_of_num f 27) (ring_pow f d 2)))
             (ring_mul f (ring_of_num f 18) (ring_mul f b (ring_mul f c d))) =
            ring_mul f (ec_disc(f,a1,a2,a3,a4,a6)) (ring_pow f h 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let VNS_SING_ODD_ID = prove
 (`!f:A ring a1 a2 a3 a4 a6 h b c d x.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ h IN ring_carrier f /\
        x IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f /\
        b = ring_add f a2 (ring_mul f (ring_pow f a1 2) (ring_pow f h 2)) /\
        c = ring_add f a4 (ring_mul f (ring_mul f a1 a3) h) /\
        d = ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2))
        ==> ring_add f
             (ring_mul f (ring_of_num f 2)
               (ring_neg f (ring_mul f (ring_add f (ring_mul f a1 x) a3) h)))
             (ring_add f (ring_mul f a1 x) a3) = ring_0 f /\
            ring_sub f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
               (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                           a4))
             (ring_mul f a1
               (ring_neg f (ring_mul f (ring_add f (ring_mul f a1 x) a3) h))) =
            ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
              (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f b x)) c) /\
            ring_sub f
             (ring_add f (ring_pow f x 3)
               (ring_add f (ring_mul f a2 (ring_pow f x 2))
                           (ring_add f (ring_mul f a4 x) a6)))
             (ring_add f
               (ring_pow f
                 (ring_neg f (ring_mul f (ring_add f (ring_mul f a1 x) a3) h))
                 2)
               (ring_add f
                 (ring_mul f a1
                   (ring_mul f x
                     (ring_neg f
                       (ring_mul f (ring_add f (ring_mul f a1 x) a3) h))))
                 (ring_mul f a3
                   (ring_neg f
                     (ring_mul f (ring_add f (ring_mul f a1 x) a3) h))))) =
            ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f b (ring_pow f x 2))
                (ring_add f (ring_mul f c x) d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let VNS_SING_ODD = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\ ~(ring_char f = 2) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> ?x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                  ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `f:A ring` FIELD_TWO_NZ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`] RING_INV) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  SPEC_TAC(`ring_inv f (ring_of_num f 2):A`,`h:A`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_add f a2 (ring_mul f (ring_pow f a1 2) (ring_pow f h 2)):A`;
    `ring_add f a4 (ring_mul f (ring_mul f a1 a3) h):A`;
    `ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2)):A`]
   VNS_CUBIC_DOUBLE_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC;
                           RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `h:A`;
      `ring_add f a2 (ring_mul f (ring_pow f a1 2) (ring_pow f h 2)):A`;
      `ring_add f a4 (ring_mul f (ring_mul f a1 a3) h):A`;
      `ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2)):A`]
     VNS_SING_ODD_DISC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`x:A`;
    `ring_neg f (ring_mul f (ring_add f (ring_mul f a1 x) a3) h):A`] THEN
  MATCH_MP_TAC VNS_SING_FROM_EQS THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `h:A`;
    `ring_add f a2 (ring_mul f (ring_pow f a1 2) (ring_pow f h 2)):A`;
    `ring_add f a4 (ring_mul f (ring_mul f a1 a3) h):A`;
    `ring_add f a6 (ring_mul f (ring_pow f a3 2) (ring_pow f h 2)):A`;
    `x:A`] VNS_SING_ODD_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC);;
(* ------------------------------------------------------------------------- *)
(* Characteristic 2: a1 = 0 forces a3 = 0 (Delta = a3^4) and the point       *)
(* comes from square roots; otherwise Delta = a1^6 times the curve           *)
(* equation at (-a3/a1, (3x^2 + 2 a2 x + a4)/a1).                            *)
(* ------------------------------------------------------------------------- *)

let VNS_CHAR2_TWO = prove
 (`!f:A ring. ring_char f = 2 ==> ring_of_num f 2 = ring_0 f`,
  SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]);;

let VNS_POW_MUL_EQ_0 = prove
 (`!f:A ring a x n.
        integral_domain f /\ a IN ring_carrier f /\ x IN ring_carrier f /\
        ~(a = ring_0 f) /\ ring_mul f (ring_pow f a n) x = ring_0 f
        ==> x = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_mul f (ring_pow f a n) x = ring_0 (f:A ring)` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW]);;

let VNS_CHAR2_DISC_A = prove
 (`!f:A ring a2 a3 a4 a6.
        a2 IN ring_carrier f /\ a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\ ring_of_num f 2 = ring_0 f
        ==> ec_disc(f,ring_0 f,a2,a3,a4,a6) = ring_pow f a3 4`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let VNS_CHAR2_SING_A = prove
 (`!f:A ring a2 a4 a6 x y.
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        ring_add f (ring_pow f x 2) (ring_mul f (ring_0 f) x) =
        ring_neg f a4 /\
        ring_add f (ring_pow f y 2) (ring_mul f (ring_0 f) y) =
        ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                      (ring_add f (ring_mul f a4 x) a6))
        ==> ec_curve(f,ring_0 f,a2,ring_0 f,a4,a6) (SOME(x,y)) /\
            ~ec_points(f,ring_0 f,a2,ring_0 f,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "two")
   (CONJUNCTS_THEN2 (LABEL_TAC "X") (LABEL_TAC "Y"))) THEN
  SUBGOAL_THEN `a4 = ring_neg f (ring_pow f x 2):A` SUBST_ALL_TAC THENL
   [REMOVE_THEN "X" MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC VNS_SING_FROM_EQS THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THENL
   [REMOVE_THEN "Y" (K ALL_TAC) THEN RING_TAC;
    REMOVE_THEN "Y" (K ALL_TAC) THEN RING_TAC;
    REMOVE_THEN "two" (K ALL_TAC) THEN REMOVE_THEN "Y" MP_TAC THEN
    RING_TAC]);;

let VNS_CHAR2_DISC_B = prove
 (`!f:A ring a1 a2 a3 a4 a6 x y.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        a3 = ring_neg f (ring_mul f x a1) /\
        a4 = ring_sub f
              (ring_sub f (ring_mul f y a1)
                          (ring_mul f (ring_of_num f 2) (ring_mul f x a2)))
              (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
        ==> ec_disc(f,a1,a2,a3,a4,a6) =
            ring_mul f (ring_pow f a1 6)
             (ring_sub f
               (ring_add f (ring_pow f x 3)
                 (ring_add f (ring_mul f a2 (ring_pow f x 2))
                             (ring_add f (ring_mul f a4 x) a6)))
               (ring_add f (ring_pow f y 2)
                 (ring_add f (ring_mul f a1 (ring_mul f x y))
                             (ring_mul f a3 y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let VNS_CHAR2_SING_B = prove
 (`!f:A ring a1 a2 a3 a4 a6 x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\ ~(a1 = ring_0 f) /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f /\
        a3 = ring_neg f (ring_mul f x a1) /\
        a4 = ring_sub f
              (ring_sub f (ring_mul f y a1)
                          (ring_mul f (ring_of_num f 2) (ring_mul f x a2)))
              (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
        ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
            ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "two") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "disc") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_sub f
     (ring_add f (ring_pow f x 3)
       (ring_add f (ring_mul f a2 (ring_pow f x 2))
         (ring_add f
           (ring_mul f
             (ring_sub f
               (ring_sub f (ring_mul f y a1)
                 (ring_mul f (ring_of_num f 2) (ring_mul f x a2)))
               (ring_mul f (ring_of_num f 3) (ring_pow f x 2))) x)
           a6)))
     (ring_add f (ring_pow f y 2)
       (ring_add f (ring_mul f a1 (ring_mul f x y))
                   (ring_mul f (ring_neg f (ring_mul f x a1)) y))) =
    ring_0 (f:A ring)`
  (LABEL_TAC "c") THENL
   [MATCH_MP_TAC VNS_POW_MUL_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `6`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      FIRST_ASSUM ACCEPT_TAC;
      RING_CARRIER_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      TRANS_TAC EQ_TRANS
       `ec_disc(f,a1,a2,ring_neg f (ring_mul f x a1),
                ring_sub f
                 (ring_sub f (ring_mul f y a1)
                   (ring_mul f (ring_of_num f 2) (ring_mul f x a2)))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x 2)),
                a6):A` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VNS_CHAR2_DISC_B THEN
        ASM_REWRITE_TAC[];
        USE_THEN "disc" ACCEPT_TAC]];
    ALL_TAC] THEN
  REMOVE_THEN "disc" (K ALL_TAC) THEN
  MATCH_MP_TAC VNS_SING_FROM_EQS THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THENL
   [REMOVE_THEN "c" (K ALL_TAC) THEN RING_TAC;
    REMOVE_THEN "c" (K ALL_TAC) THEN REMOVE_THEN "two" (K ALL_TAC) THEN
    RING_TAC;
    REMOVE_THEN "two" (K ALL_TAC) THEN REMOVE_THEN "c" MP_TAC THEN
    RING_TAC]);;

let VNS_CHAR2_RT = prove
 (`!f:A ring a1 a2 a3 a4.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ ~(a1 = ring_0 f)
        ==> ?x y. x IN ring_carrier f /\ y IN ring_carrier f /\
                  a3 = ring_neg f (ring_mul f x a1) /\
                  a4 = ring_sub f
                        (ring_sub f (ring_mul f y a1)
                          (ring_mul f (ring_of_num f 2) (ring_mul f x a2)))
                        (ring_mul f (ring_of_num f 3) (ring_pow f x 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`] RING_INV) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f a1:A`,`w:A`) THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul f (ring_neg f a3) w:A` THEN
  EXISTS_TAC
   `ring_mul f
     (ring_add f
       (ring_add f a4 (ring_mul f (ring_of_num f 2)
                        (ring_mul f (ring_mul f (ring_neg f a3) w) a2)))
       (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_mul f (ring_neg f a3) w) 2))) w:A` THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC; RING_TAC]);;

let VNS_SING_CHAR2 = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> ?x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                  ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VNS_CHAR2_TWO) THEN
  ASM_CASES_TAC `a1 = ring_0 (f:A ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `a3 = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        VNS_CHAR2_DISC_A) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_neg f a4:A`]
      ALGCLOSED_QUADRATIC_ROOT) THEN
    ASM_SIMP_TAC[RING_0; RING_NEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ring_0 f:A`;
      `ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a2 (ring_pow f x 2))
                     (ring_add f (ring_mul f a4 x) a6)):A`]
      ALGCLOSED_QUADRATIC_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
    MATCH_MP_TAC VNS_CHAR2_SING_A THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`]
      VNS_CHAR2_RT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
    MATCH_MP_TAC VNS_CHAR2_SING_B THEN ASM_REWRITE_TAC[]]);;

let EC_DISC_ZERO_SINGULAR = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> ?x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                  ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
   [MATCH_MP_TAC VNS_SING_CHAR2; MATCH_MP_TAC VNS_SING_ODD] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Taylor expansion of a Weierstrass equation at a singular point:           *)
(* (v - al u)(v - be u) = u^3 for u = X - xs, v = Y - ys.                    *)
(* ------------------------------------------------------------------------- *)

let VNS_SINGULAR_POINT = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_add f (ring_pow f y 2)
          (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
        ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                      (ring_add f (ring_mul f a4 x) a6)) /\
        ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f /\
        ring_mul f a1 y =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x)) a4)`,
  REWRITE_TAC[ec_points; ec_curve] THEN CONV_TAC TAUT);;

let VNS_TAYLOR_RING = prove
 (`!r c1 c2 c3 c4 c6 xs ys al X Y:A.
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\ c3 IN ring_carrier r /\
        c4 IN ring_carrier r /\ c6 IN ring_carrier r /\
        xs IN ring_carrier r /\ ys IN ring_carrier r /\ al IN ring_carrier r /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\
        ring_add r (ring_pow r ys 2)
          (ring_add r (ring_mul r c1 (ring_mul r xs ys)) (ring_mul r c3 ys)) =
        ring_add r (ring_pow r xs 3)
          (ring_add r (ring_mul r c2 (ring_pow r xs 2))
                      (ring_add r (ring_mul r c4 xs) c6)) /\
        ring_add r (ring_mul r (ring_of_num r 2) ys)
                   (ring_add r (ring_mul r c1 xs) c3) = ring_0 r /\
        ring_mul r c1 ys =
        ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r xs 2))
          (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r c2 xs)) c4) /\
        ring_add r (ring_pow r al 2) (ring_mul r c1 al) =
        ring_add r (ring_mul r (ring_of_num r 3) xs) c2 /\
        ring_add r (ring_pow r Y 2)
          (ring_add r (ring_mul r c1 (ring_mul r X Y)) (ring_mul r c3 Y)) =
        ring_add r (ring_pow r X 3)
          (ring_add r (ring_mul r c2 (ring_pow r X 2))
                      (ring_add r (ring_mul r c4 X) c6))
        ==> ring_mul r
             (ring_sub r (ring_sub r Y ys) (ring_mul r al (ring_sub r X xs)))
             (ring_sub r (ring_sub r Y ys)
               (ring_mul r (ring_neg r (ring_add r c1 al))
                           (ring_sub r X xs))) =
            ring_pow r (ring_sub r X xs) 3`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s")
   (CONJUNCTS_THEN2 (LABEL_TAC "wy") (CONJUNCTS_THEN2 (LABEL_TAC "wx")
     (CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "c")))))  THEN
  SUBGOAL_THEN
   `c3 = ring_neg r (ring_add r (ring_mul r (ring_of_num r 2) ys)
                                (ring_mul r c1 xs)):A`
  SUBST_ALL_TAC THENL
   [REMOVE_THEN "wy" MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c2 = ring_sub r (ring_add r (ring_pow r al 2) (ring_mul r c1 al))
                    (ring_mul r (ring_of_num r 3) xs):A`
  SUBST_ALL_TAC THENL
   [REMOVE_THEN "al" MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c4 = ring_sub r (ring_mul r c1 ys)
          (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r xs 2))
            (ring_mul r (ring_of_num r 2)
              (ring_mul r
                (ring_sub r (ring_add r (ring_pow r al 2) (ring_mul r c1 al))
                            (ring_mul r (ring_of_num r 3) xs)) xs))):A`
  SUBST_ALL_TAC THENL
   [REMOVE_THEN "wx" MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "s" MP_TAC THEN REMOVE_THEN "c" MP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;
let VNS_TAYLOR = prove
 (`!r r' (h:A->B) a1 a2 a3 a4 a6 xs ys al X Y.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ al IN ring_carrier r /\
        ec_curve(r,a1,a2,a3,a4,a6) (SOME(xs,ys)) /\
        ~ec_points(r,a1,a2,a3,a4,a6) (SOME(xs,ys)) /\
        ring_add r (ring_pow r al 2) (ring_mul r a1 al) =
        ring_add r (ring_mul r (ring_of_num r 3) xs) a2 /\
        ec_curve(r',h a1,h a2,h a3,h a4,h a6) (SOME(X,Y))
        ==> ring_mul r'
             (ring_sub r' (ring_sub r' Y (h ys))
               (ring_mul r' (h al) (ring_sub r' X (h xs))))
             (ring_sub r' (ring_sub r' Y (h ys))
               (ring_mul r' (h (ring_neg r (ring_add r a1 al)))
                 (ring_sub r' X (h xs)))) =
            ring_pow r' (ring_sub r' X (h xs)) 3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `xs:A`; `ys:A`] VNS_SINGULAR_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_curve(r',(h:A->B) a1,h a2,h a3,h a4,h a6) (SOME(X:B,Y))` THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  USE_THEN "hom" (fun hth -> W(fun (asl,w) ->
    let eqs = filter (fun th -> is_eq(concl th) &&
                                type_of(lhand(concl th)) = `:A`)
                     (map snd asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(CONV_RULE(BINOP_CONV(TRY_CONV
       (RING_HOMOMORPHISM_IMAGE_CONV hth))) (AP_TERM `h:A->B` th))) eqs)) THEN
  USE_THEN "hom" (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV hth))) THEN
  MP_TAC(ISPECL [`r':B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `(h:A->B) xs`; `(h:A->B) ys`;
                 `(h:A->B) al`; `X:B`; `Y:B`] VNS_TAYLOR_RING) THEN
  ANTS_TAC THENL
   [USE_THEN "hom" (fun hth ->
      ASM_SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ]
        RING_HOMOMORPHISM_IN_CARRIER) hth]);
    DISCH_THEN ACCEPT_TAC]);;

let VNS_FIELD_QUOT = prove
 (`!r u v a b:A.
        field r /\ u IN ring_carrier r /\ v IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ ~(u = ring_0 r) /\
        ring_mul r (ring_sub r v (ring_mul r a u))
                   (ring_sub r v (ring_mul r b u)) = ring_pow r u 3
        ==> ring_mul r (ring_sub r (ring_div r v u) a)
                       (ring_sub r (ring_div r v u) b) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`] RING_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv r u:A`,`w:A`) THEN REPEAT STRIP_TAC THEN
  RING_TAC);;
(* ------------------------------------------------------------------------- *)
(* Orders of z - c for constants c, and of (z - al)(z - be).                 *)
(* ------------------------------------------------------------------------- *)

let VNS_KAPPA_NZ = prove
 (`!f a1 a2 a3 a4 a6 c:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ~(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) =
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_0 f))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[RING_0]]);;

let VNS_FORD_SUB_LT = prove
 (`!f a1 a2 a3 a4 a6:A p z c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) p z < &0 /\ c IN ring_carrier f
        ==> ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) =
            ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `c = ring_0 (f:A ring)` THENL
   [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC EC_FORD_ADD_LT THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; EC_FORD_NEG; EC_FORD_CONST;
               VNS_KAPPA_NZ]);;

let VNS_FORD_SUB_GE = prove
 (`!f a1 a2 a3 a4 a6:A p z c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z /\ c IN ring_carrier f /\
        ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
          ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                    (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `c = ring_0 (f:A ring)` THENL
   [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` THEN
  REWRITE_TAC[ring_sub] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:(A#A)option`;
    `z:ecL`;
    `ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))`]
   EC_FORD_ADD) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; EC_FORD_NEG; EC_FORD_CONST;
               VNS_KAPPA_NZ] THEN
  UNDISCH_TAC `&0 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p z` THEN
  INT_ARITH_TAC);;

let VNS_FORD_QUAD = prove
 (`!f a1 a2 a3 a4 a6:A p z al be.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ec_ford(f,a1,a2,a3,a4,a6) p z < &0
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al)))
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be)))) =
            &2 * ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `z:ecL`; `al:A`] VNS_FORD_SUB_LT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `z:ecL`; `be:A`] VNS_FORD_SUB_LT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:(A#A)option`;
    `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f al))`;
    `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f be))`]
   EC_FORD_MUL) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(K ALL_TAC) THEN INT_ARITH_TAC);;

let VNS_FORD_CONST_QUAD = prove
 (`!f a1 a2 a3 a4 a6:A al be c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al)))
           (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))) =
          ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) NONE
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al)))
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be)))) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun hth ->
    MP_TAC(BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hth
     `ring_mul f (ring_sub f c al) (ring_sub f c be):A`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC EC_FORD_CONST THEN ASM_REWRITE_TAC[ec_curve] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC
   `~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
        (poly_const f (ring_mul f (ring_sub f c al) (ring_sub f c be))) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_SIMP_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The key step: h = v / u would be a nonconstant G-invariant function       *)
(* with at most simple poles, all in G.                                      *)
(* ------------------------------------------------------------------------- *)

let VNS_CORE = prove
 (`!f a1 a2 a3 a4 a6:A g X Y xs ys al be.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        X IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        Y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(X = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!q. q IN g
             ==> ec_ftrans(f,a1,a2,a3,a4,a6) q X = X /\
                 ec_ftrans(f,a1,a2,a3,a4,a6) q Y = Y) /\
        (!p. p IN g ==> ec_ford(f,a1,a2,a3,a4,a6) p X = --(&2)) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p X) /\
        xs IN ring_carrier f /\ ys IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) Y
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ys)))
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
             (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f xs)))))
         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) Y
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ys)))
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
             (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f xs))))) =
        ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f xs))) 3
        ==> F`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 12 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "og") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "oo") MP_TAC) THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))
  THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gc") (K ALL_TAC))) THEN
  ABBREV_TAC
   `U = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) X
          (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f xs))` THEN
  ABBREV_TAC
   `V = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) Y
          (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f ys))` THEN
  DISCH_THEN(LABEL_TAC "eq") THEN
  SUBGOAL_THEN
   `U IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    V IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "V"] THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN g
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) q U = U /\
            ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q V = V`
  (LABEL_TAC "uvinv") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["U"; "V"] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o rhs o concl))) THEN
    REMOVE_THEN "inv" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`] VIN_FTRANS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN g
        ==> ~(U = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p U = --(&2)`
  (LABEL_TAC "ug") THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    REMOVE_THEN "og" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXPAND_TAC "U" THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `X:ecL`; `xs:A`] VNS_FORD_SUB_LT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(U = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))) /\
                ec_ford(f,a1,a2,a3,a4,a6) NONE U = --(&2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ug" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
        ==> &0 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p U`
  (LABEL_TAC "uo") THENL
   [X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    REMOVE_THEN "oo" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXPAND_TAC "U" THEN
    MATCH_MP_TAC VNS_FORD_SUB_GE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) V U` THEN
  SUBGOAL_THEN `z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
     (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al)))
     (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f be))) = U`
  (LABEL_TAC "zq") THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC VNS_FIELD_QUOT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `al:A`; `be:A`; `ring_0 f:A`] VNS_FORD_CONST_QUAD) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FKAPPA_CLAUSES) THEN
    ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
    UNDISCH_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f,a1,a2,a3,a4,a6) p /\
        ec_ford(f,a1,a2,a3,a4,a6) p z < &0
        ==> ec_ford(f:A ring,a1,a2,a3,a4,a6) p U =
            &2 * ec_ford(f,a1,a2,a3,a4,a6) p z`
  (LABEL_TAC "zo") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "zq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VNS_FORD_QUAD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `z:ecL`]
    VELU_SIMPLE_POLES_CONSTANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
      REMOVE_THEN "uvinv" (MP_TAC o SPEC `q:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `q:(A#A)option`] VIN_FTRANS) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXPAND_TAC "z" THEN ASM_SIMP_TAC[];
      X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
      REMOVE_THEN "uo" (MP_TAC o SPEC `p:(A#A)option`) THEN
      REMOVE_THEN "zo" (MP_TAC o SPEC `p:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
      REMOVE_THEN "ug" (MP_TAC o SPEC `p:(A#A)option`) THEN
      REMOVE_THEN "zo" (MP_TAC o SPEC `p:(A#A)option`) THEN
      REMOVE_THEN "gc" (MP_TAC o SPEC `p:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `al:A`; `be:A`; `c:A`] VNS_FORD_CONST_QUAD) THEN
  UNDISCH_TAC
   `z = ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)` THEN
  DISCH_THEN(SUBST_ALL_TAC) THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let VELU_NONSINGULAR = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ~(ec_disc(ec_velu(f,a1,a2,a3,a4,a6) g) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ec_velu_t(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_a4(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_a4; ec_velu_a6] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_DISC_ZERO_SINGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:A` (X_CHOOSE_THEN `ys:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `xs IN ring_carrier f /\ ys IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
               ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g) (SOME(xs,ys))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`;
                 `ring_add f (ring_mul f (ring_of_num f 3) xs) a2:A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gc") (K ALL_TAC))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
    `xs:A`; `ys:A`; `al:A`;
    `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`] VNS_TAYLOR)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC EC_FKAPPA THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `g:(A#A)option->bool`;
    `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`;
    `xs:A`; `ys:A`; `al:A`; `ring_neg f (ring_add f a1 al):A`] VNS_CORE) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC VELU_INVARIANT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
    ASM_SIMP_TAC[];
    RING_CARRIER_TAC]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_velu_iface;;
type_invention_error := ellport_velu_tie;;
