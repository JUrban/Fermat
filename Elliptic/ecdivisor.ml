(* ========================================================================= *)
(* Divisors and Abel's theorem on elliptic curves, and the Laurent           *)
(* expansion at O (Silverman, AEC III.3 and IV.1).                           *)
(*                                                                           *)
(* For E over an algebraically closed field:                                 *)
(* - a divisor (ec_divisor) is a finitely supported integer function on the  *)
(*   points of E, with degree ec_divdeg and sum ec_divsum in the group;      *)
(*   ec_fdiv E z is the divisor of a function z, from the orders ec_ford     *)
(*   of ecweil.ml, and ec_principal says that a divisor is one;              *)
(* - a function regular at every affine point lies in the coordinate ring    *)
(*   (EC_FORD_AFFINE_REGULAR), so a function whose only pole is at O, of     *)
(*   order at most n, is u(x) + v(x) y with 2 deg u <= n and                 *)
(*   2 deg v + 3 <= n (EC_FORD_POLE_O_BASIS);                                *)
(* - every divisor d is linearly equivalent to (S) + (deg d - 1)(O), with    *)
(*   S its sum (EC_DIVISOR_REDUCE, by line functions);                       *)
(* - Abel's theorem: d is principal iff its degree is 0 and its sum is O     *)
(*   (EC_ABEL); in particular (Q) - (O) is principal only for Q = O.         *)
(*                                                                           *)
(* Over any field:                                                           *)
(* - the power series w(t) of a general Weierstrass curve, the solution of   *)
(*   w = t^3 + a1 t w + a2 t^2 w + a3 w^2 + a4 t w^2 + a6 w^3 (ec_wgen),     *)
(*   and its first coefficients (EC_WGEN_LOW, Silverman IV.1.1(b));          *)
(* - Laurent series k((t)) as the fraction field of k[[t]]                   *)
(*   (laurent_field), with coefficients laurent_coeff for integer            *)
(*   exponents and the order laurent_ord;                                    *)
(* - the Laurent expansion at O: a k-linear embedding ec_laurent of the      *)
(*   function field into k((t)) with x |-> t/w and y |-> -1/w, under which   *)
(*   -x/y |-> t and the order at O is the t-order (EC_LAURENT,               *)
(*   EC_LAURENT_ORD); the coefficients of x and y up to t^4 and t^3          *)
(*   (EC_LAURENT_X, EC_LAURENT_Y, Silverman IV.1.1(a)).                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecweil.ml";;
needs "FLT/laurentfield.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecdivisor_iface = !the_interface;;
let ellport_ecdivisor_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Divisors, the series w(t), Laurent series and the expansion at O.         *)
(* ------------------------------------------------------------------------- *)

(* Type abbreviation for elements of the function field, removed at the end *)
(* of the file.                                                              *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Divisors: finitely supported integer functions on the points of E, their  *)
(* degree and their sum in the group, and the divisor of a function.         *)
(* ------------------------------------------------------------------------- *)

let ec_divisor = define
 `ec_divisor(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (d:(A#A)option->int) <=>
        FINITE {p | ~(d p = &0)} /\
        !p. ~(d p = &0) ==> ec_curve(f,a1,a2,a3,a4,a6) p`;;

let ec_divdeg = define
 `ec_divdeg (d:(A#A)option->int) = isum {p | ~(d p = &0)} d`;;

let ec_divsum = define
 `ec_divsum(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (d:(A#A)option->int) =
        group_sum (ec_group(f,a1,a2,a3,a4,a6)) {p | ~(d p = &0)}
                  (\p. group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p (d p))`;;

let ec_fdiv = define
 `ec_fdiv(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (z:ecL) =
        \p. if ec_curve(f,a1,a2,a3,a4,a6) p
            then ec_ford(f,a1,a2,a3,a4,a6) p z else &0`;;

let ec_principal = define
 `ec_principal(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (d:(A#A)option->int) <=>
        ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_fdiv(f,a1,a2,a3,a4,a6) z = d`;;

(* ------------------------------------------------------------------------- *)
(* The series w(t) of a general Weierstrass curve: with t = -x/y and         *)
(* w = -1/y, w = t^3 + a1 t w + a2 t^2 w + a3 w^2 + a4 t w^2 + a6 w^3        *)
(* (Silverman IV.1). The iteration w_0 = 0, w_(n+1) = f(t,w_n) fixes the     *)
(* coefficient of t^j from w_j on.                                           *)
(* ------------------------------------------------------------------------- *)

let ec_wgform = define
 `ec_wgform (R:B ring) (a1:B) a2 a3 a4 a6 t w =
        ring_add R (ring_pow R t 3)
         (ring_add R (ring_mul R a1 (ring_mul R t w))
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R t 2) w))
           (ring_add R (ring_mul R a3 (ring_pow R w 2))
            (ring_add R (ring_mul R a4 (ring_mul R t (ring_pow R w 2)))
                        (ring_mul R a6 (ring_pow R w 3))))))`;;

let ec_wgen_iter = define
 `(ec_wgen_iter (k:A ring) a1 a2 a3 a4 a6 0 = poly_0 k) /\
  (ec_wgen_iter k a1 a2 a3 a4 a6 (SUC n) =
     ec_wgform (powser_ring k (:1)) (poly_const k a1) (poly_const k a2)
               (poly_const k a3) (poly_const k a4) (poly_const k a6)
               (poly_var k one) (ec_wgen_iter k a1 a2 a3 a4 a6 n))`;;

let ec_wgen = define
 `ec_wgen (k:A ring) a1 a2 a3 a4 a6 =
        \m:1->num. ec_wgen_iter k a1 a2 a3 a4 a6 (m one) m`;;

(* ------------------------------------------------------------------------- *)
(* The Laurent expansion at O: the k-linear embedding of the function field  *)
(* with x |-> t / w(t) and y |-> -1 / w(t).                                  *)
(* ------------------------------------------------------------------------- *)

let ec_laurent = define
 `ec_laurent(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        @l. ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),laurent_field f) l /\
            (!c. c IN ring_carrier f
                 ==> l(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     laurent_embed f (poly_const f c)) /\
            l(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
            ring_div (laurent_field f) (laurent_t f)
                     (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)) /\
            l(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
            ring_neg (laurent_field f)
              (ring_inv (laurent_field f)
                        (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)))`;;

(* ------------------------------------------------------------------------- *)
(* Functions regular on the affine part, and functions with poles only       *)
(* at O.                                                                     *)
(* ------------------------------------------------------------------------- *)

let DVA_NORM_RING = prove
 (`!r x a1 a2 a3 a4 a6 x0 y0 c d:B.
        x IN ring_carrier r /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x0 IN ring_carrier r /\ y0 IN ring_carrier r /\
        ring_add r (ring_pow r y0 2)
          (ring_add r (ring_mul r a1 (ring_mul r x0 y0)) (ring_mul r a3 y0)) =
        ring_add r (ring_pow r x0 3)
          (ring_add r (ring_mul r a2 (ring_pow r x0 2))
                      (ring_add r (ring_mul r a4 x0) a6)) /\
        ring_sub r (ring_mul r a1 y0)
          (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
            (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))
                        a4)) = c /\
        ring_add r (ring_mul r (ring_of_num r 2) x0) a2 = d
        ==> ring_sub r
             (ring_sub r (ring_pow r (ring_sub r (ring_0 r) y0) 2)
               (ring_mul r (ring_add r (ring_mul r a1 x) a3)
                 (ring_mul r (ring_sub r (ring_0 r) y0)
                             (ring_sub r (ring_1 r) (ring_0 r)))))
             (ring_mul r
               (ring_add r (ring_pow r x 3)
                 (ring_add r (ring_mul r a2 (ring_pow r x 2))
                   (ring_add r (ring_mul r a4 x) a6)))
               (ring_pow r (ring_sub r (ring_1 r) (ring_0 r)) 2)) =
            ring_mul r (ring_pow r (ring_sub r x x0) 1)
              (ring_sub r c (ring_mul r (ring_sub r x x0) (ring_add r x d)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM
   (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  RING_TAC);;

let DVA_NORM_YMINUS = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ring_add f (ring_mul f (ring_of_num f 2) y0)
                   (ring_add f (ring_mul f a1 x0) a3) = ring_0 f
        ==> ?w. w IN ring_carrier(poly_ring f (:1)) /\
                ~(poly_eval f w x0 = ring_0 f) /\
                quadratic_norm (poly_ring f (:1))
                  (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
                  (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                     (ec_Y f) (ec_const f y0)) =
                poly_mul f
                  (poly_pow f (poly_sub f (poly_var f one)
                                          (poly_const f x0)) 1) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_points(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` MP_TAC THENL
   [ASM_SMT_TAC[EC_SINGULAR_DISC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_points] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul f a1 y0 IN ring_carrier f /\
    ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))
                     (a4:A)) IN ring_carrier f /\
    ring_add f (ring_mul f (ring_of_num f 2) x0) (a2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub f (ring_mul f a1 y0)
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))
                     (a4:A))) = ring_0 f) /\
    ring_sub f (ring_mul f a1 y0)
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))
                     (a4:A))) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB]; ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_sub f (ring_mul f a1 y0)
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
            (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))
                        (a4:A)))` THEN
  ABBREV_TAC `d = ring_add f (ring_mul f (ring_of_num f 2) x0) (a2:A)` THEN
  EXISTS_TAC
   `poly_sub f (poly_const f c)
      (poly_mul f (poly_sub f (poly_var f one) (poly_const f x0))
                  (poly_add f (poly_var f one) (poly_const f d))):
    (1->num)->A` THEN
  SUBGOAL_THEN
   `ring_polynomial f (poly_var f one:(1->num)->A) /\
    ring_polynomial f (poly_const f x0:(1->num)->A) /\
    ring_polynomial f (poly_const f c:(1->num)->A) /\
    ring_polynomial f (poly_const f d:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_POLY_RING_UNIV] THEN
    REPEAT((MATCH_MP_TAC RING_POLYNOMIAL_SUB ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_MUL ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_ADD) THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_ADD; POLY_EVAL_CONST;
                 POLY_EVAL_VAR; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD;
                 RING_POLYNOMIAL_MUL; RING_SUB_REFL; RING_MUL_LZERO;
                 RING_ADD; RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_coordinate_ring; ec_Y; ec_const; QUADRATIC_RING_CLAUSES] THEN
  REWRITE_TAC[quadratic_norm; ec_linear; ec_cubic] THEN
  SUBGOAL_THEN
   `ring_homomorphism(f,poly_ring f (:1)) (poly_const f:A->(1->num)->A)`
  ASSUME_TAC THENL [REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST]; ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(MP_TAC o AP_TERM `poly_const f:A->(1->num)->A`) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `poly_const f:A->(1->num)->A` o
    check ((=) `c:A` o rhs o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `poly_const f:A->(1->num)->A` o
    check ((=) `d:A` o rhs o concl)) THEN
  FIRST_ASSUM((fun th -> CONV_TAC(ONCE_DEPTH_CONV
    (RING_HOMOMORPHISM_IMAGE_CONV th))) o
    check (fun th -> rand(concl th) = `poly_const f:A->(1->num)->A`)) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring f (:1):((1->num)->A)ring`; `poly_var f one:(1->num)->A`;
    `poly_const f a1:(1->num)->A`; `poly_const f a2:(1->num)->A`;
    `poly_const f a3:(1->num)->A`; `poly_const f a4:(1->num)->A`;
    `poly_const f a6:(1->num)->A`; `poly_const f x0:(1->num)->A`;
    `poly_const f y0:(1->num)->A`; `poly_const f c:(1->num)->A`;
    `poly_const f d:(1->num)->A`] DVA_NORM_RING) THEN
  ASM_REWRITE_TAC[POLY_CONST; POLY_VAR_UNIV] THEN
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let DVA_FORD_YMINUS = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ring_add f (ring_mul f (ring_of_num f 2) y0)
                   (ring_add f (ring_mul f a1 x0) a3) = ring_0 f
        ==> ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0) =
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_const f (y0:A))`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_const]; ALL_TAC] THEN
  FIND_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB
    (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th))])
   `ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                      ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fembed(f:A ring,a1,a2,a3,a4,a6))` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] DVA_NORM_YMINUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ring_0 f:A`] EC_COORDINATE_RING_NONZERO) THEN
  ASM_SIMP_TAC[RING_0] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
   (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]) o
   check (fun th -> rand(concl th) = `ec_const (f:A ring)`)) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB; RING_SUB_RZERO] THEN
  STRIP_TAC THEN
  ABBREV_TAC `gs = ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_Y f)
                            (ec_const f (y0:A))` THEN
  SUBGOAL_THEN `gs IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                ec_fembed(f,a1,a2,a3,a4,a6) gs IN
                ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
                ~(ec_fembed(f,a1,a2,a3,a4,a6) gs =
                  ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "gs" THEN MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[EC_FEMBED_NONZERO]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ec_neg(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) = SOME(x0:A,y0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
    UNDISCH_TAC `ring_add f (ring_mul f (ring_of_num f 2) y0)
                   (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)` THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`;
                 `ec_fembed(f,a1,a2,a3,a4,a6)
                    (gs:((1->num)->A)#((1->num)->A))`] EC_FORD_NORM) THEN
  ASM_SIMP_TAC[EC_FCONJ_FEMBED] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `gs:((1->num)->A)#((1->num)->A)`] EC_FEMBED_MUL_CONJ) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `poly_mul f (poly_pow f (poly_sub f (poly_var f one)
                     (poly_const f x0)) 1) (w:(1->num)->A)`;
                 `w:(1->num)->A`; `1`] EC_FORD_FPOLY) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ec_ford (f,a1,a2,a3,a4,a6) (SOME (x0,y0))
      (ec_fembed (f,a1,a2,a3,a4,a6) gs) +
    ec_ford (f,a1,a2,a3,a4,a6) (SOME (x0,y0))
      (ec_fembed (f,a1,a2,a3,a4,a6) gs) =
    ec_ford (f,a1,a2,a3,a4,a6) (SOME (x0,y0))
      (ec_fpoly (f,a1,a2,a3,a4,a6)
        (poly_mul f
          (poly_pow f (poly_sub f (poly_var f one) (poly_const f x0)) 1)
          (w:(1->num)->A)))` THEN
  INT_ARITH_TAC);;

let DVA_SPLIT_RING = prove
 (`!r u v y c:B.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        y IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r u (ring_mul r v y) =
            ring_add r (ring_add r u (ring_mul r c v))
                       (ring_mul r v (ring_sub r y c))`,
  RING_TAC);;

let DVA_RAMIFIED = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0 u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ring_add f (ring_mul f (ring_of_num f 2) y0)
                   (ring_add f (ring_mul f a1 x0) a3) = ring_0 f /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1)) /\
        ~(u = poly_0 f /\ v = poly_0 f) /\
        &2 <= ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                (ec_fembed(f,a1,a2,a3,a4,a6) (u,v))
        ==> poly_eval f u x0 = ring_0 f /\ poly_eval f v x0 = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ~((u,v) = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_LINEAR_CUBIC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ;
                 POLY_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `(u:(1->num)->A,v:(1->num)->A)`]
    EC_FORD_EMBED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[INT_ARITH `!x:int. &2 <= x ==> ~(x = &0)`] THEN
  REWRITE_TAC[ec_eval] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    UNDISCH_TAC `ring_add f (poly_eval f u x0)
                   (ring_mul f (poly_eval f v x0) y0) = ring_0 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; POLY_EVAL]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(v:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_EVAL_0]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] DVA_FORD_YMINUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (poly_ring f (:1)) u
      (ring_mul (poly_ring f (:1)) (poly_const f y0) v) IN
    ring_carrier(poly_ring f (:1)) /\
    poly_eval f (ring_add (poly_ring f (:1)) u
      (ring_mul (poly_ring f (:1)) (poly_const f y0) v)) x0 =
    ring_0 (f:A ring) /\
    ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fembed(f,a1,a2,a3,a4,a6) (u,v) =
    ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6)
        (ring_add (poly_ring f (:1)) u
          (ring_mul (poly_ring f (:1)) (poly_const f y0) v)))
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fpoly(f,a1,a2,a3,a4,a6) v)
        (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y0))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[POLY_CONST];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
      ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_EVAL_ADD; POLY_EVAL_MUL;
                   POLY_EVAL_CONST; RING_POLYNOMIAL_MUL;
                   RING_POLYNOMIAL_CONST] THEN
      UNDISCH_TAC `ring_add f (poly_eval f u x0)
                     (ring_mul f (poly_eval f v x0) y0) =
                   ring_0 (f:A ring)` THEN
      MP_TAC(ISPECL [`f:A ring`; `u:(1->num)->A`; `x0:A`] POLY_EVAL) THEN
      MP_TAC(ISPECL [`f:A ring`; `v:(1->num)->A`; `x0:A`] POLY_EVAL) THEN
      UNDISCH_TAC `(y0:A) IN ring_carrier f` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      SPEC_TAC(`poly_eval f u x0:A`,`uu:A`) THEN
      SPEC_TAC(`poly_eval f v x0:A`,`vv:A`) THEN
      RING_TAC;
      MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[EC_FEMBED_PAIR] THEN
      FIND_ASSUM(fun th ->
        let hth = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th in
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD hth;
                     MATCH_MP RING_HOMOMORPHISM_MUL hth; RING_MUL; POLY_CONST])
       `ring_monomorphism(poly_ring f (:1),ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f:A ring,a1,a2,a3,a4,a6))` THEN
      MATCH_MP_TAC DVA_SPLIT_RING THEN ASM_SIMP_TAC[POLY_CONST]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) =
     `ec_fembed(f,a1,a2,a3,a4,a6) (u:(1->num)->A,v)`)) THEN
  ABBREV_TAC `a = ring_add (poly_ring f (:1)) u
                    (ring_mul (poly_ring f (:1)) (poly_const f y0) v):
                  (1->num)->A` THEN
  ABBREV_TAC `s = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (y0:A)))` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `v:(1->num)->A`] EC_FORD_FPOLY_AFFINE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `v:(1->num)->A`] EC_FPOLY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (v:(1->num)->A)`;
                 `s:ecL`] EC_FORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (v:(1->num)->A)) s IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fpoly(f,a1,a2,a3,a4,a6) (v:(1->num)->A)) s =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `&2 <= x:int`) (concl th))) THEN
  ASM_CASES_TAC `a:(1->num)->A = poly_0 f` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `poly_0 f:(1->num)->A`] EC_FPOLY_NONZERO) THEN
    ASM_REWRITE_TAC[POLY_0_1_IN_RING] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD_LZERO] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `x0:A`; `a:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_ROOT) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f x0) IN
    ring_carrier(poly_ring f (:1)) /\
    ~(poly_sub f (poly_var f one) (poly_const f x0) = poly_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_NONZERO; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[IN_POLY_RING_UNIV] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(a:(1->num)->A = poly_0 f)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `a:(1->num)->A`)) THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MATCH_MP_TAC(CONJUNCT1 POLY_MUL_0) THEN
    ASM_REWRITE_TAC[GSYM IN_POLY_RING_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(1->num)->A`] EC_FPOLY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 <= ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (a:(1->num)->A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `a:(1->num)->A`)) THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y0:A)`;
                   `poly_sub f (poly_var f one) (poly_const f x0):
                    (1->num)->A`;
                   `b:(1->num)->A`] EC_FORD_FPOLY_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `b:(1->num)->A`] EC_FORD_FPOLY_AFFINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`] EC_FPOLY_XMINUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] EC_FORD_XMINUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`;
                 `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (v:(1->num)->A)) s`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (a:(1->num)->A)`]
    EC_FORD_ADD_LT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `&2 <= x:int`) (concl th))) THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[RING_ADD_SYM] THEN INT_ARITH_TAC);;

let DVA_UNRAMIFIED_ALG = prove
 (`!f u v y a1 x a3:A.
        field f /\ u IN ring_carrier f /\ v IN ring_carrier f /\
        y IN ring_carrier f /\ a1 IN ring_carrier f /\ x IN ring_carrier f /\
        a3 IN ring_carrier f /\
        ring_add f u (ring_mul f v y) = ring_0 f /\
        ring_add f u (ring_mul f v
          (ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)))) =
        ring_0 f /\
        ~(ring_add f (ring_mul f (ring_of_num f 2) y)
                     (ring_add f (ring_mul f a1 x) a3) = ring_0 f)
        ==> u = ring_0 f /\ v = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add f (ring_mul f (ring_of_num f 2) y)
               (ring_add f (ring_mul f a1 x) a3) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f v (ring_add f (ring_mul f (ring_of_num f 2) y)
                    (ring_add f (ring_mul f a1 x) a3)) = ring_0 (f:A ring)`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_add f u (ring_mul f v y) = ring_0 (f:A ring)`;
      `ring_add f u (ring_mul f v
         (ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)))) =
       ring_0 (f:A ring)`] THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_add f u (ring_mul f (ring_0 f) y) = ring_0 (f:A ring)` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO]);;

let DVA_XMINUS_DIVIDES = prove
 (`!f a1 a2 a3 a4 a6:A x0 u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        x0 IN ring_carrier f /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1)) /\
        ~(u = poly_0 f /\ v = poly_0 f) /\
        (!y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y))
             ==> ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y))
                   (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x0))) <=
                 ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y))
                   (ec_fembed(f,a1,a2,a3,a4,a6) (u,v)))
        ==> poly_eval f u x0 = ring_0 f /\ poly_eval f v x0 = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`]
    EC_CURVE_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y1:A`) THEN
  SUBGOAL_THEN `(y1:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_add f (ring_mul f (ring_of_num f 2) y1)
               (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y1:A`; `u:(1->num)->A`; `v:(1->num)->A`]
      DVA_RAMIFIED) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y1:A`) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y1:A`] EC_FORD_XMINUS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ~((u,v) = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_LINEAR_CUBIC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ;
                 POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y))
        ==> ring_add f (poly_eval f u x0) (ring_mul f (poly_eval f v x0) y) =
            ring_0 (f:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y:A`] EC_FORD_XMINUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y:A`; `(u:(1->num)->A,v:(1->num)->A)`]
      EC_FORD_EMBED) THEN
    ASM_REWRITE_TAC[ec_eval] THEN
    ASM_CASES_TAC `ring_add f (poly_eval f u x0)
                     (ring_mul f (poly_eval f v x0) y) =
                   ring_0 (f:A ring)` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `poly_eval f u x0:A`; `poly_eval f v x0:A`;
                 `y1:A`; `a1:A`; `x0:A`; `a3:A`] DVA_UNRAMIFIED_ALG) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[POLY_EVAL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y1:A)`] EC_CURVE_NEG) THEN
  ASM_REWRITE_TAC[ec_neg]);;

let DVA_FACTOR_RING = prove
 (`!r a b c y:B.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r (ring_mul r a b) (ring_mul r (ring_mul r a c) y) =
            ring_mul r a (ring_add r b (ring_mul r c y))`,
  RING_TAC);;

let DVA_FEMBED_DIVIDE = prove
 (`!f a1 a2 a3 a4 a6:A z x0 c g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        x0 IN ring_carrier f /\
        c IN ring_carrier(poly_ring f (:1)) /\ ~(c = poly_0 f) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
          (ec_fpoly(f,a1,a2,a3,a4,a6)
            (poly_mul f (poly_sub f (poly_var f one) (poly_const f x0)) c)) =
        ec_fembed(f,a1,a2,a3,a4,a6) g
        ==> ?g'. g' IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                 ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                   (ec_fpoly(f,a1,a2,a3,a4,a6) c) =
                 ec_fembed(f,a1,a2,a3,a4,a6) g'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `g:((1->num)->A)#((1->num)->A)` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`; `v:(1->num)->A`]
    EC_COORDINATE_RING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f x0) IN
    ring_carrier(poly_ring f (:1)) /\
    ~(poly_sub f (poly_var f one) (poly_const f x0) = poly_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_NONZERO; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[IN_POLY_RING_UNIV] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6)
      (poly_mul f (poly_sub f (poly_var f one) (poly_const f x0)) c) =
    ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6)
         (poly_sub f (poly_var f one) (poly_const f x0)))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (c:(1->num)->A))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
                 (el 6 (CONJUNCTS POLY_RING_CLAUSES)))] THEN
    FIND_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)])
     `ring_monomorphism(poly_ring f (:1),ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6))`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `poly_sub f (poly_var f one) (poly_const f x0):(1->num)->A`]
    EC_FPOLY_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `c:(1->num)->A`] EC_FPOLY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`]
    EC_FPOLY_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ABBREV_TAC `fx = ec_fpoly(f,a1,a2,a3,a4,a6)
                     (poly_sub f (poly_var f one) (poly_const f (x0:A)))` THEN
  ABBREV_TAC `fc = ec_fpoly(f,a1,a2,a3,a4,a6) (c:(1->num)->A)` THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) fx fc IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) fx fc =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
        (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) fx fc) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:(1->num)->A = poly_0 f /\ v:(1->num)->A = poly_0 f)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC
     `~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) fx fc) =
        ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_LINEAR_CUBIC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(poly_0 f,poly_0 f) =
      ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES;
                   POLY_RING_CLAUSES];
      ALL_TAC] THEN
    FIND_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)])
     `ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                        ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fembed(f:A ring,a1,a2,a3,a4,a6))`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `u:(1->num)->A`; `v:(1->num)->A`]
    DVA_XMINUS_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ec_fembed(f,a1,a2,a3,a4,a6) (u:(1->num)->A,v)`)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y:A)`; `fx:ecL`; `fc:ecL`] EC_FORD_MUL) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y:A)`; `z:ecL`;
                   `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) fx fc`]
      EC_FORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y:A`; `c:(1->num)->A`] EC_FORD_FPOLY_AFFINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x0:A,y:A)`) THEN
    ASM_REWRITE_TAC[option_DISTINCT] THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `x0:A`; `u:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_ROOT) THEN
  MP_TAC(ISPECL [`f:A ring`; `x0:A`; `v:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_ROOT) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o last o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `u':(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o last o CONJUNCTS) THEN
  EXISTS_TAC `(u':(1->num)->A,v':(1->num)->A)` THEN
  ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER] THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6)
      (ring_mul (poly_ring f (:1))
        (poly_sub f (poly_var f one) (poly_const f x0)) u',
       ring_mul (poly_ring f (:1))
        (poly_sub f (poly_var f one) (poly_const f x0)) v') =
    ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) fx
      (ec_fembed(f,a1,a2,a3,a4,a6) (u':(1->num)->A,v'))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FEMBED_PAIR; RING_MUL] THEN
    FIND_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)])
     `ring_monomorphism(poly_ring f (:1),ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6))` THEN
    MATCH_MP_TAC DVA_FACTOR_RING THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `fx:ecL`]
    INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL;
               EC_COORDINATE_RING_CARRIER] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(lhs(concl th)) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)` &&
    rand(concl th) <> `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (u',v')`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    rator(rand(concl th)) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  ASM_SIMP_TAC[RING_MUL_AC]);;

let DVA_AFFINE_INDUCT = prove
 (`!f a1 a2 a3 a4 a6:A z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z)
        ==> !n c g. c IN ring_carrier(poly_ring f (:1)) /\ ~(c = poly_0 f) /\
                    poly_deg f c = n /\
                    g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                    ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                      (ec_fpoly(f,a1,a2,a3,a4,a6) c) =
                    ec_fembed(f,a1,a2,a3,a4,a6) g
                    ==> ?g'. g' IN
                             ring_carrier(ec_coordinate_ring
                                            (f,a1,a2,a3,a4,a6)) /\
                             z = ec_fembed(f,a1,a2,a3,a4,a6) g'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`c:(1->num)->A`; `g:((1->num)->A)#((1->num)->A)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `c:(1->num)->A`] POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_CONST_EQ_0]) THEN
    EXISTS_TAC `ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g
                  (ec_const f (ring_inv f c0:A))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    FIND_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th); RING_INV])
     `ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                        ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fembed(f:A ring,a1,a2,a3,a4,a6))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`)) THEN
    REWRITE_TAC[ec_const; GSYM ec_fpoly] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FPOLY_CONST_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c0))
        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_inv f c0))) =
      ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o BETA_RULE o
        SPECL [`c0:A`; `ring_inv f c0:A`] o
        MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_1) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FFIELD_ELEMENTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID; RING_INV];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:(1->num)->A`; `g:((1->num)->A)#((1->num)->A)`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:(1->num)->A` o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `x0:A`; `c:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_ROOT) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o last o CONJUNCTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[el 6 (CONJUNCTS POLY_RING_CLAUSES)]) THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f x0) IN
    ring_carrier(poly_ring f (:1)) /\
    ~(poly_sub f (poly_var f one) (poly_const f x0) = poly_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_NONZERO; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[IN_POLY_RING_UNIV] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(poly_mul f (poly_sub f (poly_var f one) (poly_const f x0))
                   (poly_0 f) = poly_0 (f:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(CONJUNCT1 POLY_MUL_0) THEN
    ASM_REWRITE_TAC[GSYM IN_POLY_RING_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg f (d:(1->num)->A) = n` ASSUME_TAC THENL
   [UNDISCH_TAC
     `poly_deg f (poly_mul f (poly_sub f (poly_var f one) (poly_const f x0))
                (d:(1->num)->A)) = SUC n` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL o
      lhand o lhand o snd) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; GSYM IN_POLY_RING_UNIV;
                 POLY_DEG_X_MINUS_A; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`;
                 `x0:A`; `d:(1->num)->A`; `g:((1->num)->A)#((1->num)->A)`]
    DVA_FEMBED_DIVIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:((1->num)->A)#((1->num)->A)`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`d:(1->num)->A`; `h:((1->num)->A)#((1->num)->A)`] o
   check (fun th -> is_forall(concl th) && free_in `n:num` (concl th))) THEN
  ASM_REWRITE_TAC[]);;

let EC_FORD_AFFINE_REGULAR = prove
 (`!f a1 a2 a3 a4 a6:A z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z)
        ==> ?g. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                z = ec_fembed(f,a1,a2,a3,a4,a6) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
   [EXISTS_TAC `ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[RING_0] THEN
    FIND_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)])
     `ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                        ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fembed(f:A ring,a1,a2,a3,a4,a6))`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((1->num)->A)#((1->num)->A)`
   (X_CHOOSE_THEN `h:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_FEMBED_MUL_CONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    DVA_AFFINE_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`poly_deg f (quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
      (h:((1->num)->A)#((1->num)->A)))`;
    `quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
      (h:((1->num)->A)#((1->num)->A))`;
    `ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g
      (quadratic_conj (poly_ring f (:1))
        (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
        (h:((1->num)->A)#((1->num)->A)))`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  FIND_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)])
   `ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                      ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fembed(f:A ring,a1,a2,a3,a4,a6))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    rator(rand(concl th)) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6) g`)) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC]);;

let EC_FORD_POLE_O_BASIS = prove
 (`!f a1 a2 a3 a4 a6:A z n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        --(&n) <= ec_ford(f,a1,a2,a3,a4,a6) NONE z
        ==> ?u v. u IN ring_carrier(poly_ring f (:1)) /\
                  v IN ring_carrier(poly_ring f (:1)) /\
                  2 * poly_deg f u <= n /\
                  (v = poly_0 f \/ 2 * poly_deg f v + 3 <= n) /\
                  z = ec_fembed(f,a1,a2,a3,a4,a6) (u,v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FORD_AFFINE_REGULAR) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A` (X_CHOOSE_THEN `v:(1->num)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`; `v:(1->num)->A`]
    EC_COORDINATE_RING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(u:(1->num)->A,v:(1->num)->A)`] EC_FORD_EMBED_NONE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(u:(1->num)->A,v:(1->num)->A)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `--(&n) <= --(&(ec_wdeg f (u:(1->num)->A,v)):int)` THEN
  REWRITE_TAC[INT_LE_NEG2; INT_OF_NUM_LE; ec_wdeg] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Divisors of functions, and the reduction of a divisor by lines.           *)
(* ------------------------------------------------------------------------- *)

(* Divisors are the elements of the free abelian group on the points of E   *)
(* (free_abelian_group, on the frag type of Library/frag.ml), the degree is *)
(* a homomorphism from it to the integers, and the sum is the homomorphism  *)
(* to E sending (P) to P (FREE_ABELIAN_GROUP_UNIVERSAL), which is unique    *)
(* (EC_DIVSUM_HOMOMORPHISM, EC_DIVSUM_UNIQUE).                              *)

let EC_DIVISOR_FREE_ABELIAN_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A d.
        ec_divisor(f,a1,a2,a3,a4,a6) d <=>
        ?c. c IN
            group_carrier(free_abelian_group(ec_curve(f,a1,a2,a3,a4,a6))) /\
            dest_frag c = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_divisor; FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  REWRITE_TAC[frag_support; IN_ELIM_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `mk_frag(d:(A#A)option->int)` THEN
    FIRST_ASSUM(SUBST1_TAC o REWRITE_RULE[CONJUNCT2 frag_tybij]) THEN
    ASM_REWRITE_TAC[IN];
    DISCH_THEN(X_CHOOSE_THEN `c:((A#A)option)frag`
     (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[REWRITE_RULE[frag_support] FINITE_FRAG_SUPPORT; IN]]);;

let EC_DIVDEG_HOMOMORPHISM = prove
 (`!s:(A#A)option->bool.
        group_homomorphism(free_abelian_group s,integer_group)
                          (\c. ec_divdeg(dest_frag c))`,
  GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; FREE_ABELIAN_GROUP; INTEGER_GROUP] THEN
  REWRITE_TAC[SUBSET_UNIV; ec_divdeg; DEST_FRAG_0; DEST_FRAG_NEG;
              DEST_FRAG_ADD; INT_NEG_EQ_0; ISUM_NEG; ISUM_0] THEN
  REWRITE_TAC[ETA_AX] THEN
  MAP_EVERY X_GEN_TAC [`x:((A#A)option)frag`; `y:((A#A)option)frag`] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPEC `x:((A#A)option)frag` FINITE_FRAG_SUPPORT) THEN
  MP_TAC(ISPEC `y:((A#A)option)frag` FINITE_FRAG_SUPPORT) THEN
  REWRITE_TAC[frag_support] THEN
  ABBREV_TAC `d1 = dest_frag(x:((A#A)option)frag)` THEN
  ABBREV_TAC `d2 = dest_frag(y:((A#A)option)frag)` THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `u = {p | ~((d1:(A#A)option->int) p = &0)} UNION
        {p | ~((d2:(A#A)option->int) p = &0)}` THEN
  SUBGOAL_THEN `FINITE(u:(A#A)option->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:(A#A)option->int.
        (!p. ~(g p = &0) ==> p IN u) ==> isum {p | ~(g p = &0)} g = isum u g`
  (fun th -> MAP_EVERY (fun t -> MP_TAC(SPEC t th))
     [`d1:(A#A)option->int`; `d2:(A#A)option->int`;
      `\p. (d1:(A#A)option->int) p + d2 p`]) THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ISUM_SUPERSET THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    EXPAND_TAC "u" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    REPEAT(ANTS_TAC THENL
     [X_GEN_TAC `p:(A#A)option` THEN
      ASM_CASES_TAC `(d1:(A#A)option->int) p = &0` THEN
      ASM_REWRITE_TAC[INT_ADD_LID];
      DISCH_THEN SUBST1_TAC]) THEN
    ASM_SIMP_TAC[ISUM_ADD]]);;

let EC_DIVSUM_CURVE = prove
 (`!f a1 a2 a3 a4 a6:A c.
        c IN group_carrier(free_abelian_group(ec_curve(f,a1,a2,a3,a4,a6)))
        ==> ec_divsum(f,a1,a2,a3,a4,a6) (dest_frag c) =
            group_sum (ec_group(f,a1,a2,a3,a4,a6)) (ec_curve(f,a1,a2,a3,a4,a6))
             (\p. group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p (dest_frag c p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
  DISCH_TAC THEN REWRITE_TAC[ec_divsum] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
  ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; GROUP_ZPOW_0] THEN
  ASM_MESON_TAC[]);;

let EC_DIVSUM_HOMOMORPHISM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_homomorphism
             (free_abelian_group(ec_curve(f,a1,a2,a3,a4,a6)),
              ec_group(f,a1,a2,a3,a4,a6))
             (\c. ec_divsum(f,a1,a2,a3,a4,a6) (dest_frag c)) /\
            !p. ec_curve(f,a1,a2,a3,a4,a6) p
                ==> ec_divsum(f,a1,a2,a3,a4,a6) (dest_frag(frag_of p)) = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(f,a1,a2,a3,a4,a6) /\
    abelian_group(ec_group(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; ABELIAN_EC_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[ec_divsum; DEST_FRAG_OF] THEN
    SUBGOAL_THEN
     `{q | ~((if q = p then &1 else &0):int = &0)} = {p:(A#A)option}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM_SING; GROUP_ZPOW_1; IN]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_divsum; GROUP_SUM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c1:((A#A)option)frag`; `c2:((A#A)option)frag`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (free_abelian_group (ec_curve(f:A ring,a1,a2,a3,a4,a6))) c1 c2
    IN group_carrier(free_abelian_group(ec_curve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_DIVSUM_CURVE] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; DEST_FRAG_ADD] THEN
  W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o rand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support(c1:((A#A)option)frag)`;
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support(c2:((A#A)option)frag)`;
      REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; frag_support; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[GROUP_ZPOW_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:(A#A)option` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_ZPOW_ADD THEN
  ASM_REWRITE_TAC[]);;

let EC_DIVSUM_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6:A h.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        group_homomorphism
         (free_abelian_group(ec_curve(f,a1,a2,a3,a4,a6)),
          ec_group(f,a1,a2,a3,a4,a6)) h /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p ==> h(frag_of p) = p)
        ==> !c. c IN
                group_carrier(free_abelian_group(ec_curve(f,a1,a2,a3,a4,a6)))
                ==> h c = ec_divsum(f,a1,a2,a3,a4,a6) (dest_frag c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_DIVSUM_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; FREE_ABELIAN_GROUP]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((A#A)option)frag`; `y:((A#A)option)frag`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `frag_sub x y =
      group_div (free_abelian_group(ec_curve(f:A ring,a1,a2,a3,a4,a6))) x y`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN CONV_TAC FRAG_MODULE;
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:((A#A)option)frag`; `y:((A#A)option)frag`] o
     MATCH_MP GROUP_HOMOMORPHISM_DIV)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:(A#A)option` THEN REWRITE_TAC[IN] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Divisors of functions: support, degree 0, products, inverses, constants  *)
(* and translates.                                                           *)
(* ------------------------------------------------------------------------- *)

let EC_FDIV_DIVISOR = prove
 (`!f a1 a2 a3 a4 a6:A z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_divisor(f,a1,a2,a3,a4,a6) (ec_fdiv(f,a1,a2,a3,a4,a6) z) /\
            ec_divdeg(ec_fdiv(f,a1,a2,a3,a4,a6) z) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | ~(ec_fdiv(f,a1,a2,a3,a4,a6) z p = &0)} =
    {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
         ~(ec_ford(f,a1,a2,a3,a4,a6) p z = &0)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; ec_fdiv] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_divisor; ec_divdeg] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_FORD_FINITE THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[ec_fdiv] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS
     `isum {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                ~(ec_ford(f,a1,a2,a3,a4,a6) p z = &0)}
           (\p. ec_ford(f,a1,a2,a3,a4,a6) p z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM; ec_fdiv];
      MATCH_MP_TAC EC_FORD_SUM THEN
      ASM_SIMP_TAC[IN_ELIM_THM; EC_FORD_FINITE]]]);;

let EC_FDIV_MUL = prove
 (`!f a1 a2 a3 a4 a6:A z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_fdiv(f,a1,a2,a3,a4,a6)
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
            \p. ec_fdiv(f,a1,a2,a3,a4,a6) z p +
                ec_fdiv(f,a1,a2,a3,a4,a6) w p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ec_fdiv] THEN
  X_GEN_TAC `p:(A#A)option` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[EC_FORD_MUL; INT_ADD_LID]);;

let EC_FDIV_INV = prove
 (`!f a1 a2 a3 a4 a6:A z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_fdiv(f,a1,a2,a3,a4,a6)
              (ring_inv (ec_ffield(f,a1,a2,a3,a4,a6)) z) =
            \p. --(ec_fdiv(f,a1,a2,a3,a4,a6) z p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ec_fdiv] THEN
  X_GEN_TAC `p:(A#A)option` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[EC_FORD_INV; INT_NEG_0]);;

let EC_FDIV_CONST = prove
 (`!f a1 a2 a3 a4 a6:A z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> (ec_fdiv(f,a1,a2,a3,a4,a6) z = (\p. &0) <=>
             ?c. c IN ring_carrier f /\ ~(c = ring_0 f) /\
                 z = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC EC_FORD_CONSTANT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `p:(A#A)option` o
      check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[ec_fdiv] THEN INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; ec_fdiv] THEN X_GEN_TAC `p:(A#A)option` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[EC_FORD_CONST]]);;

let EC_FDIV_TRANS = prove
 (`!f a1 a2 a3 a4 a6:A q z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> !p. ec_curve(f,a1,a2,a3,a4,a6) p
                ==> ec_fdiv(f,a1,a2,a3,a4,a6)
                      (ec_ftrans(f,a1,a2,a3,a4,a6) q z) p =
                    ec_fdiv(f,a1,a2,a3,a4,a6) z
                      (ec_add(f,a1,a2,a3,a4,a6) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:(A#A)option` THEN
  DISCH_TAC THEN REWRITE_TAC[ec_fdiv] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[EC_CURVE_ADD; EC_FORD_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Functions with a prescribed divisor on the curve: the divisors D with     *)
(* ec_ford E p z = D p at every point p of E for some nonzero z are closed   *)
(* under sums, differences and negation, contain 0 and the line divisors    *)
(* (P) + (Q) - (P + Q) - (O).                                                *)
(* ------------------------------------------------------------------------- *)

let DVB_EC_GROUP_CARRIER = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> !P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) <=>
                ec_curve(f,a1,a2,a3,a4,a6) P`,
  SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN REWRITE_TAC[IN]);;

let DVB_PRIN_ZERO = prove
 (`!f a1 a2 a3 a4 a6:A (D:(A#A)option->int).
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p ==> D p = &0)
        ==> ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                !p. ec_curve(f,a1,a2,a3,a4,a6) p
                    ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D p`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; EC_FORD_1]);;

let DVB_PRIN_ADD = prove
 (`!f a1 a2 a3 a4 a6:A (D:(A#A)option->int) D1 D2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p ==> D p = D1 p + D2 p)
        ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                 !p. ec_curve(f,a1,a2,a3,a4,a6) p
                     ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D1 p)
            ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                     !p. ec_curve(f,a1,a2,a3,a4,a6) p
                         ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D2 p)
            ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                     !p. ec_curve(f,a1,a2,a3,a4,a6) p
                         ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:ecL` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `z2:ecL` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z1 z2` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               EC_FORD_MUL]);;

let DVB_PRIN_SUB = prove
 (`!f a1 a2 a3 a4 a6:A (D:(A#A)option->int) D1 D2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p ==> D p = D1 p - D2 p)
        ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                 !p. ec_curve(f,a1,a2,a3,a4,a6) p
                     ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D1 p)
            ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                     !p. ec_curve(f,a1,a2,a3,a4,a6) p
                         ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D2 p)
            ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                     !p. ec_curve(f,a1,a2,a3,a4,a6) p
                         ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:ecL` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `z2:ecL` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z1 z2` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0; EC_FORD_DIV]);;

let DVB_PRIN_NEG = prove
 (`!f a1 a2 a3 a4 a6:A (D:(A#A)option->int) D1.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p ==> D p = --(D1 p))
        ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                 !p. ec_curve(f,a1,a2,a3,a4,a6) p
                     ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D1 p)
            ==> (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                     !p. ec_curve(f,a1,a2,a3,a4,a6) p
                         ==> ec_ford(f,a1,a2,a3,a4,a6) p z = D p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:ecL` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_inv (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z1` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; EC_FORD_INV]);;

let DVB_PRIN_LINE = prove
 (`!f a1 a2 a3 a4 a6:A P Q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
        ==> ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                !p. ec_curve(f,a1,a2,a3,a4,a6) p
                    ==> ec_ford(f,a1,a2,a3,a4,a6) p z =
                        ((if p = P then &1 else &0) +
                         (if p = Q then &1 else &0)) -
                        ((if p = group_mul (ec_group(f,a1,a2,a3,a4,a6)) P Q
                          then &1 else &0) +
                         (if p = NONE then &1 else &0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  EXISTS_TAC `ec_fline(f:A ring,a1,a2,a3,a4,a6) P Q` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `Q:(A#A)option`] EC_FLINE) THEN
  ASM_SIMP_TAC[EC_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Absorbing n copies of Q into a point P:                                   *)
(* (P) + n(Q) is (n Q + P) + n(O) up to the divisor of a function.           *)
(* ------------------------------------------------------------------------- *)

let DVB_ABSORB_NUM = prove
 (`!f a1 a2 a3 a4 a6:A Q m P.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
        ==> ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                !p. ec_curve(f,a1,a2,a3,a4,a6) p
                    ==> ec_ford(f,a1,a2,a3,a4,a6) p z =
                        ((if p = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                                   (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q m)
                                   P
                          then &1 else &0) +
                         &m * (if p = NONE then &1 else &0)) -
                        ((if p = P then &1 else &0) +
                         &m * (if p = Q then &1 else &0))`,
  REPLICATE_TAC 7 GEN_TAC THEN INDUCT_TAC THEN
  X_GEN_TAC `P:(A#A)option` THEN STRIP_TAC THENL
   [MATCH_MP_TAC DVB_PRIN_ZERO THEN
    ASM_SIMP_TAC[group_pow; GROUP_MUL_LID] THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; INT_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q (SUC m)) P =
    group_mul (ec_group(f,a1,a2,a3,a4,a6)) Q
      (group_mul (ec_group(f,a1,a2,a3,a4,a6))
         (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q m) P)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_pow] THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`;
                 `group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
                    (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q m) P`]
    DVB_PRIN_LINE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DVB_PRIN_SUB THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN REPEAT STRIP_TAC THEN INT_ARITH_TAC);;

let DVB_ABSORB = prove
 (`!f a1 a2 a3 a4 a6:A Q n P.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
        ==> ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                !p. ec_curve(f,a1,a2,a3,a4,a6) p
                    ==> ec_ford(f,a1,a2,a3,a4,a6) p z =
                        ((if p = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                                  (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) Q n)
                                  P
                          then &1 else &0) +
                         n * (if p = NONE then &1 else &0)) -
                        ((if p = P then &1 else &0) +
                         n * (if p = Q then &1 else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THENL
   [MATCH_MP_TAC DVB_ABSORB_NUM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `m:num`;
                 `group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
                    (group_inv (ec_group(f,a1,a2,a3,a4,a6))
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q m)) P`]
    DVB_ABSORB_NUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q m)
      (group_mul (ec_group(f,a1,a2,a3,a4,a6))
         (group_inv (ec_group(f,a1,a2,a3,a4,a6))
            (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q m)) P) = P`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC DVB_PRIN_NEG THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Reduction of a divisor to (S) + (deg d - 1)(O) with S its sum, by        *)
(* induction over a finite set containing its support.                       *)
(* ------------------------------------------------------------------------- *)

let DVB_REDUCE_STEP = prove
 (`!f a1 a2 a3 a4 a6:A a (d:(A#A)option->int) S e S' e'.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        a IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        S' IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        S = group_mul (ec_group(f,a1,a2,a3,a4,a6))
              (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) a (d a)) S' /\
        e = d a + e' /\
        (?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
             ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
             !p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_ford(f,a1,a2,a3,a4,a6) p z =
                     ((if p = S' then &1 else &0) +
                      (if p = NONE then e' - &1 else &0)) -
                     (if p = a then &0 else d p))
        ==> ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                !p. ec_curve(f,a1,a2,a3,a4,a6) p
                    ==> ec_ford(f,a1,a2,a3,a4,a6) p z =
                        ((if p = S then &1 else &0) +
                         (if p = NONE then e - &1 else &0)) -
                        d p`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(A#A)option`; `(d:(A#A)option->int) a`; `S':(A#A)option`]
    DVB_ABSORB) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DVB_PRIN_ADD THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  ASM_CASES_TAC `p:(A#A)option = a` THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let DVB_REDUCE_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ FINITE s
        ==> !d S e.
              (!p. ~(d p = &0) ==> p IN s) /\
              (!p. p IN s
                   ==> p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))) /\
              group_sum (ec_group(f,a1,a2,a3,a4,a6)) s
                (\p. group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p (d p)) = S /\
              isum s d = e
              ==> ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                      ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                      !p. ec_curve(f,a1,a2,a3,a4,a6) p
                          ==> ec_ford(f,a1,a2,a3,a4,a6) p z =
                              ((if p = S then &1 else &0) +
                               (if p = NONE then e - &1 else &0)) -
                              d p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `FINITE(s:(A#A)option->bool)` THEN
  SPEC_TAC(`s:(A#A)option->bool`,`s:(A#A)option->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:(A#A)option->int`; `S:(A#A)option`; `e:int`] THEN
    REWRITE_TAC[NOT_IN_EMPTY; ISUM_CLAUSES;
                CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
    MATCH_MP_TAC DVB_PRIN_ZERO THEN ASM_SIMP_TAC[EC_GROUP] THEN
    REPEAT STRIP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:(A#A)option`; `s:(A#A)option->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`d:(A#A)option->int`; `S:(A#A)option`; `e:int`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    !p. p IN s ==> p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`\p. if p = a then &0 else (d:(A#A)option->int) p`;
    `group_sum (ec_group(f:A ring,a1,a2,a3,a4,a6)) s
       (\p. group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p
              ((d:(A#A)option->int) p))`;
    `isum s (d:(A#A)option->int)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
      CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ; MATCH_MP_TAC ISUM_EQ] THEN
      X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `S = group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
          (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) a
             ((d:(A#A)option->int) a))
          (group_sum (ec_group(f,a1,a2,a3,a4,a6)) s
             (\p. group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p (d p))) /\
    e = d a + isum s d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rand(concl th) = `S:(A#A)option`)) THEN
      MP_TAC(ISPECL
       [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `a:(A#A)option`;
        `s:(A#A)option->bool`;
        `\p. group_zpow (ec_group(f:A ring,a1,a2,a3,a4,a6)) p
               ((d:(A#A)option->int) p)`]
       ABELIAN_GROUP_SUM_CLAUSES) THEN
      ASM_SIMP_TAC[ABELIAN_EC_GROUP; FINITE_RESTRICT; GROUP_ZPOW];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rand(concl th) = `e:int`)) THEN
      ASM_SIMP_TAC[ISUM_CLAUSES]];
    ALL_TAC] THEN
  MATCH_MP_TAC DVB_REDUCE_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`a:(A#A)option`;
    `group_sum (ec_group(f:A ring,a1,a2,a3,a4,a6)) s
       (\p. group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p
              ((d:(A#A)option->int) p))`;
    `isum s (d:(A#A)option->int)`] THEN
  ASM_REWRITE_TAC[GROUP_SUM]);;

let EC_DIVISOR_REDUCE = prove
 (`!f a1 a2 a3 a4 a6:A d.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_divisor(f,a1,a2,a3,a4,a6) d
        ==> ?z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                !p. d p + ec_fdiv(f,a1,a2,a3,a4,a6) z p =
                    (if p = ec_divsum(f,a1,a2,a3,a4,a6) d then &1 else &0) +
                    (if p = NONE then ec_divdeg d - &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_divisor]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "car") THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_divsum(f,a1,a2,a3,a4,a6) d)`
  ASSUME_TAC THENL
   [REMOVE_THEN "car" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[ec_divsum; GROUP_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `{p | ~((d:(A#A)option->int) p = &0)}`]
    DVB_REDUCE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`d:(A#A)option->int`; `ec_divsum(f:A ring,a1,a2,a3,a4,a6) d`;
    `ec_divdeg(d:(A#A)option->int)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; ec_divsum; ec_divdeg]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:ecL` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:(A#A)option` THEN
  REWRITE_TAC[ec_fdiv] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:(A#A)option->int) p = &0 /\
    ~(p = ec_divsum(f:A ring,a1,a2,a3,a4,a6) d) /\ ~(p = NONE)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~ec_curve(f:A ring,a1,a2,a3,a4,a6) NONE` THEN
      REWRITE_TAC[ec_curve]];
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Abel's theorem.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* (Q) - (O) is principal only for Q = O: a function with a single simple    *)
(* pole at O and no other poles is constant (EC_FORD_POLE_O_BASIS, n = 1).   *)
(* ------------------------------------------------------------------------- *)

let EC_PRINCIPAL_POINT = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q
        ==> (ec_principal(f,a1,a2,a3,a4,a6)
               (\p. (if p = q then &1 else &0) -
                    (if p = NONE then &1 else &0)) <=>
             q = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[ec_principal] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC
     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_1 f))` THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `poly_const f (ring_1 f):(1->num)->A`]
      EC_FPOLY_NONZERO) THEN
    ASM_SIMP_TAC[POLY_CONST; RING_1; POLY_CONST_EQ_0; FIELD_NONTRIVIAL] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[ec_fdiv; FUN_EQ_THM; INT_SUB_REFL] THEN
    X_GEN_TAC `p:(A#A)option` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[EC_FORD_CONST; RING_1; FIELD_NONTRIVIAL]] THEN
  ASM_CASES_TAC `q:(A#A)option = NONE` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:ecL` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM])))) THEN
  REWRITE_TAC[ec_fdiv] THEN DISCH_THEN(LABEL_TAC "d") THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p (z:ecL)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    REMOVE_THEN "d" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE (z:ecL) = --(&1)`
  ASSUME_TAC THENL
   [REMOVE_THEN "d" (MP_TAC o SPEC `NONE:(A#A)option`) THEN
    ASM_REWRITE_TAC[ec_curve] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z:ecL`; `1:num`] EC_FORD_POLE_O_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A`
   (X_CHOOSE_THEN `v:(1->num)->A` MP_TAC)) THEN
  REWRITE_TAC[ARITH_RULE `~(2 * (n:num) + 3 <= 1)`] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ec_fpoly]) THEN
  SUBGOAL_THEN `poly_deg f (u:(1->num)->A) = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `2 * poly_deg f (u:(1->num)->A) <= 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`] EC_FPOLY_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`] EC_FORD_FPOLY_NONE) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES; MULT_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Abel's theorem: a divisor is principal iff its degree is 0 and its sum    *)
(* in the group is O.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_ABEL = prove
 (`!f a1 a2 a3 a4 a6:A d.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_divisor(f,a1,a2,a3,a4,a6) d
        ==> (ec_principal(f,a1,a2,a3,a4,a6) d <=>
             ec_divdeg d = &0 /\ ec_divsum(f,a1,a2,a3,a4,a6) d = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `d:(A#A)option->int`] EC_DIVISOR_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:ecL` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w")))) THEN
  REWRITE_TAC[ec_principal] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:ecL` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ec_divdeg(d:(A#A)option->int) = &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `z:ecL`] EC_FDIV_DIVISOR) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_divsum(f,a1,a2,a3,a4,a6) d)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GROUP_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ec_divsum] THEN GEN_REWRITE_TAC I [GSYM IN] THEN
      MATCH_ACCEPT_TAC GROUP_SUM;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_divsum(f:A ring,a1,a2,a3,a4,a6) d`]
      EC_PRINCIPAL_POINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_principal] THEN
    EXISTS_TAC `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z w` THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; EC_FDIV_MUL] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:(A#A)option` THEN
    REMOVE_THEN "w" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV;
    STRIP_TAC THEN
    EXISTS_TAC `ring_inv (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) w` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; EC_FDIV_INV] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:(A#A)option` THEN
    REMOVE_THEN "w" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The series w(t) of a general Weierstrass curve.                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The form f(t,w) in any ring, and power series lemmas.                     *)
(* ------------------------------------------------------------------------- *)

let LRW_WGFORM_IN_CARRIER = prove
 (`!(R:B ring) a1 a2 a3 a4 a6 t w.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        t IN ring_carrier R /\ w IN ring_carrier R
        ==> ec_wgform R a1 a2 a3 a4 a6 t w IN ring_carrier R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wgform] THEN RING_CARRIER_TAC);;

let LRW_WGFORM_SUB = prove
 (`!(R:B ring) a1 a2 a3 a4 a6 t p q.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        t IN ring_carrier R /\ p IN ring_carrier R /\ q IN ring_carrier R
        ==> ring_sub R (ec_wgform R a1 a2 a3 a4 a6 t p)
                       (ec_wgform R a1 a2 a3 a4 a6 t q) =
            ring_mul R (ring_sub R p q)
             (ring_add R (ring_mul R a1 t)
              (ring_add R (ring_mul R a2 (ring_pow R t 2))
               (ring_add R (ring_mul R a3 (ring_add R p q))
                (ring_add R (ring_mul R a4 (ring_mul R t (ring_add R p q)))
                 (ring_mul R a6
                  (ring_add R (ring_pow R p 2)
                   (ring_add R (ring_mul R p q) (ring_pow R q 2))))))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wgform] THEN RING_TAC);;

let LRW_WGFORM_0 = prove
 (`!(R:B ring) a1 a2 a3 a4 a6 t.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\ t IN ring_carrier R
        ==> ec_wgform R a1 a2 a3 a4 a6 t (ring_0 R) = ring_pow R t 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wgform] THEN RING_TAC);;

let LRW_WGFORM_HOM = prove
 (`!(R:B ring) (R':C ring) h a1 a2 a3 a4 a6 t w.
        ring_homomorphism(R,R') h /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        t IN ring_carrier R /\ w IN ring_carrier R
        ==> h(ec_wgform R a1 a2 a3 a4 a6 t w) =
            ec_wgform R' (h a1) (h a2) (h a3) (h a4) (h a6) (h t) (h w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wgform] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let LRW_CONST_HOM = prove
 (`!(k:A ring) (s:V->bool).
        ring_homomorphism(powser_ring k s,k) (\p. p monomial_1)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `\p:(V->num)->A. poly_evaluate k p (\i. ring_0 k)` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POWSER_EVALUATE_AT_0] THEN
  SIMP_TAC[POWSER_RING; IN_ELIM_THM; POWSER_EVALUATE_AT_0]);;

let LRW_WGFORM_DIFF = prove
 (`!(k:A ring) (s:V->bool) a1 a2 a3 a4 a6 t p q.
        a1 IN ring_carrier(powser_ring k s) /\
        a2 IN ring_carrier(powser_ring k s) /\
        a3 IN ring_carrier(powser_ring k s) /\
        a4 IN ring_carrier(powser_ring k s) /\
        a6 IN ring_carrier(powser_ring k s) /\
        t IN ring_carrier(powser_ring k s) /\
        p IN ring_carrier(powser_ring k s) /\
        q IN ring_carrier(powser_ring k s) /\
        t monomial_1 = ring_0 k /\ p monomial_1 = ring_0 k /\
        q monomial_1 = ring_0 k
        ==> ?e. e IN ring_carrier(powser_ring k s) /\
                e monomial_1 = ring_0 k /\
                ring_sub (powser_ring k s)
                 (ec_wgform (powser_ring k s) a1 a2 a3 a4 a6 t p)
                 (ec_wgform (powser_ring k s) a1 a2 a3 a4 a6 t q) =
                ring_mul (powser_ring k s) (ring_sub (powser_ring k s) p q) e`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LRW_WGFORM_SUB] THEN
  EXISTS_TAC
   `ring_add (powser_ring (k:A ring) (s:V->bool))
     (ring_mul (powser_ring k s) a1 t)
     (ring_add (powser_ring k s)
       (ring_mul (powser_ring k s) a2 (ring_pow (powser_ring k s) t 2))
       (ring_add (powser_ring k s)
         (ring_mul (powser_ring k s) a3 (ring_add (powser_ring k s) p q))
         (ring_add (powser_ring k s)
           (ring_mul (powser_ring k s) a4
             (ring_mul (powser_ring k s) t (ring_add (powser_ring k s) p q)))
           (ring_mul (powser_ring k s) a6
             (ring_add (powser_ring k s) (ring_pow (powser_ring k s) p 2)
               (ring_add (powser_ring k s) (ring_mul (powser_ring k s) p q)
                 (ring_pow (powser_ring k s) q 2)))))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x:(V->num)->A. x IN ring_carrier(powser_ring k s)
                  ==> x monomial_1 IN ring_carrier k` ASSUME_TAC THENL
   [MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let th = RING_HOMOMORPHISM_IMAGE_RULE
      (ISPECL [`k:A ring`; `s:V->bool`] LRW_CONST_HOM) (rator(lhand w)) in
    MP_TAC(BETA_RULE(itlist DISCH (hyp th) th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_MUL; RING_ADD;
               RING_POW]);;

let LRW_WGFORM_CONST = prove
 (`!(k:A ring) (s:V->bool) a1 a2 a3 a4 a6 t p.
        a1 IN ring_carrier(powser_ring k s) /\
        a2 IN ring_carrier(powser_ring k s) /\
        a3 IN ring_carrier(powser_ring k s) /\
        a4 IN ring_carrier(powser_ring k s) /\
        a6 IN ring_carrier(powser_ring k s) /\
        t IN ring_carrier(powser_ring k s) /\
        p IN ring_carrier(powser_ring k s) /\
        t monomial_1 = ring_0 k /\ p monomial_1 = ring_0 k
        ==> ec_wgform (powser_ring k s) a1 a2 a3 a4 a6 t p monomial_1 =
            ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`powser_ring (k:A ring) (s:V->bool)`; `k:A ring`;
    `\p:(V->num)->A. p monomial_1`; `a1:(V->num)->A`; `a2:(V->num)->A`;
    `a3:(V->num)->A`; `a4:(V->num)->A`; `a6:(V->num)->A`;
    `t:(V->num)->A`; `p:(V->num)->A`] LRW_WGFORM_HOM)) THEN
  ASM_REWRITE_TAC[LRW_CONST_HOM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!x:(V->num)->A. x IN ring_carrier(powser_ring k s)
                  ==> x monomial_1 IN ring_carrier k` ASSUME_TAC THENL
   [MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[LRW_WGFORM_0; RING_0; RING_POW_ZERO; ARITH_EQ]);;

let LRW_COEFF_MUL_ORDER = prove
 (`!(k:A ring) (p:(1->num)->A) q m n.
        p IN ring_carrier(powser_ring k (:1)) /\
        q IN ring_carrier(powser_ring k (:1)) /\
        (!i. i < m ==> coeff i p = ring_0 k) /\
        (!i. i < n ==> coeff i q = ring_0 k)
        ==> !i. i < m + n
                ==> coeff i (ring_mul (powser_ring k (:1)) p q) = ring_0 k`,
  REWRITE_TAC[LRW_POWSER1_CARRIER] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num < m` THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  SUBGOAL_THEN `i - j < n:num` (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO])
  THEN ASM_ARITH_TAC);;

let LRW_UNIT_CANCEL = prove
 (`!(R:B ring) x e.
        x IN ring_carrier R /\ e IN ring_carrier R /\
        ring_unit R (ring_sub R (ring_1 R) e) /\ ring_mul R x e = x
        ==> x = ring_0 R`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`R:B ring`; `ring_sub R (ring_1 R) e:B`] THEN
  ASM_SIMP_TAC[RING_UNIT_IMP_REGULAR; RING_0] THEN
  UNDISCH_TAC `ring_mul R x e:B = x` THEN RING_TAC);;

let LRW_MONOMIAL_1_CLAUSES = prove
 (`(!(k:A ring) (s:V->bool) p q.
        p IN ring_carrier(powser_ring k s) /\
        q IN ring_carrier(powser_ring k s)
        ==> ring_sub (powser_ring k s) p q monomial_1 =
            ring_sub k (p monomial_1) (q monomial_1)) /\
   (!(k:A ring) (s:V->bool).
        ring_1 (powser_ring k s) monomial_1 = ring_1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:V->bool`] LRW_CONST_HOM) THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJ (MATCH_MP RING_HOMOMORPHISM_SUB th)
                (MATCH_MP RING_HOMOMORPHISM_1 th))) THEN
  ASM_SIMP_TAC[]);;

let LRW_WGFORM_UNIQUE = prove
 (`!(k:A ring) (s:V->bool) a1 a2 a3 a4 a6 t p q.
        a1 IN ring_carrier(powser_ring k s) /\
        a2 IN ring_carrier(powser_ring k s) /\
        a3 IN ring_carrier(powser_ring k s) /\
        a4 IN ring_carrier(powser_ring k s) /\
        a6 IN ring_carrier(powser_ring k s) /\
        t IN ring_carrier(powser_ring k s) /\
        p IN ring_carrier(powser_ring k s) /\
        q IN ring_carrier(powser_ring k s) /\
        t monomial_1 = ring_0 k /\ p monomial_1 = ring_0 k /\
        q monomial_1 = ring_0 k /\
        ec_wgform (powser_ring k s) a1 a2 a3 a4 a6 t p = p /\
        ec_wgform (powser_ring k s) a1 a2 a3 a4 a6 t q = q
        ==> p = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `s:V->bool`; `a1:(V->num)->A`; `a2:(V->num)->A`;
                `a3:(V->num)->A`; `a4:(V->num)->A`; `a6:(V->num)->A`;
                `t:(V->num)->A`; `p:(V->num)->A`; `q:(V->num)->A`]
         LRW_WGFORM_DIFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(V->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (s:V->bool)`;
                 `ring_sub (powser_ring k s) p (q:(V->num)->A)`;
                 `e:(V->num)->A`] LRW_UNIT_CANCEL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; LRW_MONOMIAL_1_CLAUSES] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; RING_1; RING_UNIT_1]);;

(* ------------------------------------------------------------------------- *)
(* The iteration w_0 = 0, w_(n+1) = f(t,w_n) and its limit w(t).             *)
(* ------------------------------------------------------------------------- *)

let LRW_ITER_IN_CARRIER = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 n.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_wgen_iter k a1 a2 a3 a4 a6 n IN
            ring_carrier(powser_ring k (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_wgen_iter] THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; RING_POWERSERIES_0; SUBSET_UNIV];
    MATCH_MP_TAC LRW_WGFORM_IN_CARRIER THEN
    ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV]]);;

let LRW_ITER_0 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 n.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 0 (ec_wgen_iter k a1 a2 a3 a4 a6 n) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_wgen_iter; COEFF_POLY_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COEFF_0]) THEN
  REWRITE_TAC[COEFF_0] THEN MATCH_MP_TAC LRW_WGFORM_CONST THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1;
               LRW_ITER_IN_CARRIER]);;

let LRW_ITER_1 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_wgen_iter k a1 a2 a3 a4 a6 1 =
            ring_pow (powser_ring k (:1)) (poly_var k one) 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[num_CONV `1`; ec_wgen_iter] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`] (CONJUNCT1(CONJUNCT2 POWSER_RING))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC LRW_WGFORM_0 THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV]);;

let LRW_COEFF_T3 = prove
 (`!(k:A ring) i.
        coeff i (ring_pow (powser_ring k (:1)) (poly_var k one) 3) =
        if i = 3 then ring_1 k else ring_0 k`,
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_VARPOW]);;

let LRW_WGFORM_AGREE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (p:(1->num)->A) q n.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        p IN ring_carrier(powser_ring k (:1)) /\
        q IN ring_carrier(powser_ring k (:1)) /\
        coeff 0 p = ring_0 k /\ coeff 0 q = ring_0 k /\
        (!i. i < n ==> coeff i p = coeff i q)
        ==> !i. i < n + 1
                ==> coeff i (ec_wgform (powser_ring k (:1)) (poly_const k a1)
                              (poly_const k a2) (poly_const k a3)
                              (poly_const k a4) (poly_const k a6)
                              (poly_var k one) p) =
                    coeff i (ec_wgform (powser_ring k (:1)) (poly_const k a1)
                              (poly_const k a2) (poly_const k a3)
                              (poly_const k a4) (poly_const k a6)
                              (poly_var k one) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `poly_const k a1:(1->num)->A`;
                 `poly_const k a2:(1->num)->A`; `poly_const k a3:(1->num)->A`;
                 `poly_const k a4:(1->num)->A`; `poly_const k a6:(1->num)->A`;
                 `poly_var k one:(1->num)->A`; `p:(1->num)->A`;
                 `q:(1->num)->A`] LRW_WGFORM_DIFF) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COEFF_0]) THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_sub (powser_ring k (:1)) p (q:(1->num)->A)`;
                 `e:(1->num)->A`; `n:num`; `1`] LRW_COEFF_MUL_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; ARITH_RULE `i < 1 <=> i = 0`] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_SUB; COEFF_0] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_POWERSERIES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_SUB] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN CONJ_TAC THEN
  MATCH_MP_TAC COEFF_IN_CARRIER THEN REWRITE_TAC[RING_POWERSERIES] THEN
  MATCH_MP_TAC LRW_WGFORM_IN_CARRIER THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV]);;

let LRW_ITER_DIFF = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 n i.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ i < n + 3
        ==> coeff i (ec_wgen_iter k a1 a2 a3 a4 a6 (SUC n)) =
            coeff i (ec_wgen_iter k a1 a2 a3 a4 a6 n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `i < n + 3` THEN
  SPEC_TAC(`i:num`,`i:num`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[GSYM(num_CONV `1`); LRW_ITER_1; LRW_COEFF_T3] THEN
    REWRITE_TAC[ec_wgen_iter; COEFF_POLY_0] THEN ARITH_TAC;
    ONCE_REWRITE_TAC[CONJUNCT2 ec_wgen_iter] THEN
    REWRITE_TAC[ARITH_RULE `SUC n + 3 = (n + 3) + 1`] THEN
    MATCH_MP_TAC LRW_WGFORM_AGREE THEN
    ASM_SIMP_TAC[LRW_ITER_IN_CARRIER; LRW_ITER_0]]);;

let LRW_ITER_STABLE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 m n i.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        n <= m /\ i < n + 3
        ==> coeff i (ec_wgen_iter k a1 a2 a3 a4 a6 m) =
            coeff i (ec_wgen_iter k a1 a2 a3 a4 a6 n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`d:num`,`d:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC LRW_ITER_DIFF THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let LRW_WGEN_COEFF = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 i.
        coeff i (ec_wgen k a1 a2 a3 a4 a6) =
        coeff i (ec_wgen_iter k a1 a2 a3 a4 a6 i)`,
  REWRITE_TAC[ec_wgen; COEFF]);;

let LRW_WGEN_AGREE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 n i.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ i < n + 3
        ==> coeff i (ec_wgen k a1 a2 a3 a4 a6) =
            coeff i (ec_wgen_iter k a1 a2 a3 a4 a6 n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LRW_WGEN_COEFF] THEN
  DISJ_CASES_TAC(ARITH_RULE `i <= n \/ n <= i:num`) THENL
   [CONV_TAC SYM_CONV; ALL_TAC] THEN
  MATCH_MP_TAC LRW_ITER_STABLE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EC_WGEN_IN_CARRIER = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_wgen k a1 a2 a3 a4 a6 IN ring_carrier(powser_ring k (:1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LRW_POWSER1_CARRIER; LRW_WGEN_COEFF] THEN
  X_GEN_TAC `i:num` THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
  ASM_SIMP_TAC[RING_POWERSERIES; LRW_ITER_IN_CARRIER]);;

let LRW_WGEN_LOW3 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 0 (ec_wgen k a1 a2 a3 a4 a6) = ring_0 k /\
            coeff 1 (ec_wgen k a1 a2 a3 a4 a6) = ring_0 k /\
            coeff 2 (ec_wgen k a1 a2 a3 a4 a6) = ring_0 k /\
            coeff 3 (ec_wgen k a1 a2 a3 a4 a6) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < 1 + 3 ==> coeff i (ec_wgen k a1 a2 a3 a4 a6) =
                      if i = 3 then ring_1 k else ring_0 (k:A ring)`
   (fun th -> SIMP_TAC[th; ARITH]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `1`; `i:num`] LRW_WGEN_AGREE) THEN
  ASM_SIMP_TAC[LRW_ITER_1; LRW_COEFF_T3]);;

let EC_WGEN_EQ = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_wgen k a1 a2 a3 a4 a6 =
            ec_wgform (powser_ring k (:1)) (poly_const k a1) (poly_const k a2)
                      (poly_const k a3) (poly_const k a4) (poly_const k a6)
                      (poly_var k one) (ec_wgen k a1 a2 a3 a4 a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `ec_wgen (k:A ring) a1 a2 a3 a4 a6`;
                `ec_wgen_iter (k:A ring) a1 a2 a3 a4 a6 d`; `d + 3`]
         LRW_WGFORM_AGREE) THEN
  ASM_SIMP_TAC[EC_WGEN_IN_CARRIER; LRW_ITER_IN_CARRIER; LRW_ITER_0;
               LRW_WGEN_LOW3] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LRW_WGEN_AGREE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
  REWRITE_TAC[ARITH_RULE `d < (d + 3) + 1`] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ec_wgen_iter)] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LRW_ITER_DIFF; ARITH_RULE `d < d + 3`] THEN
  MATCH_MP_TAC LRW_WGEN_AGREE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let EC_WGEN_UNIQUE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 w.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        w IN ring_carrier(powser_ring k (:1)) /\ coeff 0 w = ring_0 k /\
        w = ec_wgform (powser_ring k (:1)) (poly_const k a1) (poly_const k a2)
                      (poly_const k a3) (poly_const k a4) (poly_const k a6)
                      (poly_var k one) w
        ==> w = ec_wgen k a1 a2 a3 a4 a6`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MATCH_MP_TAC LRW_WGFORM_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `(:1)`; `poly_const k a1:(1->num)->A`;
    `poly_const k a2:(1->num)->A`; `poly_const k a3:(1->num)->A`;
    `poly_const k a4:(1->num)->A`; `poly_const k a6:(1->num)->A`;
    `poly_var k one:(1->num)->A`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COEFF_0]) THEN
  SUBGOAL_THEN `ec_wgen (k:A ring) a1 a2 a3 a4 a6 monomial_1 = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL LRW_WGEN_LOW3) THEN ASM_REWRITE_TAC[COEFF_0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1;
               EC_WGEN_IN_CARRIER] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_WGEN_EQ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient recurrence and the coefficients of w up to t^9.           *)
(* ------------------------------------------------------------------------- *)

let LRW_POLY_MUL_IN_CARRIER = prove
 (`!(k:A ring) (p:(1->num)->A) q.
        p IN ring_carrier(powser_ring k (:1)) /\
        q IN ring_carrier(powser_ring k (:1))
        ==> poly_mul k p q IN ring_carrier(powser_ring k (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL]);;

let LRW_CSUM_LEFT = prove
 (`!(k:A ring) (p:(1->num)->A) q d m n.
        p IN ring_carrier(powser_ring k (:1)) /\
        q IN ring_carrier(powser_ring k (:1)) /\ m <= n
        ==> ring_sum k (m..n) (\a. ring_mul k (coeff a p) (coeff (d - a) q)) =
            if m = n then ring_mul k (coeff m p) (coeff (d - m) q)
            else ring_add k (ring_mul k (coeff m p) (coeff (d - m) q))
                  (ring_sum k (m + 1..n)
                     (\a. ring_mul k (coeff a p) (coeff (d - a) q)))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NUMSEG_SING; RING_SUM_SING];
    ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT]] THEN
  ASM_SIMP_TAC[RING_MUL; COEFF_IN_CARRIER; RING_POWERSERIES]);;

let LRW_WGFORM_COEFF = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (w:(1->num)->A) n.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        w IN ring_carrier(powser_ring k (:1))
        ==> coeff n (ec_wgform (powser_ring k (:1)) (poly_const k a1)
                       (poly_const k a2) (poly_const k a3) (poly_const k a4)
                       (poly_const k a6) (poly_var k one) w) =
            ring_add k (if n = 3 then ring_1 k else ring_0 k)
             (ring_add k
               (ring_mul k a1 (if n = 0 then ring_0 k else coeff (n - 1) w))
              (ring_add k
                (ring_mul k a2 (if n < 2 then ring_0 k else coeff (n - 2) w))
               (ring_add k (ring_mul k a3 (coeff n (poly_mul k w w)))
                (ring_add k
                  (ring_mul k a4 (if n = 0 then ring_0 k
                                  else coeff (n - 1) (poly_mul k w w)))
                  (ring_mul k a6
                    (coeff n (poly_mul k w (poly_mul k w w))))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries k (w:(1->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ec_wgform] THEN
  SUBGOAL_THEN
   `ring_pow (powser_ring k (:1)) w 2 = poly_mul k w w /\
    ring_pow (powser_ring k (:1)) w 3 = poly_mul k w (poly_mul (k:A ring) w w)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[num_CONV `3`; ring_pow] THEN ASM_SIMP_TAC[RING_POW_2] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_VARPOW; COEFF_POLY_LMUL;
               COEFF_POLY_VAR_MUL; COEFF_POLY_VARPOW_MUL;
               RING_POWERSERIES_MUL; RING_POWERSERIES_VAR;
               RING_POWERSERIES_POW]);;

let LRW_WGEN_REC = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 n.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff n (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (if n = 3 then ring_1 k else ring_0 k)
             (ring_add k
               (ring_mul k a1 (if n = 0 then ring_0 k
                               else coeff (n - 1) (ec_wgen k a1 a2 a3 a4 a6)))
              (ring_add k
                (ring_mul k a2 (if n < 2 then ring_0 k
                                else coeff (n - 2) (ec_wgen k a1 a2 a3 a4 a6)))
               (ring_add k
                 (ring_mul k a3
                   (coeff n (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                        (ec_wgen k a1 a2 a3 a4 a6))))
                (ring_add k
                  (ring_mul k a4
                    (if n = 0 then ring_0 k
                     else coeff (n - 1)
                           (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                       (ec_wgen k a1 a2 a3 a4 a6))))
                  (ring_mul k a6
                    (coeff n (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                               (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                           (ec_wgen k a1 a2 a3 a4 a6)))))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_WGEN_EQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  MATCH_MP_TAC LRW_WGFORM_COEFF THEN ASM_SIMP_TAC[EC_WGEN_IN_CARRIER]);;

let LRW_ORDER3_POWERS = prove
 (`!(k:A ring) (w:(1->num)->A).
        w IN ring_carrier(powser_ring k (:1)) /\
        coeff 0 w = ring_0 k /\ coeff 1 w = ring_0 k /\ coeff 2 w = ring_0 k
        ==> (!i. i < 6 ==> coeff i (poly_mul k w w) = ring_0 k) /\
            (!i. i < 9 ==> coeff i (poly_mul k w (poly_mul k w w)) =
                           ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 3 ==> coeff i w = ring_0 (k:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `i < 3 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:(1->num)->A`; `w:(1->num)->A`; `3`; `3`]
         LRW_COEFF_MUL_ORDER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:(1->num)->A`;
                 `ring_mul (powser_ring k (:1)) w (w:(1->num)->A)`;
                 `3`; `6`] LRW_COEFF_MUL_ORDER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES]) THEN
  ASM_REWRITE_TAC[]);;

let LRW_WGEN_POWERS_LOW = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> (!i. i < 6
                 ==> coeff i (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                         (ec_wgen k a1 a2 a3 a4 a6)) =
                     ring_0 k) /\
            (!i. i < 9
                 ==> coeff i (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                               (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                           (ec_wgen k a1 a2 a3 a4 a6))) =
                     ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LRW_ORDER3_POWERS THEN
  ASM_SIMP_TAC[EC_WGEN_IN_CARRIER; LRW_WGEN_LOW3]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients 4 to 9 of w, and the needed coefficients of w^2 and w^3.     *)
(* ------------------------------------------------------------------------- *)

let LRW_REC_TAC n thl =
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; n]
         LRW_WGEN_REC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC([LRW_WGEN_LOW3; LRW_WGEN_POWERS_LOW; ARITH] @ thl) THEN
  RING_TAC;;

let LRW_CSUM_CONV ths =
  let is_rsum t =
    try fst(dest_const(fst(strip_comb t))) = "ring_sum"
    with Failure _ -> false in
  let rec conv tm =
    let th = PART_MATCH (lhand o rand) LRW_CSUM_LEFT tm in
    let hth = EQT_ELIM((REWRITE_CONV ths THENC NUM_REDUCE_CONV)
                       (lhand(concl th))) in
    let th1 = CONV_RULE(RAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[]))
                       (MP th hth) in
    let r = rand(concl th1) in
    if is_comb r && is_rsum(rand r)
    then CONV_RULE(RAND_CONV(RAND_CONV conv)) th1 else th1 in
  conv;;

let LRW_SQ_TAC thl =
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_WGEN_IN_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP LRW_POLY_MUL_IN_CARRIER (CONJ th th))) THEN
  ONCE_REWRITE_TAC[COEFF_POLY_MUL] THEN
  ASSUM_LIST(fun ths -> CONV_TAC(ONCE_DEPTH_CONV(LRW_CSUM_CONV ths))) THEN
  ASM_SIMP_TAC([LRW_WGEN_LOW3; LRW_WGEN_POWERS_LOW; RING_MUL_LZERO;
                RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                COEFF_IN_CARRIER; RING_POWERSERIES; ARITH] @ thl) THEN
  RING_TAC;;

let LRW_WGEN_C4 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 4 (ec_wgen k a1 a2 a3 a4 a6) = a1`,
  LRW_REC_TAC `4` []);;

let LRW_WGEN_C5 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 5 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 2) a2`,
  LRW_REC_TAC `5` [LRW_WGEN_C4]);;

let LRW_WGEN_SQ6 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 6 (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                (ec_wgen k a1 a2 a3 a4 a6)) = ring_1 k`,
  LRW_SQ_TAC []);;

let LRW_WGEN_C6 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 6 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 3)
             (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a1 a2))
                         a3)`,
  LRW_REC_TAC `6` [LRW_WGEN_C4; LRW_WGEN_C5; LRW_WGEN_SQ6]);;

let LRW_WGEN_SQ7 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 7 (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                (ec_wgen k a1 a2 a3 a4 a6)) =
            ring_mul k (ring_of_num k 2) a1`,
  LRW_SQ_TAC [LRW_WGEN_C4]);;

let LRW_WGEN_C7 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 7 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 4)
             (ring_add k (ring_mul k (ring_of_num k 3)
                                     (ring_mul k (ring_pow k a1 2) a2))
              (ring_add k (ring_mul k (ring_of_num k 3) (ring_mul k a1 a3))
                          (ring_add k (ring_pow k a2 2) a4)))`,
  LRW_REC_TAC `7` [LRW_WGEN_C5; LRW_WGEN_C6; LRW_WGEN_SQ6; LRW_WGEN_SQ7]);;

let LRW_WGEN_SQ8 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 8 (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                (ec_wgen k a1 a2 a3 a4 a6)) =
            ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k a1 2))
                       (ring_mul k (ring_of_num k 2) a2)`,
  LRW_SQ_TAC [LRW_WGEN_C4; LRW_WGEN_C5]);;

let LRW_COEFF_8 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 8 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 5)
             (ring_add k (ring_mul k (ring_of_num k 4)
                                     (ring_mul k (ring_pow k a1 3) a2))
              (ring_add k (ring_mul k (ring_of_num k 6)
                                      (ring_mul k (ring_pow k a1 2) a3))
               (ring_add k (ring_mul k (ring_of_num k 3)
                                       (ring_mul k a1 (ring_pow k a2 2)))
                (ring_add k (ring_mul k (ring_of_num k 3) (ring_mul k a1 a4))
                            (ring_mul k (ring_of_num k 3)
                                        (ring_mul k a2 a3))))))`,
  LRW_REC_TAC `8` [LRW_WGEN_C6; LRW_WGEN_C7; LRW_WGEN_SQ7; LRW_WGEN_SQ8]);;

let LRW_WGEN_SQ9 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 9 (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                (ec_wgen k a1 a2 a3 a4 a6)) =
            ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a1 3))
             (ring_add k (ring_mul k (ring_of_num k 6) (ring_mul k a1 a2))
                         (ring_mul k (ring_of_num k 2) a3))`,
  LRW_SQ_TAC [LRW_WGEN_C4; LRW_WGEN_C5; LRW_WGEN_C6]);;

let LRW_WGEN_CUBE9 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 9 (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                      (poly_mul k (ec_wgen k a1 a2 a3 a4 a6)
                                  (ec_wgen k a1 a2 a3 a4 a6))) = ring_1 k`,
  LRW_SQ_TAC [LRW_WGEN_SQ6]);;

let LRW_COEFF_9 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 9 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 6)
             (ring_add k (ring_mul k (ring_of_num k 5)
                                     (ring_mul k (ring_pow k a1 4) a2))
              (ring_add k (ring_mul k (ring_of_num k 10)
                                      (ring_mul k (ring_pow k a1 3) a3))
               (ring_add k (ring_mul k (ring_of_num k 6)
                             (ring_mul k (ring_pow k a1 2) (ring_pow k a2 2)))
                (ring_add k (ring_mul k (ring_of_num k 6)
                                        (ring_mul k (ring_pow k a1 2) a4))
                 (ring_add k (ring_mul k (ring_of_num k 12)
                                         (ring_mul k a1 (ring_mul k a2 a3)))
                  (ring_add k (ring_pow k a2 3)
                   (ring_add k (ring_mul k (ring_of_num k 3)
                                           (ring_mul k a2 a4))
                    (ring_add k (ring_mul k (ring_of_num k 2)
                                            (ring_pow k a3 2))
                                a6))))))))`,
  LRW_REC_TAC `9` [LRW_COEFF_8; LRW_WGEN_C7; LRW_WGEN_SQ8; LRW_WGEN_SQ9;
                   LRW_WGEN_CUBE9]);;

let EC_WGEN_LOW = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> coeff 0 (ec_wgen k a1 a2 a3 a4 a6) = ring_0 k /\
            coeff 1 (ec_wgen k a1 a2 a3 a4 a6) = ring_0 k /\
            coeff 2 (ec_wgen k a1 a2 a3 a4 a6) = ring_0 k /\
            coeff 3 (ec_wgen k a1 a2 a3 a4 a6) = ring_1 k /\
            coeff 4 (ec_wgen k a1 a2 a3 a4 a6) = a1 /\
            coeff 5 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 2) a2 /\
            coeff 6 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 3)
             (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a1 a2))
                         a3) /\
            coeff 7 (ec_wgen k a1 a2 a3 a4 a6) =
            ring_add k (ring_pow k a1 4)
             (ring_add k (ring_mul k (ring_of_num k 3)
                                     (ring_mul k (ring_pow k a1 2) a2))
              (ring_add k (ring_mul k (ring_of_num k 3) (ring_mul k a1 a3))
                          (ring_add k (ring_pow k a2 2) a4)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LRW_WGEN_LOW3; LRW_WGEN_C4; LRW_WGEN_C5; LRW_WGEN_C6;
               LRW_WGEN_C7]);;

(* ------------------------------------------------------------------------- *)
(* The Laurent expansion at O as an embedding of the function field.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Orders of Laurent series: units, sums with higher-order terms, products.  *)
(* ------------------------------------------------------------------------- *)

let LRE_EMBED_HOM = prove
 (`!k:A ring.
        field k
        ==> field(laurent_field k) /\
            ring_homomorphism(powser_ring k (:1),laurent_field k)
                             (laurent_embed k) /\
            ring_homomorphism(poly_ring k (:1),laurent_field k)
                             (laurent_embed k)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LAURENT_FIELD) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `laurent_embed (k:A ring) = laurent_embed k o (\x. x)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_POLY_POWSER]);;

let LRE_EMBED_CONST = prove
 (`!(k:A ring) c.
        field k /\ c IN ring_carrier k
        ==> laurent_embed k (poly_const k c) IN
            ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
  ASM_SIMP_TAC[LRE_EMBED_HOM; POWSER_CONST]);;

let LRE_ORD_UNIQUE = prove
 (`!(k:A ring) z n.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(laurent_coeff k n z = ring_0 k) /\
        (!i. i < n ==> laurent_coeff k i z = ring_0 k)
        ==> ~(z = ring_0(laurent_field k)) /\ laurent_ord k z = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(laurent_coeff k n (ring_0(laurent_field k)) =
                   ring_0(k:A ring))` THEN
    ASM_SIMP_TAC[LRF_COEFF_0];
    ALL_TAC] THEN
  REWRITE_TAC[laurent_ord] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `m:int` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    DISJ_CASES_TAC(INT_ARITH `m:int < n \/ n < m \/ m = n`) THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let LRE_ORD_EMBED = prove
 (`!(k:A ring) s n.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\
        ~(coeff n s = ring_0 k) /\ (!m. m < n ==> coeff m s = ring_0 k)
        ==> laurent_embed k s IN ring_carrier(laurent_field k) /\
            ~(laurent_embed k s = ring_0(laurent_field k)) /\
            laurent_ord k (laurent_embed k s) = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `laurent_embed k s IN ring_carrier(laurent_field(k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
    ASM_SIMP_TAC[LRE_EMBED_HOM];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LRE_ORD_UNIQUE THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED; INT_POS; NUM_OF_INT_OF_NUM] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

let LRE_ORD_CONST = prove
 (`!(k:A ring) c.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> laurent_embed k (poly_const k c) IN
            ring_carrier(laurent_field k) /\
            ~(laurent_embed k (poly_const k c) = ring_0(laurent_field k)) /\
            laurent_ord k (laurent_embed k (poly_const k c)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LRE_ORD_EMBED THEN
  ASM_REWRITE_TAC[POWSER_CONST; COEFF_POLY_CONST; LT]);;

let LRE_ORD_1 = prove
 (`!k:A ring.
        field k
        ==> ~(ring_1(laurent_field k) = ring_0(laurent_field k)) /\
            laurent_ord k (ring_1(laurent_field k)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP LRE_EMBED_HOM) THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; GSYM POLY_CONST_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`] LRE_ORD_CONST) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]);;

let LRE_ORD_T = prove
 (`!k:A ring.
        field k
        ==> laurent_t k IN ring_carrier(laurent_field k) /\
            ~(laurent_t k = ring_0(laurent_field k)) /\
            laurent_ord k (laurent_t k) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[laurent_t] THEN
  MATCH_MP_TAC LRE_ORD_EMBED THEN
  ASM_SIMP_TAC[POWSER_VAR_UNIV; COEFF_POLY_VAR; FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[ARITH_RULE `m < 1 <=> m = 0`] THEN
  SIMP_TAC[ARITH_EQ]);;

let LRE_ORD_NEG = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k))
        ==> ring_neg (laurent_field k) z IN ring_carrier(laurent_field k) /\
            ~(ring_neg (laurent_field k) z = ring_0(laurent_field k)) /\
            laurent_ord k (ring_neg (laurent_field k) z) = laurent_ord k z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_neg (laurent_field k)
                    (z:((1->num)->A)#((1->num)->A)->bool)`;
                 `laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool)`]
    LRE_ORD_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[RING_NEG; LAURENT_COEFF_NEG] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; LAURENT_COEFF_IN_CARRIER; RING_NEG_0]);;

let LRE_ORD_INV = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k))
        ==> ring_inv (laurent_field k) z IN ring_carrier(laurent_field k) /\
            ~(ring_inv (laurent_field k) z = ring_0(laurent_field k)) /\
            laurent_ord k (ring_inv (laurent_field k) z) =
            --(laurent_ord k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LRE_EMBED_HOM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                 `ring_inv (laurent_field k)
                    (z:((1->num)->A)#((1->num)->A)->bool)`]
    LAURENT_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV; LRE_ORD_1] THEN
  INT_ARITH_TAC);;

let LRE_ORD_MUL = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k)) /\ ~(w = ring_0(laurent_field k))
        ==> ring_mul (laurent_field k) z w IN ring_carrier(laurent_field k) /\
            ~(ring_mul (laurent_field k) z w = ring_0(laurent_field k)) /\
            laurent_ord k (ring_mul (laurent_field k) z w) =
            laurent_ord k z + laurent_ord k w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LRE_EMBED_HOM; FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; LAURENT_ORD_MUL]);;

let LRE_ORD_POW = prove
 (`!(k:A ring) z n.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k))
        ==> ring_pow (laurent_field k) z n IN ring_carrier(laurent_field k) /\
            ~(ring_pow (laurent_field k) z n = ring_0(laurent_field k)) /\
            laurent_ord k (ring_pow (laurent_field k) z n) =
            &n * laurent_ord k z`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_1; LRE_ORD_1; INT_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                 `ring_pow (laurent_field k)
                    (z:((1->num)->A)#((1->num)->A)->bool) n`]
    LRE_ORD_MUL) THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

let LRE_ORD_ADD_LOW = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k)) /\
        (!i. i <= laurent_ord k z ==> laurent_coeff k i w = ring_0 k)
        ==> ~(ring_add (laurent_field k) z w = ring_0(laurent_field k)) /\
            laurent_ord k (ring_add (laurent_field k) z w) = laurent_ord k z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LRE_ORD_UNIQUE THEN
  ASM_SIMP_TAC[RING_ADD; LAURENT_COEFF_ADD; INT_LE_REFL; INT_LT_IMP_LE] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO; LAURENT_COEFF_IN_CARRIER;
               RING_0]);;

let LRE_ORD_ADD_LT = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k)) /\
        (w = ring_0(laurent_field k) \/
         ~(w = ring_0(laurent_field k)) /\
         laurent_ord k z < laurent_ord k w)
        ==> ~(ring_add (laurent_field k) z w = ring_0(laurent_field k)) /\
            laurent_ord k (ring_add (laurent_field k) z w) = laurent_ord k z`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  MATCH_MP_TAC LRE_ORD_ADD_LOW THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:int` THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> (q ==> r) ==> (p ==> r)`) THEN
  UNDISCH_TAC `laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool) <
               laurent_ord k w` THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Orders of u(x) and u(x) + v(x) y for x of order -2 and y of order -3.     *)
(* ------------------------------------------------------------------------- *)

let LRE_POLY_TOP = prove
 (`!(k:A ring) psi x u.
        field k /\
        ring_homomorphism(poly_ring k (:1),laurent_field k) psi /\
        (!c. c IN ring_carrier k
             ==> psi(poly_const k c) = laurent_embed k (poly_const k c)) /\
        psi(poly_var k one) = x /\
        u IN ring_carrier(poly_ring k (:1)) /\ ~(u = poly_0 k)
        ==> coeff (poly_deg k u) u IN ring_carrier k /\
            ~(coeff (poly_deg k u) u = ring_0 k) /\
            ?q. q IN ring_carrier(poly_ring k (:1)) /\
                (poly_deg k q < poly_deg k u \/ q = poly_0 k) /\
                psi u =
                ring_add (laurent_field k)
                  (ring_mul (laurent_field k)
                     (laurent_embed k (poly_const k (coeff (poly_deg k u) u)))
                     (ring_pow (laurent_field k) x (poly_deg k u)))
                  (psi q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    MATCH_MP_TAC POLY_TOP_NONZERO THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:(1->num)->A`] POLY_TOP_TAIL) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:(1->num)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  SUBGOAL_THEN
   `poly_const k (coeff (poly_deg k u) u) IN ring_carrier(poly_ring k (:1)) /\
    poly_var k one IN ring_carrier(poly_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_CONST; POLY_VAR_UNIV]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th; RING_MUL; RING_POW]));;

let LRE_POLY_ORD = prove
 (`!(k:A ring) psi x e u.
        field k /\
        ring_homomorphism(poly_ring k (:1),laurent_field k) psi /\
        (!c. c IN ring_carrier k
             ==> psi(poly_const k c) = laurent_embed k (poly_const k c)) /\
        psi(poly_var k one) = x /\
        x IN ring_carrier(laurent_field k) /\
        ~(x = ring_0(laurent_field k)) /\
        laurent_ord k x = --(&e) /\ ~(e = 0) /\
        u IN ring_carrier(poly_ring k (:1)) /\ ~(u = poly_0 k)
        ==> ~(psi u = ring_0(laurent_field k)) /\
            laurent_ord k (psi u) = --(&(e * poly_deg k u))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT
   `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ j ==> l <=>
    a /\ b /\ c /\ d /\ e /\ f /\ g /\ h ==> i /\ j ==> l`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!n (u:(1->num)->A).
        poly_deg k u = n /\ u IN ring_carrier(poly_ring k (:1)) /\
        ~(u = poly_0 k)
        ==> ~(psi u = ring_0(laurent_field k)) /\
            laurent_ord k (psi u) = --(&(e * n))`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `u:(1->num)->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool`;
                 `x:((1->num)->A)#((1->num)->A)->bool`; `u:(1->num)->A`]
    LRE_POLY_TOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    rand(concl th) = `n:num`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `coeff n (u:(1->num)->A)`] LRE_ORD_CONST) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
                 `n:num`] LRE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
      (laurent_embed k (poly_const k (coeff n (u:(1->num)->A))))
      (ring_pow (laurent_field k)
         (x:((1->num)->A)#((1->num)->A)->bool) n) IN
    ring_carrier(laurent_field k) /\
    ~(ring_mul (laurent_field k)
       (laurent_embed k (poly_const k (coeff n (u:(1->num)->A))))
       (ring_pow (laurent_field k)
          (x:((1->num)->A)#((1->num)->A)->bool) n) =
      ring_0(laurent_field k)) /\
    laurent_ord k
     (ring_mul (laurent_field k)
       (laurent_embed k (poly_const k (coeff n (u:(1->num)->A))))
       (ring_pow (laurent_field k)
          (x:((1->num)->A)#((1->num)->A)->bool) n)) =
    --(&(e * n))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `laurent_embed k (poly_const k (coeff n (u:(1->num)->A)))`;
      `ring_pow (laurent_field k)
         (x:((1->num)->A)#((1->num)->A)->bool) n`] LRE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) q IN
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_mul (laurent_field k)
      (laurent_embed k (poly_const k (coeff n (u:(1->num)->A))))
      (ring_pow (laurent_field k)
         (x:((1->num)->A)#((1->num)->A)->bool) n)`;
    `(psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) q`]
   LRE_ORD_ADD_LT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q:(1->num)->A = poly_0 k` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN `poly_deg k (q:(1->num)->A) < n` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `poly_deg k (q:(1->num)->A)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q:(1->num)->A`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT; LT_MULT_LCANCEL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[]]);;

let LRE_PARITY = prove
 (`!a b. ~(2 * a = 2 * b + 3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]);;

let LRE_PAIR_ORD = prove
 (`!(k:A ring) psi x y u v.
        field k /\
        ring_homomorphism(poly_ring k (:1),laurent_field k) psi /\
        (!c. c IN ring_carrier k
             ==> psi(poly_const k c) = laurent_embed k (poly_const k c)) /\
        psi(poly_var k one) = x /\
        x IN ring_carrier(laurent_field k) /\
        ~(x = ring_0(laurent_field k)) /\ laurent_ord k x = --(&2) /\
        y IN ring_carrier(laurent_field k) /\
        ~(y = ring_0(laurent_field k)) /\ laurent_ord k y = --(&3) /\
        u IN ring_carrier(poly_ring k (:1)) /\
        v IN ring_carrier(poly_ring k (:1)) /\
        ~(u = poly_0 k /\ v = poly_0 k)
        ==> ~(ring_add (laurent_field k) (psi u)
                (ring_mul (laurent_field k) (psi v) y) =
              ring_0(laurent_field k)) /\
            laurent_ord k
              (ring_add (laurent_field k) (psi u)
                (ring_mul (laurent_field k) (psi v) y)) =
            --(&(ec_wdeg k (u,v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) u IN
    ring_carrier(laurent_field k) /\
    psi v IN ring_carrier(laurent_field k) /\
    psi(poly_0 k) = ring_0(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool`;
                 `x:((1->num)->A)#((1->num)->A)->bool`; `2`]
    LRE_POLY_ORD) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
  ASM_CASES_TAC `v:(1->num)->A = poly_0 k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; ec_wdeg];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_wdeg] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
      ((psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) v) y IN
    ring_carrier(laurent_field k) /\
    ~(ring_mul (laurent_field k) (psi v) y = ring_0(laurent_field k)) /\
    laurent_ord k (ring_mul (laurent_field k) (psi v) y) =
    --(&(2 * poly_deg k v + 3))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `(psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) v`;
                   `y:((1->num)->A)#((1->num)->A)->bool`] LRE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `u:(1->num)->A = poly_0 k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; POLY_DEG_0] THEN
    REWRITE_TAC[ARITH_RULE `MAX (2 * 0) n = n`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:(1->num)->A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`poly_deg k (u:(1->num)->A)`;
                `poly_deg k (v:(1->num)->A)`] LRE_PARITY) THEN
  DISCH_TAC THEN
  ASM_CASES_TAC
   `2 * poly_deg k (u:(1->num)->A) < 2 * poly_deg k (v:(1->num)->A) + 3`
  THENL
   [SUBGOAL_THEN
     `ring_add (laurent_field k)
        ((psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) u)
        (ring_mul (laurent_field k) (psi v) y) =
      ring_add (laurent_field k) (ring_mul (laurent_field k) (psi v) y)
        (psi u)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_mul (laurent_field k)
                      ((psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                       v) y`;
                   `(psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                    u`] LRE_ORD_ADD_LT) THEN
    ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[INT_NEG_EQ; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`;
                   `(psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                    u`;
                   `ring_mul (laurent_field k)
                      ((psi:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                       v) y`] LRE_ORD_ADD_LT) THEN
    ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[INT_NEG_EQ; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The series w, x = t / w and y = -1 / w, and the curve equation for (x,y). *)
(* ------------------------------------------------------------------------- *)

let LRE_W = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> laurent_embed f (ec_wgen f a1 a2 a3 a4 a6) IN
            ring_carrier(laurent_field f) /\
            ~(laurent_embed f (ec_wgen f a1 a2 a3 a4 a6) =
              ring_0(laurent_field f)) /\
            laurent_ord f (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)) = &3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WGEN_LOW) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WGEN_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LRE_ORD_EMBED THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[ARITH_RULE `m < 3 <=> m = 0 \/ m = 1 \/ m = 2`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let LRE_XY = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_div (laurent_field f) (laurent_t f)
              (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)) IN
            ring_carrier(laurent_field f) /\
            ~(ring_div (laurent_field f) (laurent_t f)
                (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)) =
              ring_0(laurent_field f)) /\
            laurent_ord f
              (ring_div (laurent_field f) (laurent_t f)
                 (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6))) = --(&2) /\
            ring_neg (laurent_field f)
              (ring_inv (laurent_field f)
                 (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6))) IN
            ring_carrier(laurent_field f) /\
            ~(ring_neg (laurent_field f)
                (ring_inv (laurent_field f)
                   (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6))) =
              ring_0(laurent_field f)) /\
            laurent_ord f
              (ring_neg (laurent_field f)
                (ring_inv (laurent_field f)
                   (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)))) = --(&3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_W) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6)`]
    LRE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` LRE_ORD_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `ring_inv (laurent_field f)
                    (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6))`]
    LRE_ORD_NEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `laurent_t (f:A ring)`;
                 `ring_inv (laurent_field f)
                    (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6))`]
    LRE_ORD_MUL) THEN
  ASM_REWRITE_TAC[ring_div] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let LRE_CURVE_ALG = prove
 (`!(r:B ring) a1 a2 a3 a4 a6 t w v.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        t IN ring_carrier r /\ w IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r w v = ring_1 r /\
        ec_wgform r a1 a2 a3 a4 a6 t w = w
        ==> ring_add r (ring_pow r (ring_neg r v) 2)
              (ring_add r
                 (ring_mul r a1 (ring_mul r (ring_mul r t v) (ring_neg r v)))
                 (ring_mul r a3 (ring_neg r v))) =
            ring_add r (ring_pow r (ring_mul r t v) 3)
              (ring_add r (ring_mul r a2 (ring_pow r (ring_mul r t v) 2))
                 (ring_add r (ring_mul r a4 (ring_mul r t v)) a6))`,
  REWRITE_TAC[ec_wgform] THEN RING_TAC);;

let LRE_CURVE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_curve(laurent_field f,
                     laurent_embed f (poly_const f a1),
                     laurent_embed f (poly_const f a2),
                     laurent_embed f (poly_const f a3),
                     laurent_embed f (poly_const f a4),
                     laurent_embed f (poly_const f a6))
              (SOME(ring_div (laurent_field f) (laurent_t f)
                      (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)),
                    ring_neg (laurent_field f)
                      (ring_inv (laurent_field f)
                         (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_XY) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_W) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WGEN_IN_CARRIER) THEN
  MP_TAC(ISPEC `f:A ring` LRE_EMBED_HOM) THEN
  MP_TAC(ISPEC `f:A ring` LRE_ORD_T) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_wgform (laurent_field f)
      (laurent_embed f (poly_const f a1)) (laurent_embed f (poly_const f a2))
      (laurent_embed f (poly_const f a3)) (laurent_embed f (poly_const f a4))
      (laurent_embed f (poly_const f a6)) (laurent_t f)
      (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6)) =
    laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_t] THEN
    MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_WGEN_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LRW_WGFORM_HOM THEN
    ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_curve] THEN REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC LRE_CURVE_ALG THEN
  EXISTS_TAC `laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6)` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; LRE_EMBED_CONST]);;

let LRE_LAURENT_SPEC = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),laurent_field f)
                             (ec_laurent(f,a1,a2,a3,a4,a6)) /\
            (!c. c IN ring_carrier f
                 ==> ec_laurent(f,a1,a2,a3,a4,a6)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     laurent_embed f (poly_const f c)) /\
            ec_laurent(f,a1,a2,a3,a4,a6)
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
            ring_div (laurent_field f) (laurent_t f)
                     (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)) /\
            ec_laurent(f,a1,a2,a3,a4,a6)
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
            ring_neg (laurent_field f)
              (ring_inv (laurent_field f)
                        (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_laurent] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_XY) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_CURVE) THEN
  MP_TAC(ISPEC `f:A ring` LRE_EMBED_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = ring_div (laurent_field f) (laurent_t f)
          (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6))` THEN
  ABBREV_TAC
   `y = ring_neg (laurent_field f)
          (ring_inv (laurent_field f)
             (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6)))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `laurent_field (f:A ring)`;
                 `laurent_embed (f:A ring)`;
                 `x:((1->num)->A)#((1->num)->A)->bool`] RATFUN_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `laurent_field (f:A ring)`;
                 `laurent_embed (f:A ring)`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:((1->num)->A)#((1->num)->A)->bool`;
                 `y:((1->num)->A)#((1->num)->A)->bool`] ECFSUBST_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`;
      `\p. ratfun_eval f (laurent_field f) (laurent_embed f) p
             (x:((1->num)->A)#((1->num)->A)->bool)`;
      `x:((1->num)->A)#((1->num)->A)->bool`; `2`; `p:(1->num)->A`]
     LRE_POLY_ORD)) THEN
    ASM_SIMP_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:ecL->((1->num)->A)#((1->num)->A)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ec_fpoly; ec_X; ec_Y] THEN
  ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_CONST; POLY_VAR_UNIV;
               POLY_0_1_IN_RING] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_RZERO;
               RING_ADD_LZERO; LRE_EMBED_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The values of ec_laurent on the coordinate ring, and the main results.    *)
(* ------------------------------------------------------------------------- *)

let LRE_LAURENT_FEMBED = prove
 (`!f a1 a2 a3 a4 a6:A u v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1))
        ==> ec_laurent(f,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
            ring_add (laurent_field f)
              (ratfun_eval f (laurent_field f) (laurent_embed f) u
                 (ring_div (laurent_field f) (laurent_t f)
                    (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6))))
              (ring_mul (laurent_field f)
                 (ratfun_eval f (laurent_field f) (laurent_embed f) v
                    (ring_div (laurent_field f) (laurent_t f)
                       (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6))))
                 (ring_neg (laurent_field f)
                    (ring_inv (laurent_field f)
                       (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_LAURENT_SPEC) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_XY) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  MP_TAC(ISPEC `f:A ring` LRE_EMBED_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = ring_div (laurent_field f) (laurent_t f)
          (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6))` THEN
  ABBREV_TAC
   `y = ring_neg (laurent_field f)
          (ring_inv (laurent_field f)
             (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6)))` THEN
  ABBREV_TAC `L = ec_laurent(f:A ring,a1,a2,a3,a4,a6)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> (L:ecL->((1->num)->A)#((1->num)->A)->bool)
              (ec_fpoly(f,a1,a2,a3,a4,a6) p) =
            ratfun_eval f (laurent_field f) (laurent_embed f) p x`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
    REWRITE_TAC[ratfun_eval] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`f:A ring`; `laurent_field (f:A ring)`; `(:1)`;
      `\c. laurent_embed f (poly_const f (c:A))`;
      `\v:1. (x:((1->num)->A)#((1->num)->A)->bool)`;
      `(L:ecL->((1->num)->A)#((1->num)->A)->bool) o
       ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
      `p:(1->num)->A`] POLY_EXTEND_UNIQUE) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FORALL_ONE_THM; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RATFUN_EVAL_CONST_HOM THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      UNDISCH_TAC
       `(L:ecL->((1->num)->A)#((1->num)->A)->bool)
          (ec_fembed (f,a1,a2,a3,a4,a6) (ec_X f)) = x` THEN
      REWRITE_TAC[ec_fpoly; ec_X] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_FEMBED_PAIR] THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6) u IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f,a1,a2,a3,a4,a6) v IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FPOLY_NONZERO; EC_FEMBED_NONZERO]; ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) o
    check (fun th -> rand(concl th) =
                     `L:ecL->((1->num)->A)#((1->num)->A)->bool`)));;

let LRE_COORD_ZERO = prove
 (`!f a1 a2 a3 a4 a6:A u v.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ((u,v) = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) <=>
             u = poly_0 f /\ v = poly_0 f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_LINEAR_CUBIC) THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let LRE_UNIF_ALG = prove
 (`!f t w:A.
        field f /\ t IN ring_carrier f /\ w IN ring_carrier f /\
        ~(w = ring_0 f)
        ==> ring_neg f (ring_div f (ring_div f t w)
                          (ring_neg f (ring_inv f w))) = t`,
  FIELD_TAC);;

let EC_LAURENT = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),laurent_field f)
                             (ec_laurent(f,a1,a2,a3,a4,a6)) /\
            (!c. c IN ring_carrier f
                 ==> ec_laurent(f,a1,a2,a3,a4,a6)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     laurent_embed f (poly_const f c)) /\
            ec_laurent(f,a1,a2,a3,a4,a6)
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
            ring_div (laurent_field f) (laurent_t f)
                     (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)) /\
            ec_laurent(f,a1,a2,a3,a4,a6)
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
            ring_neg (laurent_field f)
              (ring_inv (laurent_field f)
                        (laurent_embed f (ec_wgen f a1 a2 a3 a4 a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_LAURENT_SPEC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[EC_FFIELD_BASICS; TRIVIAL_RING_10; FIELD_NONTRIVIAL;
               LRE_EMBED_HOM]);;

let EC_LAURENT_UNIFORMIZER = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_laurent(f,a1,a2,a3,a4,a6)
              (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) =
            laurent_t f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LAURENT) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FEMBED_NONZERO]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `ec_laurent(f:A ring,a1,a2,a3,a4,a6)`))
  THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `laurent_field(f:A ring)`;
                 `ec_laurent(f:A ring,a1,a2,a3,a4,a6)`]
    FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `laurent_field(f:A ring)`;
                 `ec_laurent(f:A ring,a1,a2,a3,a4,a6)`]
    RING_HOMOMORPHISM_NEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_DIV] THEN
  MATCH_MP_TAC LRE_UNIF_ALG THEN
  ASM_SIMP_TAC[LRE_EMBED_HOM; LRE_W; LRE_ORD_T]);;

let EC_LAURENT_EMBED_ORD = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> laurent_ord f
              (ec_laurent(f,a1,a2,a3,a4,a6) (ec_fembed(f,a1,a2,a3,a4,a6) g)) =
            --(&(ec_wdeg f g))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `g:((1->num)->A)#((1->num)->A)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A`
   (X_CHOOSE_THEN `v:(1->num)->A` SUBST1_TAC)) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `u:(1->num)->A`; `v:(1->num)->A`]
    EC_COORDINATE_RING_CARRIER) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `u:(1->num)->A`; `v:(1->num)->A`] LRE_COORD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LRE_LAURENT_FEMBED] THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRE_XY) THEN
  MP_TAC(ISPEC `f:A ring` LRE_EMBED_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = ring_div (laurent_field f) (laurent_t f)
          (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6))` THEN
  ABBREV_TAC
   `y = ring_neg (laurent_field f)
          (ring_inv (laurent_field f)
             (laurent_embed f (ec_wgen (f:A ring) a1 a2 a3 a4 a6)))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `laurent_field (f:A ring)`;
                 `laurent_embed (f:A ring)`;
                 `x:((1->num)->A)#((1->num)->A)->bool`] RATFUN_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`;
    `\p. ratfun_eval f (laurent_field f) (laurent_embed f) p
           (x:((1->num)->A)#((1->num)->A)->bool)`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `y:((1->num)->A)#((1->num)->A)->bool`;
    `u:(1->num)->A`; `v:(1->num)->A`] LRE_PAIR_ORD)) THEN
  ASM_SIMP_TAC[]);;

let EC_LAURENT_ORD = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> laurent_ord f (ec_laurent(f,a1,a2,a3,a4,a6) z) =
            ec_ford(f,a1,a2,a3,a4,a6) NONE z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LAURENT) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    let th1 = CONJUNCT1 th in
    ASSUME_TAC th1 THEN
    ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th1)) THEN
  SUBGOAL_THEN
   `!g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
          h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
          ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
          ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
          ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                   (ec_fembed(f,a1,a2,a3,a4,a6) h) =
          ec_fembed(f:A ring,a1,a2,a3,a4,a6) g
          ==> laurent_ord f (ec_laurent(f,a1,a2,a3,a4,a6) z) =
              &(ec_wdeg f h) - &(ec_wdeg f g)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `g:((1->num)->A)#((1->num)->A)`] EC_LAURENT_EMBED_ORD) THEN
    MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `h:((1->num)->A)#((1->num)->A)`] EC_LAURENT_EMBED_ORD) THEN
    MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `g:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
    MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `h:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `ec_laurent(f:A ring,a1,a2,a3,a4,a6)` o
      check (fun th -> is_eq(concl th) &&
                       is_comb(lhs(concl th)) &&
                       can (term_match [] `ring_mul r (x:B) y`)
                           (lhs(concl th)))) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ec_laurent(f:A ring,a1,a2,a3,a4,a6) z`;
      `ec_laurent(f:A ring,a1,a2,a3,a4,a6)
         (ec_fembed(f,a1,a2,a3,a4,a6) h)`] LAURENT_ORD_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `laurent_field(f:A ring)`;
                     `ec_laurent(f:A ring,a1,a2,a3,a4,a6)`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      DISCH_THEN(MP_TAC o AP_TERM `laurent_ord (f:A ring)`) THEN
      REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `z:ecL`] EC_FTRANS_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ec_ford] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `m:int` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:((1->num)->A)#((1->num)->A)`;
                         `h:((1->num)->A)#((1->num)->A)`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `z:ecL`] EC_FFIELD_REP) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The first Laurent coefficients of x and y.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Expanding sums over 0..n, and the first coefficients of an inverse        *)
(* power series.                                                             *)
(* ------------------------------------------------------------------------- *)

let LRX_RING_SUM_NUMSEG = prove
 (`!r (g:num->A).
        (!i. g i IN ring_carrier r)
        ==> ring_sum r (0..0) g = g 0 /\
            !n. ring_sum r (0..SUC n) g =
                ring_add r (ring_sum r (0..n) g) (g(SUC n))`,
  SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0]);;

(* Expand ring_sum r (0..n) g, n a numeral, into g 0 + ... + g n. The        *)
(* theorems ths prove (by rewriting) the carrier facts of the factors of     *)
(* the summand, which is a product of factors (RING_MUL).                    *)

let LRX_SUM_CONV =
  let pth = LRX_RING_SUM_NUMSEG
  and gv = `g:num->A` and rv = `r:A ring`
  and ptm = `!i. (g:num->A) i IN ring_carrier(r:A ring)`
  and zero = `0` and suc = `SUC` and aty = `:A` in
  fun ths ->
    let ctac = GEN_TAC THEN BETA_TAC THEN
               REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
               REWRITE_TAC ths in
    fun tm ->
      let ra,g = dest_comb tm in
      let rs,s = dest_comb ra in
      let rsum,r = dest_comb rs in
      if not(is_const rsum && fst(dest_const rsum) = "ring_sum")
      then failwith "LRX_SUM_CONV" else
      let n0 = rand s in
      if not(is_numeral n0) || lhand s <> zero
      then failwith "LRX_SUM_CONV" else
      let ty = hd(snd(dest_type(type_of r))) in
      let ctm = vsubst [g,inst [ty,aty] gv; r,inst [ty,aty] rv]
                       (inst [ty,aty] ptm) in
      let cth = TAC_PROOF(([],ctm),ctac) in
      let th = MATCH_MP pth cth in
      let th0 = CONJUNCT1 th and thS = CONJUNCT2 th in
      let rec conv t =
        let k = dest_small_numeral(rand(rand(rator t))) in
        if k = 0 then REWR_CONV th0 t else
        let m = mk_small_numeral(k - 1) in
        let eq = SYM(NUM_SUC_CONV(mk_comb(suc,m))) in
        (RATOR_CONV(RAND_CONV(RAND_CONV(K eq))) THENC
         REWR_CONV(SPEC m thS) THENC LAND_CONV conv) t in
      conv tm;;

(* The coefficients 0..6 of the inverse of u, given those of u (which are    *)
(* the coefficients 3..9 of w).                                              *)

let LRX_INV_COEFFS = prove
 (`!(k:A ring) u v a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        (!i. coeff i u IN ring_carrier k) /\
        (!i. coeff i v IN ring_carrier k) /\
        poly_mul k u v = poly_1 k /\
        coeff 0 u = ring_1 k /\ coeff 1 u = a1 /\
        coeff 2 u = ring_add k (ring_pow k a1 2) a2 /\
        coeff 3 u =
        ring_add k (ring_pow k a1 3)
         (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a1 a2)) a3) /\
        coeff 4 u =
        ring_add k (ring_pow k a1 4)
         (ring_add k (ring_mul k (ring_of_num k 3)
                                 (ring_mul k (ring_pow k a1 2) a2))
          (ring_add k (ring_mul k (ring_of_num k 3) (ring_mul k a1 a3))
                      (ring_add k (ring_pow k a2 2) a4))) /\
        coeff 5 u =
        ring_add k (ring_pow k a1 5)
         (ring_add k (ring_mul k (ring_of_num k 4)
                                 (ring_mul k (ring_pow k a1 3) a2))
          (ring_add k (ring_mul k (ring_of_num k 6)
                                  (ring_mul k (ring_pow k a1 2) a3))
           (ring_add k (ring_mul k (ring_of_num k 3)
                                   (ring_mul k a1 (ring_pow k a2 2)))
            (ring_add k (ring_mul k (ring_of_num k 3) (ring_mul k a1 a4))
                        (ring_mul k (ring_of_num k 3)
                                    (ring_mul k a2 a3)))))) /\
        coeff 6 u =
        ring_add k (ring_pow k a1 6)
         (ring_add k (ring_mul k (ring_of_num k 5)
                                 (ring_mul k (ring_pow k a1 4) a2))
          (ring_add k (ring_mul k (ring_of_num k 10)
                                  (ring_mul k (ring_pow k a1 3) a3))
           (ring_add k (ring_mul k (ring_of_num k 6)
                         (ring_mul k (ring_pow k a1 2) (ring_pow k a2 2)))
            (ring_add k (ring_mul k (ring_of_num k 6)
                                    (ring_mul k (ring_pow k a1 2) a4))
             (ring_add k (ring_mul k (ring_of_num k 12)
                                     (ring_mul k a1 (ring_mul k a2 a3)))
              (ring_add k (ring_pow k a2 3)
               (ring_add k (ring_mul k (ring_of_num k 3) (ring_mul k a2 a4))
                (ring_add k (ring_mul k (ring_of_num k 2) (ring_pow k a3 2))
                            a6))))))))
        ==> coeff 0 v = ring_1 k /\
            coeff 1 v = ring_neg k a1 /\
            coeff 2 v = ring_neg k a2 /\
            coeff 3 v = ring_neg k a3 /\
            coeff 4 v = ring_neg k (ring_add k (ring_mul k a1 a3) a4) /\
            coeff 5 v =
            ring_neg k (ring_add k (ring_mul k (ring_pow k a1 2) a3)
                         (ring_add k (ring_mul k a1 a4) (ring_mul k a2 a3))) /\
            coeff 6 v =
            ring_neg k
             (ring_add k (ring_mul k (ring_pow k a1 3) a3)
              (ring_add k (ring_mul k (ring_pow k a1 2) a4)
               (ring_add k (ring_mul k (ring_of_num k 2)
                                       (ring_mul k a1 (ring_mul k a2 a3)))
                (ring_add k (ring_mul k a2 a4)
                            (ring_add k (ring_pow k a3 2) a6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. coeff n (poly_mul k (u:(1->num)->A) v) =
        if n = 0 then ring_1 k else ring_0 k`
  MP_TAC THENL [ASM_REWRITE_TAC[COEFF_POLY_1]; ALL_TAC] THEN
  REWRITE_TAC[COEFF_POLY_MUL] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun n -> MP_TAC(SPEC n th))
    [`6`; `5`; `4`; `3`; `2`; `1`; `0`]) THEN
  W(fun (asl,w) ->
     let ths = filter (fun th -> is_forall(concl th)) (map snd asl) in
     CONV_TAC(ONCE_DEPTH_CONV(LRX_SUM_CONV ths))) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  MAP_EVERY (fun tm -> DISCH_THEN(fun e ->
      SUBGOAL_THEN tm SUBST_ALL_TAC THENL [MP_TAC e THEN RING_TAC; ALL_TAC]))
   [`coeff 0 (v:(1->num)->A) = ring_1 k`;
    `coeff 1 (v:(1->num)->A) = ring_neg k a1`;
    `coeff 2 (v:(1->num)->A) = ring_neg k a2`;
    `coeff 3 (v:(1->num)->A) = ring_neg k a3`;
    `coeff 4 (v:(1->num)->A) = ring_neg k (ring_add k (ring_mul k a1 a3) a4)`;
    `coeff 5 (v:(1->num)->A) =
     ring_neg k (ring_add k (ring_mul k (ring_pow k a1 2) a3)
                  (ring_add k (ring_mul k a1 a4) (ring_mul k a2 a3)))`;
    `coeff 6 (v:(1->num)->A) =
     ring_neg k
      (ring_add k (ring_mul k (ring_pow k a1 3) a3)
       (ring_add k (ring_mul k (ring_pow k a1 2) a4)
        (ring_add k (ring_mul k (ring_of_num k 2)
                                (ring_mul k a1 (ring_mul k a2 a3)))
         (ring_add k (ring_mul k a2 a4)
                     (ring_add k (ring_pow k a3 2) a6)))))`] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* w = t^3 u with u a unit power series, and v = 1 / u, so that w v = t^3.   *)
(* ------------------------------------------------------------------------- *)

let LRX_WGEN_SHIFT = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ?u. u IN ring_carrier(powser_ring k (:1)) /\
                (!i. coeff i u = coeff (i + 3) (ec_wgen k a1 a2 a3 a4 a6)) /\
                ec_wgen k a1 a2 a3 a4 a6 =
                ring_mul (powser_ring k (:1))
                  (ring_pow (powser_ring k (:1)) (poly_var k one) 3) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WGEN_LOW) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WGEN_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = ec_wgen (k:A ring) a1 a2 a3 a4 a6` THEN
  REWRITE_TAC[LRW_POWSER1_CARRIER] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?u:(1->num)->A. !i. coeff i u = coeff (i + 3) w`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\m:1->num. coeff (m one + 3) (w:(1->num)->A)` THEN
    REWRITE_TAC[COEFF];
    ALL_TAC] THEN
  EXISTS_TAC `u:(1->num)->A` THEN ASM_REWRITE_TAC[LRW_POWSER1_CARRIER] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  SUBGOAL_THEN `ring_powerseries k (u:(1->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POWERSERIES_COEFF]; ALL_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_VARPOW_MUL] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[SUB_ADD; GSYM NOT_LT] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `(d:num) < 3 ==> d = 0 \/ d = 1 \/ d = 2`)) THEN
  ASM_REWRITE_TAC[]);;

let LRX_WGEN_INVERSE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ?v. v IN ring_carrier(powser_ring k (:1)) /\
                ring_mul (powser_ring k (:1)) (ec_wgen k a1 a2 a3 a4 a6) v =
                ring_pow (powser_ring k (:1)) (poly_var k one) 3 /\
                coeff 0 v = ring_1 k /\
                coeff 1 v = ring_neg k a1 /\
                coeff 2 v = ring_neg k a2 /\
                coeff 3 v = ring_neg k a3 /\
                coeff 4 v = ring_neg k (ring_add k (ring_mul k a1 a3) a4) /\
                coeff 5 v =
                ring_neg k
                 (ring_add k (ring_mul k (ring_pow k a1 2) a3)
                             (ring_add k (ring_mul k a1 a4)
                                         (ring_mul k a2 a3))) /\
                coeff 6 v =
                ring_neg k
                 (ring_add k (ring_mul k (ring_pow k a1 3) a3)
                  (ring_add k (ring_mul k (ring_pow k a1 2) a4)
                   (ring_add k (ring_mul k (ring_of_num k 2)
                                           (ring_mul k a1 (ring_mul k a2 a3)))
                    (ring_add k (ring_mul k a2 a4)
                                (ring_add k (ring_pow k a3 2) a6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRX_WGEN_SHIFT) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WGEN_IN_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRW_COEFF_9) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRW_COEFF_8) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_WGEN_LOW) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[LRW_POWSER1_CARRIER]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `ring_unit (powser_ring k (:1)) (u:(1->num)->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    MP_TAC(ISPEC `u:(1->num)->A` COEFF_0) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv (powser_ring k (:1)) (u:(1->num)->A)` THEN
  SUBGOAL_THEN
   `ring_inv (powser_ring k (:1)) (u:(1->num)->A) IN
    ring_carrier(powser_ring k (:1)) /\
    ring_mul (powser_ring k (:1)) u (ring_inv (powser_ring k (:1)) u) =
    ring_1 (powser_ring k (:1))`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv (powser_ring k (:1)) (u:(1->num)->A)`,
           `v:(1->num)->A`) THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; POWSER_VAR_UNIV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC LRX_INV_COEFFS THEN EXISTS_TAC `u:(1->num)->A` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LRW_POWSER1_CARRIER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orders from coefficients, and t / w = v / t^2, 1 / w = v / t^3 in the     *)
(* Laurent series field.                                                     *)
(* ------------------------------------------------------------------------- *)

let LRX_FIELD_DIV = prove
 (`!f x y z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(x = ring_0 f) /\
        ring_mul f y z = ring_pow f x 3
        ==> ring_div f x y = ring_div f z (ring_pow f x 2) /\
            ring_inv f y = ring_div f z (ring_pow f x 3)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRX_LAURENT_DIV = prove
 (`!(f:A ring) w v.
        field f /\
        w IN ring_carrier(powser_ring f (:1)) /\
        v IN ring_carrier(powser_ring f (:1)) /\
        ring_mul (powser_ring f (:1)) w v =
        ring_pow (powser_ring f (:1)) (poly_var f one) 3
        ==> laurent_embed f v IN ring_carrier(laurent_field f) /\
            laurent_t f IN ring_carrier(laurent_field f) /\
            ring_div (laurent_field f) (laurent_t f) (laurent_embed f w) =
            ring_div (laurent_field f) (laurent_embed f v)
                     (ring_pow (laurent_field f) (laurent_t f) 2) /\
            ring_inv (laurent_field f) (laurent_embed f w) =
            ring_div (laurent_field f) (laurent_embed f v)
                     (ring_pow (laurent_field f) (laurent_t f) 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(powser_ring f (:1))
        ==> laurent_embed f x IN ring_carrier(laurent_field (f:A ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (f:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_t f IN ring_carrier(laurent_field (f:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_t] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[POWSER_VAR_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(laurent_t f = ring_0(laurent_field (f:A ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_t] THEN
    MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field (f:A ring)`;
                   `laurent_embed (f:A ring)`; `poly_var (f:A ring) one`]
           RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POWSER_VAR_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POWSER_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o AP_TERM `coeff 1:((1->num)->A)->A`) THEN
    REWRITE_TAC[COEFF_POLY_VAR; COEFF_POLY_0] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC LRX_FIELD_DIV THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field (f:A ring)`;
                 `laurent_embed (f:A ring)`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`powser_ring (f:A ring) (:1)`; `laurent_field (f:A ring)`;
                 `laurent_embed (f:A ring)`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`poly_var (f:A ring) one`; `3`]) THEN
  REWRITE_TAC[POWSER_VAR_UNIV; GSYM laurent_t] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o SPECL [`w:(1->num)->A`; `v:(1->num)->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The first Laurent coefficients of x and y (Silverman IV.1.1(a)).          *)
(* ------------------------------------------------------------------------- *)

let EC_LAURENT_X = prove
 (`!f a1 a2 a3 a4 a6:A lx.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        lx = ec_laurent(f,a1,a2,a3,a4,a6)
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
        ==> laurent_ord f lx = --(&2) /\
            laurent_coeff f (--(&2)) lx = ring_1 f /\
            laurent_coeff f (--(&1)) lx = ring_neg f a1 /\
            laurent_coeff f (&0) lx = ring_neg f a2 /\
            laurent_coeff f (&1) lx = ring_neg f a3 /\
            laurent_coeff f (&2) lx =
            ring_neg f (ring_add f (ring_mul f a1 a3) a4) /\
            laurent_coeff f (&3) lx =
            ring_neg f (ring_add f (ring_mul f (ring_pow f a1 2) a3)
                         (ring_add f (ring_mul f a1 a4) (ring_mul f a2 a3))) /\
            laurent_coeff f (&4) lx =
            ring_neg f
             (ring_add f (ring_mul f (ring_pow f a1 3) a3)
              (ring_add f (ring_mul f (ring_pow f a1 2) a4)
               (ring_add f (ring_mul f (ring_of_num f 2)
                                       (ring_mul f a1 (ring_mul f a2 a3)))
                (ring_add f (ring_mul f a2 a4)
                            (ring_add f (ring_pow f a3 2) a6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LAURENT) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRX_WGEN_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(1->num)->A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wgen (f:A ring) a1 a2 a3 a4 a6`;
                 `v:(1->num)->A`] LRX_LAURENT_DIV) THEN
  ASM_SIMP_TAC[EC_WGEN_IN_CARRIER] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LRF_ORD_UNIQUE THEN
    ASM_SIMP_TAC[LAURENT_COEFF_REP;
                 INT_ARITH `!i:int. i < --(&2) ==> ~(&0 <= i + &2)`] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM]]);;

let EC_LAURENT_Y = prove
 (`!f a1 a2 a3 a4 a6:A ly.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ly = ec_laurent(f,a1,a2,a3,a4,a6)
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
        ==> laurent_ord f ly = --(&3) /\
            laurent_coeff f (--(&3)) ly = ring_neg f (ring_1 f) /\
            laurent_coeff f (--(&2)) ly = a1 /\
            laurent_coeff f (--(&1)) ly = a2 /\
            laurent_coeff f (&0) ly = a3 /\
            laurent_coeff f (&1) ly = ring_add f (ring_mul f a1 a3) a4 /\
            laurent_coeff f (&2) ly =
            ring_add f (ring_mul f (ring_pow f a1 2) a3)
                       (ring_add f (ring_mul f a1 a4) (ring_mul f a2 a3)) /\
            laurent_coeff f (&3) ly =
            ring_add f (ring_mul f (ring_pow f a1 3) a3)
             (ring_add f (ring_mul f (ring_pow f a1 2) a4)
              (ring_add f (ring_mul f (ring_of_num f 2)
                                      (ring_mul f a1 (ring_mul f a2 a3)))
               (ring_add f (ring_mul f a2 a4)
                           (ring_add f (ring_pow f a3 2) a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LAURENT) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    LRX_WGEN_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(1->num)->A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(SUBST1_TAC o el 3 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_wgen (f:A ring) a1 a2 a3 a4 a6`;
                 `v:(1->num)->A`] LRX_LAURENT_DIV) THEN
  ASM_SIMP_TAC[EC_WGEN_IN_CARRIER] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field f) (laurent_embed f v)
      (ring_pow (laurent_field f) (laurent_t f) 3) IN
    ring_carrier(laurent_field (f:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_NEG] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LRF_ORD_UNIQUE THEN
    ASM_SIMP_TAC[LAURENT_COEFF_NEG; LAURENT_COEFF_REP;
                 INT_ARITH `!i:int. i < --(&3) ==> ~(&0 <= i + &3)`] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[RING_NEG_0; RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL];
    ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT CONJ_TAC THEN RING_TAC]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecdivisor_iface;;
type_invention_error := ellport_ecdivisor_tie;;
