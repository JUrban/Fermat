(* ========================================================================= *)
(* The flat of a smooth compactly supported function on GL2(C) is smooth     *)
(* with compact support (Langlands-Tunnell, the split archimedean            *)
(* places).                                                                  *)
(*                                                                           *)
(*   CR_GL2C_FLAT_SMOOTH_COMPACT                                             *)
(*     |- !md ph.                                                            *)
(*          smooth_compact_gl2c ph                                           *)
(*          ==> smooth_compact_gl2c                                          *)
(*               (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0) *)
(*                    else cnj(ph(ring_matrix_inv complex_ring c)) *         *)
(*                         Cx((norm(ring_matrix_det complex_ring c) pow 2)   *)
(*                            rpow (--md)))                                  *)
(*                                                                           *)
(* (smooth_compact_gl2c, FLT/archgl2.ml: in the eight real coordinates       *)
(* x of a complex 2 x 2 matrix, smooth on the open set of the invertible     *)
(* matrices and zero off a compact set of invertible matrices). It is the    *)
(* third hypothesis of CRS_BC_FLAT of FLT/cbd_real_partner.ml, and the       *)
(* twin for GL2(C) of CRS_FLAT_SMOOTH_COMPACT_R of that file.                *)
(*                                                                           *)
(* Method (that of the twin). On the invertible matrices the flat is the     *)
(* function z |-> Cx(exp(md * drop(sndcart z))) * cnj(gf(fstcart z)), which  *)
(* is smooth on the whole space (gf is ph in the coordinates), at the chart  *)
(*   x |-> (the inverse matrix in the coordinates, -- log |det x|^2)         *)
(* with values in real^(8,1)finite_sum. The derivative of the chart in the   *)
(* direction v is a polynomial in the VALUES of the chart, linear in v: for  *)
(* the matrix w = x^-1 and the matrix V of v it is -- w V w in the first     *)
(* part and -- 2 Re tr(w V) in the second (CRFS_CHART_DERIVATIVE; computed   *)
(* with the product and quotient rule for complex-valued functions). So the  *)
(* composition is smooth by SMOOTH_ON_COMPOSE_VALUE_DERIVATIVE of FLT/       *)
(* cbd_real_partner.ml (CRFS_SMOOTH_GL). The flat vanishes off the image     *)
(* under the inverse of the compact set of ph, a compact set of invertible   *)
(* matrices (CRFS_SUPPORT).                                                  *)
(*                                                                           *)
(* Needs FLT/cbd_real_partner.ml: for SMOOTH_ON_COMPOSE_VALUE_               *)
(* DERIVATIVE, HAS_DERIVATIVE_LIFT_COMPOSE_REAL and                          *)
(* SMOOTH_ON_LIFT_FSTCART_COMPONENT_UNIV of its section of general lemmas,   *)
(* and from the files it loads the smoothness lemmas on the whole space of   *)
(* FLT/cbd_real_twisted.ml and FLT/archcasimir.ml,                           *)
(* ARL_SMOOTH_LINEAR, CR_ADELIC_OPEN_GL2C_COORDS and the determinant and     *)
(* the inverse of a complex 2 x 2 matrix (COMPLEX_RING_MATRIX_DET_MAT2,      *)
(* COMPLEX_RING_MATRIX_INV_MAT2). No constant of FLT/cbd_defs.ml             *)
(* occurs in this file. The loads run with type_invention_error off and the  *)
(* text of this file with type_invention_error on; the interface is saved    *)
(* before the pins of the numeral priorities; both are put back at the end.  *)
(* ========================================================================= *)

let cbd_real_flat_smooth_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
type_invention_error := true;;

let cbd_real_flat_smooth_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* The product rule for complex-valued functions of several real variables   *)
(* (the case of the complex multiplication of HAS_DERIVATIVE_BILINEAR_AT).   *)
let HAS_DERIVATIVE_COMPLEX_MUL_AT = prove
 (`!(f:real^N->complex) (f':real^N->complex) (u:real^N->complex)
    (u':real^N->complex) (a:real^N).
     (f has_derivative f') (at a) /\ (u has_derivative u') (at a)
     ==> ((\x. f x * u x) has_derivative
          (\h. f a * u' h + f' h * u a)) (at a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `f:real^N->complex`;
    `u:real^N->complex`; `f':real^N->complex`; `u':real^N->complex`;
    `a:real^N`] HAS_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL]);;

(* The quotient rule in the form inv(f x) * u x.                             *)
let HAS_DERIVATIVE_COMPLEX_INV_MUL_AT = prove
 (`!(f:real^N->complex) (f':real^N->complex) (u:real^N->complex)
    (u':real^N->complex) (a:real^N).
     (f has_derivative f') (at a) /\ (u has_derivative u') (at a) /\
     ~(f a = Cx(&0))
     ==> ((\x. inv(f x) * u x) has_derivative
          (\h. inv(f a) * u' h + (--inv(f a pow 2) * f' h) * u a)) (at a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real^N->complex`; `f':real^N->complex`; `a:real^N`]
   HAS_DERIVATIVE_COMPLEX_INV_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^N. inv((f:real^N->complex) x)`;
    `\h:real^N. --inv((f:real^N->complex) a pow 2) *
                (f':real^N->complex) h`;
    `u:real^N->complex`; `u':real^N->complex`; `a:real^N`]
   HAS_DERIVATIVE_COMPLEX_MUL_AT) THEN
  ASM_REWRITE_TAC[]);;

(* A map into real^8 with smooth components is smooth (the case of eight     *)
(* components of SMOOTH_ON_VECTOR_2_UNIV of FLT/cbd_real_twisted.ml and      *)
(* SMOOTH_ON_VECTOR_4_UNIV of FLT/cbd_real_partner.ml).                      *)
let SMOOTH_ON_VECTOR_8_UNIV = prove
 (`!(f1:real^M->real) (f2:real^M->real) (f3:real^M->real)
    (f4:real^M->real) (f5:real^M->real) (f6:real^M->real)
    (f7:real^M->real) (f8:real^M->real).
     smooth_on (:real^M) (\x. lift(f1 x)) /\
     smooth_on (:real^M) (\x. lift(f2 x)) /\
     smooth_on (:real^M) (\x. lift(f3 x)) /\
     smooth_on (:real^M) (\x. lift(f4 x)) /\
     smooth_on (:real^M) (\x. lift(f5 x)) /\
     smooth_on (:real^M) (\x. lift(f6 x)) /\
     smooth_on (:real^M) (\x. lift(f7 x)) /\
     smooth_on (:real^M) (\x. lift(f8 x))
     ==> smooth_on (:real^M)
          (\x. vector[f1 x; f2 x; f3 x; f4 x; f5 x; f6 x; f7 x; f8 x]:real^8)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^M. vector[(f1:real^M->real) x; (f2:real^M->real) x;
                       (f3:real^M->real) x; (f4:real^M->real) x;
                       (f5:real^M->real) x; (f6:real^M->real) x;
                       (f7:real^M->real) x; (f8:real^M->real) x]:real^8) =
    (\x. drop(lift(f1 x)) % basis 1 + drop(lift(f2 x)) % basis 2 +
         drop(lift(f3 x)) % basis 3 + drop(lift(f4 x)) % basis 4 +
         drop(lift(f5 x)) % basis 5 + drop(lift(f6 x)) % basis 6 +
         drop(lift(f7 x)) % basis 7 + drop(lift(f8 x)) % basis 8)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP] THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
             VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
             ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
         CONJ_TAC) THEN
  MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN
  ASM_SIMP_TAC[SMOOTH_ON_CONST; OPEN_UNIV]);;

(* ========================================================================= *)
(* Part I. The chart of the flat on GL2(C). A complex 2 x 2 matrix has the   *)
(* coordinates x:real^8 with the entries complex(x$1,x$2), complex(x$3,x$4)  *)
(* in the first row and complex(x$5,x$6), complex(x$7,x$8) in the second     *)
(* (as in smooth_compact_gl2c). For an invertible matrix the chart is the    *)
(* pair (inverse matrix in these coordinates, -- log |det|^2) in             *)
(* real^8 x real^1. With w the inverse at a and V the matrix of a direction  *)
(* v, the derivative of the inverse is -- w V w and that of -- log |det|^2   *)
(* is -- 2 Re tr(w V): polynomials in the values of the chart.               *)
(* ========================================================================= *)

(* The entries are linear in the coordinates.                                *)
let CRFS_COORD_DERIVATIVE = prove
 (`(!i j (a:real^8).
      ((\x:real^8. complex(x$i,x$j)) has_derivative
       (\v:real^8. complex(v$i,v$j))) (at a)) /\
   (!i j (a:real^8).
      ((\x:real^8. --complex(x$i,x$j)) has_derivative
       (\v:real^8. --complex(v$i,v$j))) (at a))`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; COMPLEX_EQ; RE; IM; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; RE_ADD; IM_ADD; COMPLEX_CMUL;
                RE_MUL_CX; IM_MUL_CX] THEN
    REAL_ARITH_TAC;
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`\x:real^8. complex(x$i,x$j)`; `\v:real^8. complex(v$i,v$j)`;
      `at(a:real^8)`] HAS_DERIVATIVE_NEG) THEN
    ASM_REWRITE_TAC[]]);;

(* The derivative of the determinant.                                        *)
let CRFS_DET_DERIVATIVE = prove
 (`!a:real^8.
     ((\x:real^8. complex(x$1,x$2) * complex(x$7,x$8) -
                  complex(x$3,x$4) * complex(x$5,x$6)) has_derivative
      (\v:real^8. (complex(a$1,a$2) * complex(v$7,v$8) +
                   complex(v$1,v$2) * complex(a$7,a$8)) -
                  (complex(a$3,a$4) * complex(v$5,v$6) +
                   complex(v$3,v$4) * complex(a$5,a$6)))) (at a)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^8. complex(x$1,x$2)`; `\v:real^8. complex(v$1,v$2)`;
    `\x:real^8. complex(x$7,x$8)`; `\v:real^8. complex(v$7,v$8)`;
    `a:real^8`] HAS_DERIVATIVE_COMPLEX_MUL_AT) THEN
  MP_TAC(ISPECL
   [`\x:real^8. complex(x$3,x$4)`; `\v:real^8. complex(v$3,v$4)`;
    `\x:real^8. complex(x$5,x$6)`; `\v:real^8. complex(v$5,v$6)`;
    `a:real^8`] HAS_DERIVATIVE_COMPLEX_MUL_AT) THEN
  REWRITE_TAC[CRFS_COORD_DERIVATIVE] THEN
  DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
    MP_TAC(MATCH_MP HAS_DERIVATIVE_SUB (CONJ th1 th2)))) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* Terms for the tactics below, all read off the statement above: the        *)
(* determinant as a function of the coordinates, its derivative at a, the    *)
(* determinant at a, the entries of the inverse matrix at a (in the order of *)
(* the hypotheses of CRFS_CHART_DERIVATIVE), and their instances at a point. *)
let crfs_detfun_tm,crfs_ddet_tm =
  let tm = concl(SPEC `a:real^8` CRFS_DET_DERIVATIVE) in
  rand(rator(rator tm)),rand(rator tm);;

let crfs_det_tm =
  rand(concl(BETA_CONV(mk_comb(crfs_detfun_tm,`a:real^8`))));;

let crfs_point_tms =
  let w t = mk_binop `( * ):complex->complex->complex`
                     (mk_comb(`inv:complex->complex`,crfs_det_tm)) t in
  [crfs_det_tm;
   w `complex((a:real^8)$7,a$8)`; w `--complex((a:real^8)$3,a$4)`;
   w `--complex((a:real^8)$5,a$6)`; w `complex((a:real^8)$1,a$2)`];;

let crfs_at pt = pt :: map (vsubst [pt,`a:real^8`]) crfs_point_tms;;

let crfs_det_at pt = vsubst [pt,`a:real^8`] crfs_det_tm;;

(* The derivatives of the four entries of the inverse matrix: with w the     *)
(* inverse at a (entries w11, w12, w21, w22) and V the matrix of v, the      *)
(* entries of -- w V w.                                                      *)
let CRFS_INVERSE_DERIVATIVE = prove
 (`!(a:real^8) (dt:complex) (w11:complex) (w12:complex) (w21:complex)
    (w22:complex).
     dt = complex(a$1,a$2) * complex(a$7,a$8) -
          complex(a$3,a$4) * complex(a$5,a$6) /\
     ~(dt = Cx(&0)) /\
     w11 = inv dt * complex(a$7,a$8) /\
     w12 = inv dt * --complex(a$3,a$4) /\
     w21 = inv dt * --complex(a$5,a$6) /\
     w22 = inv dt * complex(a$1,a$2)
     ==>
         ((\x:real^8. inv(complex(x$1,x$2) * complex(x$7,x$8) -
                          complex(x$3,x$4) * complex(x$5,x$6)) *
                      complex(x$7,x$8))
          has_derivative
          (\v:real^8. --(w11 * complex(v$1,v$2) * w11 +
                         w11 * complex(v$3,v$4) * w21 +
                         w12 * complex(v$5,v$6) * w11 +
                         w12 * complex(v$7,v$8) * w21)))
          (at a) /\
         ((\x:real^8. inv(complex(x$1,x$2) * complex(x$7,x$8) -
                          complex(x$3,x$4) * complex(x$5,x$6)) *
                      --complex(x$3,x$4))
          has_derivative
          (\v:real^8. --(w11 * complex(v$1,v$2) * w12 +
                         w11 * complex(v$3,v$4) * w22 +
                         w12 * complex(v$5,v$6) * w12 +
                         w12 * complex(v$7,v$8) * w22)))
          (at a) /\
         ((\x:real^8. inv(complex(x$1,x$2) * complex(x$7,x$8) -
                          complex(x$3,x$4) * complex(x$5,x$6)) *
                      --complex(x$5,x$6))
          has_derivative
          (\v:real^8. --(w21 * complex(v$1,v$2) * w11 +
                         w21 * complex(v$3,v$4) * w21 +
                         w22 * complex(v$5,v$6) * w11 +
                         w22 * complex(v$7,v$8) * w21)))
          (at a) /\
         ((\x:real^8. inv(complex(x$1,x$2) * complex(x$7,x$8) -
                          complex(x$3,x$4) * complex(x$5,x$6)) *
                      complex(x$1,x$2))
          has_derivative
          (\v:real^8. --(w21 * complex(v$1,v$2) * w12 +
                         w21 * complex(v$3,v$4) * w22 +
                         w22 * complex(v$5,v$6) * w12 +
                         w22 * complex(v$7,v$8) * w22)))
          (at a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  ASSUME_TAC(SPEC `a:real^8` CRFS_DET_DERIVATIVE) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [crfs_detfun_tm; crfs_ddet_tm; `\x:real^8. complex(x$7,x$8)`;
      `\v:real^8. complex(v$7,v$8)`; `a:real^8`]
     HAS_DERIVATIVE_COMPLEX_INV_MUL_AT);
    MP_TAC(ISPECL
     [crfs_detfun_tm; crfs_ddet_tm; `\x:real^8. --complex(x$3,x$4)`;
      `\v:real^8. --complex(v$3,v$4)`; `a:real^8`]
     HAS_DERIVATIVE_COMPLEX_INV_MUL_AT);
    MP_TAC(ISPECL
     [crfs_detfun_tm; crfs_ddet_tm; `\x:real^8. --complex(x$5,x$6)`;
      `\v:real^8. --complex(v$5,v$6)`; `a:real^8`]
     HAS_DERIVATIVE_COMPLEX_INV_MUL_AT);
    MP_TAC(ISPECL
     [crfs_detfun_tm; crfs_ddet_tm; `\x:real^8. complex(x$1,x$2)`;
      `\v:real^8. complex(v$1,v$2)`; `a:real^8`]
     HAS_DERIVATIVE_COMPLEX_INV_MUL_AT)] THEN
  ASM_REWRITE_TAC[CRFS_COORD_DERIVATIVE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:real^8` THEN
  REWRITE_TAC[COMPLEX_POW_2; COMPLEX_INV_MUL] THEN
  (SUBGOAL_THEN
    (vsubst [crfs_det_tm,`e:complex`] `(e:complex) * inv e = Cx(&1)`)
   MP_TAC THENL
    [MATCH_MP_TAC COMPLEX_MUL_RINV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  SPEC_TAC(mk_comb(`inv:complex->complex`,crfs_det_tm),`t:complex`) THEN
  GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* The derivative of minus the logarithm of the square of the norm of the    *)
(* determinant: minus twice the real part of the trace of w V.               *)
let CRFS_LOG_DERIVATIVE = prove
 (`!(a:real^8) (dt:complex) (w11:complex) (w12:complex) (w21:complex)
    (w22:complex).
     dt = complex(a$1,a$2) * complex(a$7,a$8) -
          complex(a$3,a$4) * complex(a$5,a$6) /\
     ~(dt = Cx(&0)) /\
     w11 = inv dt * complex(a$7,a$8) /\
     w12 = inv dt * --complex(a$3,a$4) /\
     w21 = inv dt * --complex(a$5,a$6) /\
     w22 = inv dt * complex(a$1,a$2)
     ==> (
          (\x:real^8.
             lift(--log(norm(complex(x$1,x$2) * complex(x$7,x$8) -
                             complex(x$3,x$4) * complex(x$5,x$6)) pow 2)))
          has_derivative
          (\v:real^8.
             lift(--(&2 * Re(w11 * complex(v$1,v$2) +
                             w12 * complex(v$5,v$6) +
                             w21 * complex(v$3,v$4) +
                             w22 * complex(v$7,v$8)))))) (at a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  ASSUME_TAC(SPEC `a:real^8` CRFS_DET_DERIVATIVE) THEN
  SUBGOAL_THEN
   (vsubst [crfs_det_tm,`e:complex`] `&0 < norm(e:complex) pow 2`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [crfs_detfun_tm; `\z:complex. lift(norm z pow 2)`; crfs_ddet_tm;
    vsubst [crfs_det_tm,`e:complex`]
     `\z:complex. &2 % lift((e:complex) dot z)`;
    `a:real^8`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_SQNORM_AT; o_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`log:real->real`;
    vsubst [crfs_det_tm,`e:complex`] `inv(norm(e:complex) pow 2)`;
    (let xv,bod = dest_abs crfs_detfun_tm in
     mk_abs(xv,vsubst [bod,`e:complex`] `norm(e:complex) pow 2`));
    (let vv,bod = dest_abs crfs_ddet_tm in
     mk_abs(vv,vsubst [crfs_det_tm,`e:complex`; bod,`w:complex`]
                 `&2 % lift((e:complex) dot (w:complex))`));
    `a:real^8`] HAS_DERIVATIVE_LIFT_COMPOSE_REAL) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_DERIVATIVE_NEG) THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_NEG] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LIFT_EQ] THEN X_GEN_TAC `v:real^8` THEN
  REWRITE_TAC[COMPLEX_SQNORM; DOT_2; GSYM RE_DEF; GSYM IM_DEF; complex_inv;
              complex_mul; complex_add; complex_sub; complex_neg; RE; IM;
              real_div] THEN
  W(fun (_,w) ->
      SPEC_TAC(find_term (fun t -> is_comb t &&
                                   rator t = `inv:real->real`) w,
               `t:real`)) THEN
  GEN_TAC THEN CONV_TAC REAL_RING);;

(* The chart is differentiable at an invertible matrix, and its derivative   *)
(* is a polynomial in the entries of the inverse matrix, linear in the       *)
(* direction.                                                                *)
let CRFS_CHART_DERIVATIVE = prove
 (`!(a:real^8) (dt:complex) (w11:complex) (w12:complex) (w21:complex)
    (w22:complex).
     dt = complex(a$1,a$2) * complex(a$7,a$8) -
          complex(a$3,a$4) * complex(a$5,a$6) /\
     ~(dt = Cx(&0)) /\
     w11 = inv dt * complex(a$7,a$8) /\
     w12 = inv dt * --complex(a$3,a$4) /\
     w21 = inv dt * --complex(a$5,a$6) /\
     w22 = inv dt * complex(a$1,a$2)
     ==> (
          (\x:real^8.
             pastecart
              (vector
                [Re(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    complex(x$7,x$8));
                 Im(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    complex(x$7,x$8));
                 Re(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    --complex(x$3,x$4));
                 Im(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    --complex(x$3,x$4));
                 Re(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    --complex(x$5,x$6));
                 Im(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    --complex(x$5,x$6));
                 Re(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    complex(x$1,x$2));
                 Im(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6)) *
                    complex(x$1,x$2))]:real^8)
              (lift(--log(norm(complex(x$1,x$2) * complex(x$7,x$8) -
                               complex(x$3,x$4) * complex(x$5,x$6)) pow 2))))
          has_derivative
          (\v:real^8.
             pastecart
              (vector
                [Re(--(w11 * complex(v$1,v$2) * w11 +
                       w11 * complex(v$3,v$4) * w21 +
                       w12 * complex(v$5,v$6) * w11 +
                       w12 * complex(v$7,v$8) * w21));
                 Im(--(w11 * complex(v$1,v$2) * w11 +
                       w11 * complex(v$3,v$4) * w21 +
                       w12 * complex(v$5,v$6) * w11 +
                       w12 * complex(v$7,v$8) * w21));
                 Re(--(w11 * complex(v$1,v$2) * w12 +
                       w11 * complex(v$3,v$4) * w22 +
                       w12 * complex(v$5,v$6) * w12 +
                       w12 * complex(v$7,v$8) * w22));
                 Im(--(w11 * complex(v$1,v$2) * w12 +
                       w11 * complex(v$3,v$4) * w22 +
                       w12 * complex(v$5,v$6) * w12 +
                       w12 * complex(v$7,v$8) * w22));
                 Re(--(w21 * complex(v$1,v$2) * w11 +
                       w21 * complex(v$3,v$4) * w21 +
                       w22 * complex(v$5,v$6) * w11 +
                       w22 * complex(v$7,v$8) * w21));
                 Im(--(w21 * complex(v$1,v$2) * w11 +
                       w21 * complex(v$3,v$4) * w21 +
                       w22 * complex(v$5,v$6) * w11 +
                       w22 * complex(v$7,v$8) * w21));
                 Re(--(w21 * complex(v$1,v$2) * w12 +
                       w21 * complex(v$3,v$4) * w22 +
                       w22 * complex(v$5,v$6) * w12 +
                       w22 * complex(v$7,v$8) * w22));
                 Im(--(w21 * complex(v$1,v$2) * w12 +
                       w21 * complex(v$3,v$4) * w22 +
                       w22 * complex(v$5,v$6) * w12 +
                       w22 * complex(v$7,v$8) * w22))]:real^8)
              (lift(--(&2 * Re(w11 * complex(v$1,v$2) +
                               w12 * complex(v$5,v$6) +
                               w21 * complex(v$3,v$4) +
                               w22 * complex(v$7,v$8))))))) (at a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CRFS_INVERSE_DERIVATIVE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CRFS_LOG_DERIVATIVE) THEN
  POP_ASSUM(K ALL_TAC) THEN
  REWRITE_TAC[HAS_DERIVATIVE_PASTECART_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  GEN_REWRITE_TAC RAND_CONV [HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
              VECTOR_8_LOCAL; GSYM RE_DEF; GSYM IM_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* Terms for the tactics below, read off the statement above: the chart,     *)
(* and its derivative at a point pt with the entries of the inverse at pt    *)
(* written out.                                                              *)
let crfs_chart_tm =
  let tm = snd(dest_imp(snd(strip_forall(concl CRFS_CHART_DERIVATIVE)))) in
  rand(rator(rator tm));;

let crfs_dchart_at pt =
  let th = ISPECL (crfs_at pt) CRFS_CHART_DERIVATIVE in
  rand(rator(snd(dest_imp(concl th))));;

(* The inverse matrix in the coordinates: the first part of the chart.       *)
let crfs_inv_tm =
  let xv,bod = dest_abs crfs_chart_tm in mk_abs(xv,rand(rator bod));;

(* The coefficient map of the derivative of the chart in a direction v, as a *)
(* function of the value z of the chart (the entries of the inverse are      *)
(* complex((fstcart z)$1,(fstcart z)$2), ...): it is smooth on the whole     *)
(* space.                                                                    *)
let CRFS_COEF_SMOOTH = prove
 (`!v:real^8.
     smooth_on (:real^(8,1)finite_sum)
      (\z:real^(8,1)finite_sum.
         pastecart
          (vector
            [Re(--(complex((fstcart z)$1,(fstcart z)$2) * complex(v$1,v$2) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$1,(fstcart z)$2) * complex(v$3,v$4) *
                   complex((fstcart z)$5,(fstcart z)$6) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$5,v$6) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$7,v$8) *
                   complex((fstcart z)$5,(fstcart z)$6)));
             Im(--(complex((fstcart z)$1,(fstcart z)$2) * complex(v$1,v$2) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$1,(fstcart z)$2) * complex(v$3,v$4) *
                   complex((fstcart z)$5,(fstcart z)$6) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$5,v$6) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$7,v$8) *
                   complex((fstcart z)$5,(fstcart z)$6)));
             Re(--(complex((fstcart z)$1,(fstcart z)$2) * complex(v$1,v$2) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$1,(fstcart z)$2) * complex(v$3,v$4) *
                   complex((fstcart z)$7,(fstcart z)$8) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$5,v$6) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$7,v$8) *
                   complex((fstcart z)$7,(fstcart z)$8)));
             Im(--(complex((fstcart z)$1,(fstcart z)$2) * complex(v$1,v$2) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$1,(fstcart z)$2) * complex(v$3,v$4) *
                   complex((fstcart z)$7,(fstcart z)$8) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$5,v$6) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$3,(fstcart z)$4) * complex(v$7,v$8) *
                   complex((fstcart z)$7,(fstcart z)$8)));
             Re(--(complex((fstcart z)$5,(fstcart z)$6) * complex(v$1,v$2) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$5,(fstcart z)$6) * complex(v$3,v$4) *
                   complex((fstcart z)$5,(fstcart z)$6) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$5,v$6) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$7,v$8) *
                   complex((fstcart z)$5,(fstcart z)$6)));
             Im(--(complex((fstcart z)$5,(fstcart z)$6) * complex(v$1,v$2) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$5,(fstcart z)$6) * complex(v$3,v$4) *
                   complex((fstcart z)$5,(fstcart z)$6) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$5,v$6) *
                   complex((fstcart z)$1,(fstcart z)$2) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$7,v$8) *
                   complex((fstcart z)$5,(fstcart z)$6)));
             Re(--(complex((fstcart z)$5,(fstcart z)$6) * complex(v$1,v$2) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$5,(fstcart z)$6) * complex(v$3,v$4) *
                   complex((fstcart z)$7,(fstcart z)$8) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$5,v$6) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$7,v$8) *
                   complex((fstcart z)$7,(fstcart z)$8)));
             Im(--(complex((fstcart z)$5,(fstcart z)$6) * complex(v$1,v$2) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$5,(fstcart z)$6) * complex(v$3,v$4) *
                   complex((fstcart z)$7,(fstcart z)$8) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$5,v$6) *
                   complex((fstcart z)$3,(fstcart z)$4) +
                   complex((fstcart z)$7,(fstcart z)$8) * complex(v$7,v$8) *
                   complex((fstcart z)$7,(fstcart z)$8)))]:real^8)
          (lift(--(&2 * Re(complex((fstcart z)$1,(fstcart z)$2) *
                           complex(v$1,v$2) +
                           complex((fstcart z)$3,(fstcart z)$4) *
                           complex(v$5,v$6) +
                           complex((fstcart z)$5,(fstcart z)$6) *
                           complex(v$3,v$4) +
                           complex((fstcart z)$7,(fstcart z)$8) *
                           complex(v$7,v$8))))))`,
  GEN_TAC THEN
  MAP_EVERY (fun n -> ASSUME_TAC(ISPEC n
    (INST_TYPE [`:8`,`:M`; `:1`,`:N`]
       SMOOTH_ON_LIFT_FSTCART_COMPONENT_UNIV)))
   [`1`; `2`; `3`; `4`; `5`; `6`; `7`; `8`] THEN
  MATCH_MP_TAC SMOOTH_ON_PASTECART_UNIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_VECTOR_8_UNIV THEN REPEAT CONJ_TAC; ALL_TAC] THEN
  REWRITE_TAC[complex_mul; complex_add; complex_neg; RE; IM] THEN
  SMOOTH_ON_LIFT_UNIV_TAC);;

(* The coefficient maps for the basis directions, as a term for the tactics  *)
(* below (read off the statement above).                                     *)
let crfs_coef_tm =
  let v,bod = dest_forall(concl CRFS_COEF_SMOOTH) in
  mk_abs(`i:num`,vsubst [`basis i:real^8`,v] (rand bod));;

(* ========================================================================= *)
(* Part II. The flat of a function on GL2(C) in the coordinates:             *)
(*   x |-> cnj(ph(x^-1)) * (|det x|^2) rpow (--md)   (0 at the singular x).  *)
(* For ph smooth with compact support in GL2(C) it is smooth on the          *)
(* invertible matrices and vanishes off a compact set of them.               *)
(* ========================================================================= *)

(* The outer function of the chart: smooth on the whole space (CRS_FLAT_H_   *)
(* SMOOTH of FLT/cbd_real_partner.ml is the case of real^4, with the         *)
(* same proof).                                                              *)
let CRFS_OUTER_SMOOTH = prove
 (`!(md:real) (gf:real^N->complex).
     smooth_on (:real^N) gf
     ==> smooth_on (:real^(N,1)finite_sum)
           (\z. Cx(exp(md * drop(sndcart z))) * cnj(gf(fstcart z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(N,1)finite_sum.
        Cx(exp(md * drop(sndcart z))) *
        cnj((gf:real^N->complex)(fstcart z))) =
    (\z. drop(lift(exp(md * drop(sndcart z)))) %
         (\z. cnj(gf(vec 0 + fstcart z))) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_CMUL; VECTOR_ADD_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_LIFT_EXP_UNIV THEN
    MATCH_MP_TAC SMOOTH_ON_LIFT_MUL_UNIV THEN
    REWRITE_TAC[SMOOTH_ON_LIFT_CONST_UNIV; LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART];
    MP_TAC(BETA_RULE(ISPECL
     [`\z:real^(N,1)finite_sum. (gf:real^N->complex)(vec 0 + fstcart z)`;
      `cnj`] SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LINEAR_CNJ] THEN
    MATCH_MP_TAC SMOOTH_ON_COMPOSE_AFFINE_UNIV THEN
    ASM_REWRITE_TAC[LINEAR_FSTCART]]);;

(* The flat in the coordinates, at an invertible matrix: the outer function  *)
(* at the chart, written out.                                                *)
let CRFS_COORDS = prove
 (`!(md:real) (ph:complex^2^2->complex) (x:real^8).
     ~(ring_matrix_det complex_ring
        (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                   (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0))
     ==>
      (if ring_matrix_det complex_ring
           (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                      (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0)
       then Cx(&0)
       else cnj(ph(ring_matrix_inv complex_ring
                (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                           (complex(x$5,x$6)) (complex(x$7,x$8))))) *
            Cx((norm(ring_matrix_det complex_ring
                 (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                            (complex(x$5,x$6)) (complex(x$7,x$8))))
                pow 2) rpow (--md)))
      =
      Cx(exp(md *
             --log(norm(
                    complex(x$1,x$2) * complex(x$7,x$8) -
                    complex(x$3,x$4) * complex(x$5,x$6)) pow 2))) *
      cnj(ph
           (ring_mat2 (inv(complex(x$1,x$2) * complex(x$7,x$8) -
                           complex(x$3,x$4) * complex(x$5,x$6)) *
                       complex(x$7,x$8))
                      (inv(complex(x$1,x$2) * complex(x$7,x$8) -
                           complex(x$3,x$4) * complex(x$5,x$6)) *
                       --complex(x$3,x$4))
                      (inv(complex(x$1,x$2) * complex(x$7,x$8) -
                           complex(x$3,x$4) * complex(x$5,x$6)) *
                       --complex(x$5,x$6))
                      (inv(complex(x$1,x$2) * complex(x$7,x$8) -
                           complex(x$3,x$4) * complex(x$5,x$6)) *
                       complex(x$1,x$2))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_RING_MATRIX_INV_MAT2] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (vsubst [crfs_det_at `x:real^8`,`e:complex`] `&0 < norm(e:complex) pow 2`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rpow; REAL_MUL_LNEG; REAL_MUL_RNEG] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

(* The flat is smooth on the invertible matrices: it is the outer function   *)
(* at the chart (SMOOTH_ON_COMPOSE_VALUE_DERIVATIVE).                        *)
let CRFS_SMOOTH_GL = prove
 (`!(md:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph
     ==> smooth_on
          {x:real^8 |
           ~(ring_matrix_det complex_ring
              (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                         (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0))}
          (\x:real^8.
             (if ring_matrix_det complex_ring
                  (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0)
              then Cx(&0)
              else cnj(ph(ring_matrix_inv complex_ring
                       (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                  (complex(x$5,x$6)) (complex(x$7,x$8))))) *
                   Cx((norm(ring_matrix_det complex_ring
                        (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                   (complex(x$5,x$6)) (complex(x$7,x$8))))
                       pow 2) rpow (--md))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  ABBREV_TAC
   `gf = \u:real^8. (ph:complex^2^2->complex)
                      (ring_mat2 (complex(u$1,u$2)) (complex(u$3,u$4))
                                 (complex(u$5,u$6)) (complex(u$7,u$8)))` THEN
  let htm =
   `\z:real^(8,1)finite_sum.
       Cx(exp((md:real) * drop(sndcart z))) *
       cnj((gf:real^8->complex)(fstcart z))` in
  let ftm = mk_abs(`a:real^8`,
              mk_comb(htm,mk_comb(crfs_chart_tm,`a:real^8`))) in
  MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN EXISTS_TAC ftm THEN
  CONJ_TAC THENL [ACCEPT_TAC CR_ADELIC_OPEN_GL2C_COORDS; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^8` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`md:real`; `ph:complex^2^2->complex`; `x:real^8`]
      CRFS_COORDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
    EXPAND_TAC "gf" THEN REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [rand(concl CR_ADELIC_OPEN_GL2C_COORDS); crfs_chart_tm; crfs_coef_tm;
    htm] SMOOTH_ON_COMPOSE_VALUE_DERIVATIVE) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC CR_ADELIC_OPEN_GL2C_COORDS;
    X_GEN_TAC `a:real^8` THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_MATRIX_DET_MAT2] THEN
    DISCH_TAC THEN EXISTS_TAC (crfs_dchart_at `a:real^8`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL (crfs_at `a:real^8`) CRFS_CHART_DERIVATIVE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FSTCART_PASTECART; VECTOR_8_LOCAL; COMPLEX]];
    X_GEN_TAC `i:num` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC CRFS_COEF_SMOOTH;
    MATCH_MP_TAC CRFS_OUTER_SMOOTH THEN ASM_REWRITE_TAC[]]);;

(* The inverse of an invertible complex 2 x 2 matrix with the entries p, q   *)
(* (first row) and r, s (second row), written with complex numbers: its      *)
(* determinant is the inverse of the determinant, and its inverse is the     *)
(* matrix.                                                                   *)
let CRFS_INVERSE_DET = prove
 (`!(p:complex) (q:complex) (r:complex) (s:complex).
     ~(p * s - q * r = Cx(&0))
     ==> (inv(p * s - q * r) * s) * (inv(p * s - q * r) * p) -
         (inv(p * s - q * r) * --q) * (inv(p * s - q * r) * --r) =
         inv(p * s - q * r)`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

let CRFS_INVERSE_INVERSE = prove
 (`!(p:complex) (q:complex) (r:complex) (s:complex).
     ~(p * s - q * r = Cx(&0))
     ==> inv((inv(p * s - q * r) * s) * (inv(p * s - q * r) * p) -
             (inv(p * s - q * r) * --q) * (inv(p * s - q * r) * --r)) *
         (inv(p * s - q * r) * p) = p /\
         inv((inv(p * s - q * r) * s) * (inv(p * s - q * r) * p) -
             (inv(p * s - q * r) * --q) * (inv(p * s - q * r) * --r)) *
         --(inv(p * s - q * r) * --q) = q /\
         inv((inv(p * s - q * r) * s) * (inv(p * s - q * r) * p) -
             (inv(p * s - q * r) * --q) * (inv(p * s - q * r) * --r)) *
         --(inv(p * s - q * r) * --r) = r /\
         inv((inv(p * s - q * r) * s) * (inv(p * s - q * r) * p) -
             (inv(p * s - q * r) * --q) * (inv(p * s - q * r) * --r)) *
         (inv(p * s - q * r) * s) = s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CRFS_INVERSE_DET; COMPLEX_INV_INV] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* The flat in the coordinates vanishes off a compact set of invertible      *)
(* matrices: the image under the inverse of the compact set of ph.           *)
let CRFS_SUPPORT = prove
 (`!(md:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph
     ==> ?k. compact k /\
             (!x:real^8.
                x IN k
                ==>
           ~(ring_matrix_det complex_ring
              (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                         (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0))) /\
             (!x:real^8.
                ~(x IN k)
                ==>
           (if ring_matrix_det complex_ring
                (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                           (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0)
            then Cx(&0)
            else cnj(ph(ring_matrix_inv complex_ring
                     (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                (complex(x$5,x$6)) (complex(x$7,x$8))))) *
                 Cx((norm(ring_matrix_det complex_ring
                      (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                 (complex(x$5,x$6)) (complex(x$7,x$8))))
                     pow 2) rpow (--md)))
           = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:real^8->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "inside") (LABEL_TAC "outside")))) THEN
  EXISTS_TAC (mk_comb(mk_icomb(`IMAGE:(A->B)->(A->bool)->B->bool`,
                               crfs_inv_tm),`kf:real^8->bool`)) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `u:real^8` THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_neg(mk_eq(crfs_det_at `u:real^8`,`Cx(&0)`)))
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL (crfs_at `u:real^8`) CRFS_CHART_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP (MESON[differentiable]
     `!(f:real^M->real^N) f' net.
         (f has_derivative f') net ==> f differentiable net`)) THEN
    SUBGOAL_THEN
     (mk_eq(crfs_inv_tm,
            mk_icomb(mk_icomb(`(o):(B->C)->(A->B)->A->C`,
              `fstcart:real^(8,1)finite_sum->real^8`),crfs_chart_tm)))
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART] THEN
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `u:real^8` THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_neg(mk_eq(crfs_det_at `u:real^8`,`Cx(&0)`)))
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX] THEN
    ASM_SIMP_TAC[CRFS_INVERSE_DET; COMPLEX_INV_EQ_0];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^8` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_INV_MAT2; COMPLEX_ENTIRE; CNJ_EQ_0] THEN
  DISJ1_TAC THEN
  let wx = rand(concl(BETA_CONV(mk_comb(crfs_inv_tm,`x:real^8`)))) in
  SUBGOAL_THEN (mk_neg(mk_comb(mk_icomb(`(IN):A->(A->bool)->bool`,wx),
                               `kf:real^8->bool`)))
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
          (concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC wx THEN CONJ_TAC THENL
     [SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
      REWRITE_TAC[COMPLEX] THEN
      ASM_SIMP_TAC[CRFS_INVERSE_INVERSE; RE; IM];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "outside" (MP_TAC o SPEC wx) THEN
  ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX]);;

(* ========================================================================= *)
(* The flat of a smooth compactly supported function on GL2(C) is smooth     *)
(* with compact support.                                                     *)
(* ========================================================================= *)

let CR_GL2C_FLAT_SMOOTH_COMPACT = prove
 (`!(md:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph
     ==> smooth_compact_gl2c
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(ph(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (SPEC `md:real` CRFS_SMOOTH_GL)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (SPEC `md:real` CRFS_SUPPORT)) THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := cbd_real_flat_smooth_saved_interface;;
type_invention_error := cbd_real_flat_smooth_saved_tie;;
