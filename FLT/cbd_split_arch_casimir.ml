(* ========================================================================= *)
(* The designated partner at the split archimedean places commutes with the  *)
(* Casimir operator, on the factors that are sums of pure tensors            *)
(* (Langlands-Tunnell, the split complex places).                            *)
(*                                                                           *)
(* GL2C_CASIMIR_CONVOLUTION_EQ. For a Haar measure mu of GL2(C) and smooth   *)
(* functions ph, ps of compact support on GL2(C)                             *)
(*   local_casimir_hol (cbd_real_gl2c_conv mu ph ps) =                       *)
(*   cbd_real_gl2c_conv mu ph (local_casimir_hol ps):                        *)
(* the Casimir operator is built from derivatives along x |-> x exp(tX), so  *)
(* it acts on the right factor of a convolution. GL2C_CASIMIR_CONVOLUTION is *)
(* the same statement at one invertible matrix.                              *)
(*                                                                           *)
(* LS_K3_CASIMIR_ACCEPTED. k and l number fields, k without real places, l   *)
(* cyclic of prime degree over k with an embedding of the archimedean        *)
(* algebras, v an infinite place of k, w a place of l above v, and pa a      *)
(* factor that the companion accepts over l. Then                            *)
(*   cbd_split_arch_partner (k,l) h sg (cut-off of arch_left_casimir l w pa) *)
(*   = cut-off of arch_left_casimir k v (cbd_split_arch_partner (k,l) h sg   *)
(*     pa),                                                                  *)
(* an equation of functions (the cut-off is 0 off GL2 of the infinite        *)
(* adeles). It is the twin for the Casimir operator of LS_K3_WAVE.           *)
(*                                                                           *)
(* How, first statement. In the real coordinates p of a complex 2 x 2 matrix *)
(* the convolution is a parameter integral of a x * g(h (c x) p) against a   *)
(* finite measure on a compact set, h the matrix product (bilinear) and g    *)
(* the right factor (the proof of CR_CONV_SMOOTH_C, FLT/cbd_real_conv        *)
(* .ml). Its derivative at p is u |-> integral of a x * g'(h (c x) p)(h (c   *)
(* x) u) (MEASURE_INTEGRAL_HAS_DERIVATIVE_BILINEAR_COMP, PART 1). The        *)
(* Casimir operator of a smooth function of compact support is a polynomial  *)
(* in the derivatives along six linear vector fields X (LOCAL_CASIMIR_HOL_   *)
(* SMOOTH_COORDS_FIELDS, FLT/archcasimir.ml), which are invariant under      *)
(* left multiplication: h u (X p) = X (h u p) (the product is associative).  *)
(* So each of these derivatives passes under the integral to the right       *)
(* factor (MEASURE_INTEGRAL_BILINEAR_COMP_HALF_WIRTINGER), twice.            *)
(*                                                                           *)
(* How, second statement. l has more than one infinite place, so an accepted *)
(* pa is a finite sum of pure tensors of functions on GL2(C) that are        *)
(* smooth, of compact support and invariant under U(2) on both sides. The    *)
(* left Casimir operator at w acts on the factor at w of each tensor         *)
(* (ANN_ARCH_CASIMIR_TENSOR, FLT/cbd_ann_cutoff.ml). The partner of a        *)
(* finite sum of pure tensors is one constant times the sum of the pure      *)
(* tensors over k of the iterated convolutions along ANY lists of the places *)
(* above the places of k (LSKW_PARTNER_TENSORS, FLT/cbd_split_arch_wave      *)
(* .ml). With w at the head of the list at v (LSKW_PLACE_LISTS) the factor   *)
(* at w is the seed of the iterated convolution at v, and the Casimir        *)
(* operator passes from the seed through the fold by the first statement     *)
(* (LSKC_FOLD_CASIMIR); the other places of k do not see w. On the side of k *)
(* the left Casimir operator at v acts on the factor at v of each multiple   *)
(* of a pure tensor (LSKC_CASIMIR_SCALED_TENSORS).                           *)
(*                                                                           *)
(* PART 1 and PART 2 are general (parameter integrals against a finite       *)
(* measure on a compact space; the first statement), as is                   *)
(* LOCAL_CASIMIR_HOL_CMUL of PART 3. Lemmas of the second statement have the *)
(* prefix LSKC_.                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

let cbd_split_arch_casimir_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* Lists of places, folds of convolutions, the partner of a sum of pure      *)
(* tensors. (This line loads every file that the lines after it name; they   *)
(* say where the statements used below are proved.)                          *)
type_invention_error := false;;
needs "FLT/cbd_split_arch_wave.ml";;
(* Parameter integrals; the class of the convolution on GL2(C).              *)
type_invention_error := false;;
needs "FLT/cbd_real_conv.ml";;
(* The Casimir operator of a pure tensor.                                    *)
type_invention_error := false;;
needs "FLT/cbd_ann_cutoff.ml";;
type_invention_error := true;;

let cbd_split_arch_casimir_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. Parameter integrals of a(x) g(h (c x) p) against a finite measure *)
(* on a compact space, h bilinear: integrability, the derivative,            *)
(* derivatives along invariant vector fields (the companions of              *)
(* MEASURE_INTEGRAL_SMOOTH_BILINEAR_COMP).                                   *)
(* ========================================================================= *)

(* The integrand is integrable when g is continuous.                         *)

let MEASURE_INTEGRABLE_BILINEAR_COMP = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^M)
    (h:real^M->real^P->real^N) (g:real^N->complex) (p:real^P).
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     bilinear h /\ g continuous_on (:real^N)
     ==> measure_integrable m (\x. a x * g(h (c x) p))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x:A. (g:real^N->complex)
             ((h:real^M->real^P->real^N) ((c:A->real^M) x) p)) =
    g o (\y. h y p) o c`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^N)topology` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^M)topology` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
  UNDISCH_TAC `bilinear (h:real^M->real^P->real^N)` THEN
  REWRITE_TAC[bilinear] THEN SIMP_TAC[]);;

(* The derivative of the parameter integral (no condition on the support of  *)
(* g: near p a bump function makes the integrand a function of compact       *)
(* support of the pair (c x,p), as in the proof of the smoothness).          *)

let MEASURE_INTEGRAL_HAS_DERIVATIVE_BILINEAR_COMP = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^M)
    (h:real^M->real^P->real^N) (g:real^N->complex) (p:real^P).
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     bilinear h /\ smooth_on (:real^N) g
     ==> ((\p. measure_integral m (\x. a x * g(h (c x) p))) has_derivative
          (\u. measure_integral m
                 (\x. a x * frechet_derivative g (at (h (c x) p))
                                (h (c x) u)))) (at p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?B. &0 < B /\ !x:A. x IN k ==> norm((c:A->real^M) x) <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `euclidean:(real^M)topology`;
                   `c:A->real^M`; `k:A->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_CHOOSE_THEN `b0:real^(M,P)finite_sum->complex` STRIP_ASSUME_TAC
   (INST_TYPE [`:(M,P)finite_sum`,`:N`]
      EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
  ABBREV_TAC `r = norm(p:real^P) + &1` THEN
  SUBGOAL_THEN `&0 < r /\ norm(p:real^P) < r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MP_TAC(ISPEC `p:real^P` NORM_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `R = B + r` THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `ff = \z:real^(M,P)finite_sum.
            Re((b0:real^(M,P)finite_sum->complex)(inv R % z)) %
            (g:real^N->complex)
              ((h:real^M->real^P->real^N) (fstcart z) (sndcart z))` THEN
  SUBGOAL_THEN
   `smooth_on (:real^(M,P)finite_sum) (ff:real^(M,P)finite_sum->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN
    MP_TAC(ISPECL
     [`\z:real^(M,P)finite_sum.
          lift(Re((b0:real^(M,P)finite_sum->complex)(inv R % z)))`;
      `\z:real^(M,P)finite_sum.
          (g:real^N->complex)
            ((h:real^M->real^P->real^N) (fstcart z) (sndcart z))`]
     SMOOTH_ON_DROP_MUL_UNIV) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z:real^(M,P)finite_sum.
            (b0:real^(M,P)finite_sum->complex)(inv R % z)`;
        `\w:complex. lift(Re w)`] SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`b0:real^(M,P)finite_sum->complex`;
          `\z:real^(M,P)finite_sum. inv R % z`;
          `vec 0:real^(M,P)finite_sum`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_SCALING];
        REWRITE_TAC[linear; RE_ADD; LIFT_ADD; COMPLEX_CMUL; RE_MUL_CX;
                    LIFT_CMUL]];
      MP_TAC(ISPECL
       [`\z:real^(M,P)finite_sum.
            (h:real^M->real^P->real^N) (fstcart z) (sndcart z)`;
        `g:real^N->complex`] ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SMOOTH_ON_BILINEAR_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact(closure{z | ~((ff:real^(M,P)finite_sum->complex) z = vec 0)})`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `cball(vec 0:real^(M,P)finite_sum,&2 * R)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `z:real^(M,P)finite_sum` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN EXPAND_TAC "ff" THEN
    SUBGOAL_THEN
     `(b0:real^(M,P)finite_sum->complex)(inv R % z) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; RE_CX; VECTOR_MUL_LZERO]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A) (q:real^P).
        x IN k /\ norm q < r
        ==> (ff:real^(M,P)finite_sum->complex)
              (pastecart ((c:A->real^M) x) q) =
            (g:real^N->complex) ((h:real^M->real^P->real^N) (c x) q)`
  (LABEL_TAC "F1") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ff" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    SUBGOAL_THEN
     `(b0:real^(M,P)finite_sum->complex)
        (inv R % pastecart ((c:A->real^M) x) (q:real^P)) = Cx(&1)`
     (fun th -> REWRITE_TAC[th; RE_CX; VECTOR_MUL_LID]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MP_TAC(ISPECL [`(c:A->real^M) x`; `q:real^P`] NORM_PASTECART_LE) THEN
    SUBGOAL_THEN `norm((c:A->real^M) x) <= B` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A) (u:real^P).
        x IN k
        ==> frechet_derivative (ff:real^(M,P)finite_sum->complex)
              (at (pastecart ((c:A->real^M) x) p)) (pastecart (vec 0) u) =
            frechet_derivative (g:real^N->complex)
              (at ((h:real^M->real^P->real^N) (c x) p)) (h (c x) u)`
  (LABEL_TAC "F2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\q:real^P. (ff:real^(M,P)finite_sum->complex)
                    (pastecart ((c:A->real^M) x) q)`;
      `\u:real^P. frechet_derivative (ff:real^(M,P)finite_sum->complex)
                    (at (pastecart ((c:A->real^M) x) p))
                    (pastecart (vec 0) u)`;
      `\u:real^P. frechet_derivative (g:real^N->complex)
                    (at ((h:real^M->real^P->real^N) ((c:A->real^M) x) p))
                    (h (c x) u)`;
      `p:real^P`] FRECHET_DERIVATIVE_UNIQUE_AT) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o C AP_THM `u:real^P`) THEN REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART_RIGHT_COMP THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^(M,P)finite_sum)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\q:real^P. (g:real^N->complex)
                    ((h:real^M->real^P->real^N) ((c:A->real^M) x) q)`;
      `ball(vec 0:real^P,r)`] THEN
    REWRITE_TAC[OPEN_BALL; IN_BALL_0] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:real^P` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "F1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\q:real^P. (h:real^M->real^P->real^N) ((c:A->real^M) x) q`;
      `g:real^N->complex`;
      `\q:real^P. (h:real^M->real^P->real^N) ((c:A->real^M) x) q`;
      `frechet_derivative (g:real^N->complex)
         (at ((h:real^M->real^P->real^N) ((c:A->real^M) x) p))`;
      `p:real^P`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      UNDISCH_TAC `bilinear (h:real^M->real^P->real^N)` THEN
      REWRITE_TAC[bilinear] THEN SIMP_TAC[];
      REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `k:A->bool`;
                 `a:A->complex`; `c:A->real^M`;
                 `ff:real^(M,P)finite_sum->complex`; `p:real^P`]
    MEASURE_INTEGRAL_HAS_DERIVATIVE_SMUL_COMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "D")] THEN
  SUBGOAL_THEN
   `(\u:real^P. measure_integral m
        (\x:A. (a:A->complex) x *
               frechet_derivative (g:real^N->complex)
                 (at ((h:real^M->real^P->real^N) ((c:A->real^M) x) p))
                 (h (c x) u))) =
    (\u. measure_integral m
        (\x. a x * frechet_derivative (ff:real^(M,P)finite_sum->complex)
                     (at (pastecart (c x) p)) (pastecart (vec 0) u)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^P` THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. (a:A->complex) x *
             frechet_derivative (g:real^N->complex)
               (at ((h:real^M->real^P->real^N) ((c:A->real^M) x) p))
               (h (c x) (u:real^P))`;
      `\x:A. (a:A->complex) x *
             frechet_derivative (ff:real^(M,P)finite_sum->complex)
               (at (pastecart ((c:A->real^M) x) p))
               (pastecart (vec 0) (u:real^P))`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> r`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "F2" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\p:real^P. measure_integral m
        (\x:A. (a:A->complex) x *
               (ff:real^(M,P)finite_sum->complex)
                 (pastecart ((c:A->real^M) x) p))`;
    `ball(vec 0:real^P,r)`] THEN
  REWRITE_TAC[OPEN_BALL; IN_BALL_0] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC;
    USE_THEN "D" ACCEPT_TAC] THEN
  X_GEN_TAC `q:real^P` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. (a:A->complex) x *
           (ff:real^(M,P)finite_sum->complex)
             (pastecart ((c:A->real^M) x) (q:real^P))`;
    `\x:A. (a:A->complex) x *
           (g:real^N->complex)
             ((h:real^M->real^P->real^N) ((c:A->real^M) x) (q:real^P))`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> r`) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  USE_THEN "F1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* The complex combination (d1 - i d2) / 2 of two integrals.                 *)

let MEASURE_INTEGRAL_HALF_WIRTINGER_COMBINATION = prove
 (`!(m:A measure_space) (a:A->complex) (f1:A->complex) (f2:A->complex).
     measure_integrable m (\x. a x * f1 x) /\
     measure_integrable m (\x. a x * f2 x)
     ==> measure_integral m
           (\x. a x * Cx(&1 / &2) * (f1 x - ii * f2 x)) =
         Cx(&1 / &2) *
         (measure_integral m (\x. a x * f1 x) -
          ii * measure_integral m (\x. a x * f2 x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. (a:A->complex) x *
           Cx(&1 / &2) * ((f1:A->complex) x - ii * (f2:A->complex) x)) =
    (\x. Cx(&1 / &2) * (a x * f1 x - ii * (a x * f2 x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. (a:A->complex) x * (f1:A->complex) x`;
    `\x:A. ii * ((a:A->complex) x * (f2:A->complex) x)`]
   MEASURE_INTEGRAL_SUB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`; `\x:A. (a:A->complex) x * (f2:A->complex) x`;
      `ii`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]]);;

(* A combination of three integrals with two constants (the form of the      *)
(* Casimir operator below).                                                  *)

let MEASURE_INTEGRAL_CASIMIR_COMBINATION = prove
 (`!(m:A measure_space) (a:A->complex) (f1:A->complex) (f2:A->complex)
    (f3:A->complex) (c1:complex) (c2:complex).
     measure_integrable m (\x. a x * f1 x) /\
     measure_integrable m (\x. a x * f2 x) /\
     measure_integrable m (\x. a x * f3 x)
     ==> measure_integral m
           (\x. a x * --(c1 * f1 x - c2 * f2 x + f3 x)) =
         --(c1 * measure_integral m (\x. a x * f1 x) -
            c2 * measure_integral m (\x. a x * f2 x) +
            measure_integral m (\x. a x * f3 x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. (a:A->complex) x *
           --(c1 * (f1:A->complex) x - c2 * (f2:A->complex) x +
              (f3:A->complex) x)) =
    (\x. --c1 * (a x * f1 x) + c2 * (a x * f2 x) +
         --Cx(&1) * (a x * f3 x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable m (\x:A. --c1 * ((a:A->complex) x * f1 x)) /\
    measure_integrable m (\x:A. c2 * ((a:A->complex) x * f2 x)) /\
    measure_integrable m (\x:A. --Cx(&1) * ((a:A->complex) x * f3 x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`m:A measure_space`; `\x:A. (a:A->complex) x * (f1:A->complex) x`;
        `--c1:complex`] MEASURE_INTEGRAL_COMPLEX_LMUL);
      MP_TAC(ISPECL
       [`m:A measure_space`; `\x:A. (a:A->complex) x * (f2:A->complex) x`;
        `c2:complex`] MEASURE_INTEGRAL_COMPLEX_LMUL);
      MP_TAC(ISPECL
       [`m:A measure_space`; `\x:A. (a:A->complex) x * (f3:A->complex) x`;
        `--Cx(&1)`] MEASURE_INTEGRAL_COMPLEX_LMUL)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. c2 * ((a:A->complex) x * (f2:A->complex) x)`;
    `\x:A. --Cx(&1) * ((a:A->complex) x * (f3:A->complex) x)`]
   MEASURE_INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. --c1 * ((a:A->complex) x * (f1:A->complex) x)`;
    `\x:A. c2 * ((a:A->complex) x * (f2:A->complex) x) +
           --Cx(&1) * (a x * (f3:A->complex) x)`]
   MEASURE_INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  CONV_TAC COMPLEX_RING);;

(* The derivative of the parameter integral along a vector field X that is   *)
(* invariant under the bilinear map, h u (X q) = X (h u q) (a field x |-> x  *)
(* E on matrices, for the matrix product h): the integral of the derivative  *)
(* of g along X.                                                             *)

let MEASURE_INTEGRAL_BILINEAR_COMP_FIELD = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^N)
    (h:real^N->real^N->real^N) (g:real^N->complex) (X:real^N->real^N)
    (p:real^N).
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     bilinear h /\ smooth_on (:real^N) g /\
     (!u q. h u (X q) = X (h u q))
     ==> frechet_derivative
           (\p. measure_integral m (\x. a x * g(h (c x) p))) (at p) (X p) =
         measure_integral m
           (\x. a x * frechet_derivative g (at (h (c x) p)) (X (h (c x) p)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top:A topology`; `m:A measure_space`; `k:A->bool`; `a:A->complex`;
    `c:A->real^N`; `h:real^N->real^N->real^N`; `g:real^N->complex`;
    `p:real^N`] MEASURE_INTEGRAL_HAS_DERIVATIVE_BILINEAR_COMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  ASM_REWRITE_TAC[]);;

(* The same for the combination (d/dX1 - i d/dX2) / 2 of two such fields: G  *)
(* is that combination of the derivatives of g.                              *)

let MEASURE_INTEGRAL_BILINEAR_COMP_HALF_WIRTINGER = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^N)
    (h:real^N->real^N->real^N) (g:real^N->complex) (G:real^N->complex)
    (X1:real^N->real^N) (X2:real^N->real^N).
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     bilinear h /\ smooth_on (:real^N) g /\
     compact(closure{z | ~(g z = Cx(&0))}) /\
     linear X1 /\ linear X2 /\
     (!u q. h u (X1 q) = X1 (h u q)) /\ (!u q. h u (X2 q) = X2 (h u q)) /\
     (!z. G z = Cx(&1 / &2) *
                (frechet_derivative g (at z) (X1 z) -
                 ii * frechet_derivative g (at z) (X2 z)))
     ==> !p. Cx(&1 / &2) *
             (frechet_derivative
                (\p. measure_integral m (\x. a x * g(h (c x) p)))
                (at p) (X1 p) -
              ii * frechet_derivative
                     (\p. measure_integral m (\x. a x * g(h (c x) p)))
                     (at p) (X2 p)) =
             measure_integral m (\x. a x * G(h (c x) p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^N. frechet_derivative (g:real^N->complex) (at z)
                  ((X1:real^N->real^N) z)) continuous_on (:real^N) /\
    (\z:real^N. frechet_derivative (g:real^N->complex) (at z)
                  ((X2:real^N->real^N) z)) continuous_on (:real^N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON THENL
     [MP_TAC(ISPECL [`g:real^N->complex`; `X1:real^N->real^N`]
        SMOOTH_COMPACT_LINEAR_FIELD_GEN);
      MP_TAC(ISPECL [`g:real^N->complex`; `X2:real^N->real^N`]
        SMOOTH_COMPACT_LINEAR_FIELD_GEN)] THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun xf ->
    MP_TAC(ISPECL
     [`top:A topology`; `m:A measure_space`; `k:A->bool`; `a:A->complex`;
      `c:A->real^N`; `h:real^N->real^N->real^N`; `g:real^N->complex`;
      xf; `p:real^N`] MEASURE_INTEGRAL_BILINEAR_COMP_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC])
   [`X1:real^N->real^N`; `X2:real^N->real^N`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `a:A->complex`;
    `\x:A. frechet_derivative (g:real^N->complex)
             (at ((h:real^N->real^N->real^N) ((c:A->real^N) x) p))
             ((X1:real^N->real^N) (h (c x) p))`;
    `\x:A. frechet_derivative (g:real^N->complex)
             (at ((h:real^N->real^N->real^N) ((c:A->real^N) x) p))
             ((X2:real^N->real^N) (h (c x) p))`]
   MEASURE_INTEGRAL_HALF_WIRTINGER_COMBINATION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`top:A topology`; `m:A measure_space`; `k:A->bool`; `a:A->complex`;
      `c:A->real^N`; `h:real^N->real^N->real^N`;
      `\z:real^N. frechet_derivative (g:real^N->complex) (at z)
                    ((X1:real^N->real^N) z)`;
      `p:real^N`] MEASURE_INTEGRABLE_BILINEAR_COMP);
    MP_TAC(ISPECL
     [`top:A topology`; `m:A measure_space`; `k:A->bool`; `a:A->complex`;
      `c:A->real^N`; `h:real^N->real^N->real^N`;
      `\z:real^N. frechet_derivative (g:real^N->complex) (at z)
                    ((X2:real^N->real^N) z)`;
      `p:real^N`] MEASURE_INTEGRABLE_BILINEAR_COMP)] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 2. The Casimir operator of a convolution on GL2(C).                  *)
(* ========================================================================= *)

(* The real coordinates of the complex 2 x 2 matrices: the chart c8, the     *)
(* matrix product h in the coordinates (bilinear), the coordinates cv of the *)
(* inverse (continuous on GL2(C)), and the six linear vector fields x |-> x  *)
(* E of LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS (FLT/archcasimir.ml),         *)
(* which are invariant under left multiplication.                            *)

let GL2C_COORDS_EXIST = prove
 (`?(c8:real^8->complex^2^2) (h:real^8->real^8->real^8)
    (cv:complex^2^2->real^8)
    (X1:real^8->real^8) (X2:real^8->real^8) (X3:real^8->real^8)
    (X4:real^8->real^8) (X5:real^8->real^8) (X6:real^8->real^8).
     (!x. ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                    (complex(x$5,x$6)) (complex(x$7,x$8)) = c8 x) /\
     (!m. ?x. c8 x = m) /\
     bilinear h /\
     (!u p. ring_matrix_mul complex_ring (c8 u) (c8 p) = c8 (h u p)) /\
     continuous_map
       (general_linear_topology complex_ring euclidean,euclidean) cv /\
     (!y. ring_matrix_inv complex_ring y = c8 (cv y)) /\
     ((!z. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7); --(z$8)] =
           X1 z) /\
      (!z. vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8; --(z$7)] =
           X2 z) /\
      (!z. vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0] = X3 z) /\
      (!z. vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0] = X4 z) /\
      (!z. vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6] = X5 z) /\
      (!z. vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5] = X6 z)) /\
     (linear X1 /\ linear X2 /\ linear X3 /\ linear X4 /\ linear X5 /\
      linear X6) /\
     (!u q. h u (X1 q) = X1 (h u q)) /\ (!u q. h u (X2 q) = X2 (h u q)) /\
     (!u q. h u (X3 q) = X3 (h u q)) /\ (!u q. h u (X4 q) = X4 (h u q)) /\
     (!u q. h u (X5 q) = X5 (h u q)) /\ (!u q. h u (X6 q) = X6 (h u q))`,
  MAP_EVERY EXISTS_TAC
   [`\x:real^8. ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                          (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2`;
    `\(u:real^8) (p:real^8).
      vector[Re(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Im(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Re(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Im(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Re(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Im(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Re(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8));
             Im(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8))]:real^8`;
    `\y:complex^2^2.
        vector[Re((ring_matrix_inv complex_ring y)$1$1);
               Im((ring_matrix_inv complex_ring y)$1$1);
               Re((ring_matrix_inv complex_ring y)$1$2);
               Im((ring_matrix_inv complex_ring y)$1$2);
               Re((ring_matrix_inv complex_ring y)$2$1);
               Im((ring_matrix_inv complex_ring y)$2$1);
               Re((ring_matrix_inv complex_ring y)$2$2);
               Im((ring_matrix_inv complex_ring y)$2$2)]:real^8`;
    `\z:real^8. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                      --(z$8)]:real^8`;
    `\z:real^8. vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                      --(z$7)]:real^8`;
    `\z:real^8. vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8`;
    `\z:real^8. vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]:real^8`;
    `\z:real^8. vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]:real^8`;
    `\z:real^8. vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]:real^8`]
  THEN
  REWRITE_TAC[CR_CONV_BILINEAR_MAT8; CR_CONV_GL2C_COORDS_CONTINUOUS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:complex^2^2` THEN
    EXISTS_TAC
     `vector[Re((m:complex^2^2)$1$1); Im(m$1$1); Re(m$1$2); Im(m$1$2);
             Re(m$2$1); Im(m$2$1); Re(m$2$2); Im(m$2$2)]:real^8` THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND];
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; COMPLEX_RING_MATRIX_MUL_MAT2];
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
              VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              RE_ADD; IM_ADD; complex_mul; RE; IM] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

(* The convolution with a smooth function ph of compact support as an        *)
(* integral against a finite measure on a compact subset of GL2(C) (the      *)
(* restriction of the Haar measure to a compact set that carries ph), for    *)
(* every right factor.                                                       *)

let GL2C_CONV_PARAMETER_FORM = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph
     ==> ?(m:(complex^2^2)measure_space) (K:complex^2^2->bool).
           compact_in (general_linear_topology complex_ring euclidean) K /\
           measure_carrier m SUBSET K /\
           measure_carrier m IN measure_finite m /\
           (!u. open_in (general_linear_topology complex_ring euclidean) u
                ==> {x | x IN measure_carrier m /\ x IN u} IN
                    measure_sets m) /\
           continuous_map
             (general_linear_topology complex_ring euclidean,euclidean) ph /\
           (!(q:complex^2^2->complex) (z:complex^2^2).
                cbd_real_gl2c_conv mu ph q z =
                measure_integral m
                  (\y. ph y *
                       q(ring_matrix_mul complex_ring
                           (ring_matrix_inv complex_ring y) z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_CONV_GL2C_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `K:complex^2^2->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `mu:(complex^2^2)measure_space`; `K:complex^2^2->bool`]
   (INST_TYPE [`:2`,`:N`] RADON_MEASURE_RESTRICT_COMPACT)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "restr")))) THEN
  MAP_EVERY EXISTS_TAC
   [`restrict_measure (mu:(complex^2^2)measure_space) K`;
    `K:complex^2^2->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_real_gl2c_conv] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "restr" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO]);;

(* The Casimir operator of a convolution is the convolution with the Casimir *)
(* operator of the right factor (an equation of functions on all complex 2 x *)
(* 2 matrices: both sides vanish at the singular ones).                      *)

let GL2C_CASIMIR_CONVOLUTION_EQ = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph /\ smooth_compact_gl2c ps
     ==> local_casimir_hol (cbd_real_gl2c_conv mu ph ps) =
         cbd_real_gl2c_conv mu ph (local_casimir_hol ps)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC GL2C_COORDS_EXIST THEN
  (* the formula of the Casimir operator in the coordinates *)
  SUBGOAL_THEN
   `!(w:complex^2^2->complex) (G:real^8->complex) (VH:real^8->complex)
     (VF:real^8->complex).
       smooth_compact_gl2c w /\
       (!z. w ((c8:real^8->complex^2^2) z) = G z) /\
       (!z. VH z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) ((X1:real^8->real^8) z) -
                    ii * frechet_derivative G (at z)
                           ((X2:real^8->real^8) z))) /\
       (!z. VF z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) ((X3:real^8->real^8) z) -
                    ii * frechet_derivative G (at z)
                           ((X4:real^8->real^8) z)))
       ==> !y. local_casimir_hol w (c8 y) =
               --(Cx(&1 / &4) * Cx(&1 / &2) *
                  (frechet_derivative VH (at y) (X1 y) -
                   ii * frechet_derivative VH (at y) (X2 y)) -
                  Cx(&1 / &2) * VH y +
                  Cx(&1 / &2) *
                  (frechet_derivative VF (at y) ((X5:real^8->real^8) y) -
                   ii * frechet_derivative VF (at y)
                          ((X6:real^8->real^8) y)))`
  (LABEL_TAC "CAS") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`w:complex^2^2->complex`; `G:real^8->complex`; `VH:real^8->complex`;
      `VF:real^8->complex`; `X1:real^8->real^8`; `X2:real^8->real^8`;
      `X3:real^8->real^8`; `X4:real^8->real^8`; `X5:real^8->real^8`;
      `X6:real^8->real^8`] LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the measure and the convolution as a parameter integral *)
  MP_TAC(ISPECL [`mu:(complex^2^2)measure_space`; `ph:complex^2^2->complex`]
    GL2C_CONV_PARAMETER_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(complex^2^2)measure_space`
   (X_CHOOSE_THEN `K:complex^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pf")))))))) THEN
  SUBGOAL_THEN
   `!(q:complex^2^2->complex) (p:real^8).
        cbd_real_gl2c_conv mu ph q ((c8:real^8->complex^2^2) p) =
        measure_integral m
          (\y. ph y * q (c8 ((h:real^8->real^8->real^8)
                               ((cv:complex^2^2->real^8) y) p)))`
  (LABEL_TAC "CI") THENL
   [REPEAT GEN_TAC THEN USE_THEN "pf" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the right factor in the coordinates and its derivatives *)
  SUBGOAL_THEN
   `?g:real^8->complex.
       !x. (ps:complex^2^2->complex) ((c8:real^8->complex^2^2) x) = g x`
  (X_CHOOSE_THEN `g:real^8->complex` (LABEL_TAC "g")) THENL
   [EXISTS_TAC `\x:real^8. (ps:complex^2^2->complex) (c8 x)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_on (:real^8) (g:real^8->complex) /\
    compact(closure{z | ~(g z = Cx(&0))})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ps:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(gH:real^8->complex) (gF:real^8->complex).
       (!z. Cx(&1 / &2) *
            (frechet_derivative g (at z) ((X1:real^8->real^8) z) -
             ii * frechet_derivative g (at z) ((X2:real^8->real^8) z)) =
            gH z) /\
       (!z. Cx(&1 / &2) *
            (frechet_derivative g (at z) ((X3:real^8->real^8) z) -
             ii * frechet_derivative g (at z) ((X4:real^8->real^8) z)) =
            gF z)`
  (X_CHOOSE_THEN `gH:real^8->complex` (X_CHOOSE_THEN `gF:real^8->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "gH") (LABEL_TAC "gF")))) THENL
   [MAP_EVERY EXISTS_TAC
     [`\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (g:real^8->complex) (at z)
            ((X1:real^8->real^8) z) -
          ii * frechet_derivative g (at z) ((X2:real^8->real^8) z))`;
      `\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (g:real^8->complex) (at z)
            ((X3:real^8->real^8) z) -
          ii * frechet_derivative g (at z) ((X4:real^8->real^8) z))`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(smooth_on (:real^8) (gH:real^8->complex) /\
     compact(closure{z | ~(gH z = Cx(&0))})) /\
    (smooth_on (:real^8) (gF:real^8->complex) /\
     compact(closure{z | ~(gF z = Cx(&0))}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`g:real^8->complex`; `X1:real^8->real^8`; `X2:real^8->real^8`]
       SMOOTH_COMPACT_HALF_WIRTINGER);
      MP_TAC(ISPECL
       [`g:real^8->complex`; `X3:real^8->real^8`; `X4:real^8->real^8`]
       SMOOTH_COMPACT_HALF_WIRTINGER)] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(gHH:real^8->complex) (gFE:real^8->complex).
       (!z. Cx(&1 / &2) *
            (frechet_derivative gH (at z) ((X1:real^8->real^8) z) -
             ii * frechet_derivative gH (at z) ((X2:real^8->real^8) z)) =
            gHH z) /\
       (!z. Cx(&1 / &2) *
            (frechet_derivative gF (at z) ((X5:real^8->real^8) z) -
             ii * frechet_derivative gF (at z) ((X6:real^8->real^8) z)) =
            gFE z)`
  (X_CHOOSE_THEN `gHH:real^8->complex` (X_CHOOSE_THEN `gFE:real^8->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "gHH") (LABEL_TAC "gFE")))) THENL
   [MAP_EVERY EXISTS_TAC
     [`\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (gH:real^8->complex) (at z)
            ((X1:real^8->real^8) z) -
          ii * frechet_derivative gH (at z) ((X2:real^8->real^8) z))`;
      `\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (gF:real^8->complex) (at z)
            ((X5:real^8->real^8) z) -
          ii * frechet_derivative gF (at z) ((X6:real^8->real^8) z))`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gHH:real^8->complex) continuous_on (:real^8) /\
    (gH:real^8->complex) continuous_on (:real^8) /\
    (gFE:real^8->complex) continuous_on (:real^8)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON THENL
     [MP_TAC(ISPECL
       [`gH:real^8->complex`; `X1:real^8->real^8`; `X2:real^8->real^8`]
       SMOOTH_COMPACT_HALF_WIRTINGER) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`gF:real^8->complex`; `X5:real^8->real^8`; `X6:real^8->real^8`]
       SMOOTH_COMPACT_HALF_WIRTINGER) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* the four derivatives pass under the integral *)
  MAP_EVERY (fun (gt,gg,xa,xb,lab) ->
    MP_TAC(ISPECL
     [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
      `m:(complex^2^2)measure_space`; `K:complex^2^2->bool`;
      `ph:complex^2^2->complex`; `cv:complex^2^2->real^8`;
      `h:real^8->real^8->real^8`; gt; gg; xa; xb]
     MEASURE_INTEGRAL_BILINEAR_COMP_HALF_WIRTINGER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC lab)])
   [`g:real^8->complex`,`gH:real^8->complex`,
    `X1:real^8->real^8`,`X2:real^8->real^8`,"s1";
    `g:real^8->complex`,`gF:real^8->complex`,
    `X3:real^8->real^8`,`X4:real^8->real^8`,"s2";
    `gH:real^8->complex`,`gHH:real^8->complex`,
    `X1:real^8->real^8`,`X2:real^8->real^8`,"s3";
    `gF:real^8->complex`,`gFE:real^8->complex`,
    `X5:real^8->real^8`,`X6:real^8->real^8`,"s4"] THEN
  (* the left side *)
  USE_THEN "CAS" (MP_TAC o SPECL
   [`cbd_real_gl2c_conv mu (ph:complex^2^2->complex) ps`;
    `\p:real^8. measure_integral m
       (\x:complex^2^2. ph x *
          (g:real^8->complex)
            ((h:real^8->real^8->real^8) ((cv:complex^2^2->real^8) x) p))`;
    `\p:real^8. measure_integral m
       (\x:complex^2^2. ph x *
          (gH:real^8->complex)
            ((h:real^8->real^8->real^8) ((cv:complex^2^2->real^8) x) p))`;
    `\p:real^8. measure_integral m
       (\x:complex^2^2. ph x *
          (gF:real^8->complex)
            ((h:real^8->real^8->real^8) ((cv:complex^2^2->real^8) x) p))`])
  THEN REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CR_CONV_SMOOTH_COMPACT_C THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN USE_THEN "CI" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "g" (fun th -> REWRITE_TAC[th]);
      GEN_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "s1" MATCH_ACCEPT_TAC;
      GEN_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "s2" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "s3" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "s4" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "lhs") THEN
  (* the right side *)
  USE_THEN "CAS" (MP_TAC o SPECL
   [`ps:complex^2^2->complex`; `g:real^8->complex`; `gH:real^8->complex`;
    `gF:real^8->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "gHH" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gFE" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "rhs") THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex^2^2` THEN
  SUBGOAL_THEN `?y:real^8. (c8:real^8->complex^2^2) y = z`
  (X_CHOOSE_THEN `y:real^8` (SUBST1_TAC o SYM)) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "lhs" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "CI" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rhs" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`m:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
    `\x:complex^2^2. (gHH:real^8->complex)
        ((h:real^8->real^8->real^8) ((cv:complex^2^2->real^8) x) y)`;
    `\x:complex^2^2. (gH:real^8->complex)
        ((h:real^8->real^8->real^8) ((cv:complex^2^2->real^8) x) y)`;
    `\x:complex^2^2. (gFE:real^8->complex)
        ((h:real^8->real^8->real^8) ((cv:complex^2^2->real^8) x) y)`;
    `Cx(&1 / &4)`; `Cx(&1 / &2)`] MEASURE_INTEGRAL_CASIMIR_COMBINATION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_BILINEAR_COMP THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `K:complex^2^2->bool`] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ========================================================================= *)
(* PART 3. The Casimir operator on GL2(C): constant multiples, and the       *)
(* passage from the seed through an iterated convolution.                    *)
(* ========================================================================= *)

(* Constant multiples under the Casimir operator of GL2(C), for every        *)
(* function: the derivative along a flow, taken as 0 where it does not       *)
(* exist, of a constant multiple is the multiple (the derivatives are those  *)
(* of cbd_ann_rd).                                                           *)

let LOCAL_CASIMIR_HOL_CMUL = prove
 (`!(c:complex) (f:complex^2^2->complex).
     local_casimir_hol (\y. c * f y) = (\y. c * local_casimir_hol f y)`,
  let rd = prove
   (`!(fl:real->complex^2^2) (c:complex) (q:complex^2^2->complex).
        cbd_ann_rd fl (\y. c * q y) = (\x. c * cbd_ann_rd fl q x)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_rd; FUN_EQ_THM] THEN
    X_GEN_TAC `x:complex^2^2` THEN
    REWRITE_TAC[CR_ADELIC_DERIVATIVE_OR_ZERO_CMUL]) in
  let del = prove
   (`!(m:real->complex^2^2) (mi:real->complex^2^2) (c:complex)
      (q:complex^2^2->complex).
        (\x. Cx(&1 / &2) *
             (cbd_ann_rd m (\y. c * q y) x -
              ii * cbd_ann_rd mi (\y. c * q y) x)) =
        (\x. c * (Cx(&1 / &2) *
                  (cbd_ann_rd m q x - ii * cbd_ann_rd mi q x)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rd; FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING) in
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `b:complex^2^2` THEN REWRITE_TAC[CBDANN8_LOCAL_CASIMIR] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[del] THEN REWRITE_TAC[rd] THEN
  CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING);;

(* The fold of convolutions of a family f2 that is the family f1 with the    *)
(* Casimir operator applied to the seed f1 w: the Casimir operator of the    *)
(* fold.                                                                     *)

let LSKC_FOLD_CASIMIR = prove
 (`!(hm:(complex^2^2)measure_space)
    (f1:A->complex^2^2->complex) (f2:A->complex^2^2->complex)
    (w:A) (t:A list).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\
     smooth_compact_gl2c (f1 w) /\
     (!u. MEM u t ==> smooth_compact_gl2c (f1 u)) /\
     f2 w = local_casimir_hol (f1 w) /\
     (!u. MEM u t ==> f2 u = f1 u)
     ==> ITLIST (\u acc. cbd_real_gl2c_conv hm (f2 u) acc) t (f2 w) =
         local_casimir_hol
           (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc) t (f1 w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "haar") (CONJUNCTS_THEN2
   (LABEL_TAC "sw") (CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2
     (LABEL_TAC "f2w") (LABEL_TAC "f2t"))))) THEN
  SUBGOAL_THEN
   `ITLIST (\(u:A) (acc:complex^2^2->complex).
               cbd_real_gl2c_conv hm ((f2:A->complex^2^2->complex) u) acc)
           t (f2 (w:A)) =
    ITLIST (\u acc. cbd_real_gl2c_conv hm
                      ((f1:A->complex^2^2->complex) u) acc)
           t (f2 w)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LSKW_ITLIST_EQ THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "f2w" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\ph:complex^2^2->complex. smooth_compact_gl2c ph`;
    `\(u:A) (acc:complex^2^2->complex).
        cbd_real_gl2c_conv hm ((f1:A->complex^2^2->complex) u) acc`;
    `local_casimir_hol`;
    `t:A list`; `(f1:A->complex^2^2->complex) w`] ITLIST_COMMUTING_MAP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `ps:complex^2^2->complex`] THEN STRIP_TAC THENL
   [MATCH_MP_TAC CR_CONV_SMOOTH_COMPACT_C THEN ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GL2C_CASIMIR_CONVOLUTION_EQ THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 4. The factors over k of the partner of a pure tensor (the folds of  *)
(* convolutions along the lists) for a family f1 and for the family f2 that  *)
(* has the Casimir operator at w: the same at the places other than v, the   *)
(* Casimir operator applied at v.                                            *)
(* ========================================================================= *)

let LSKC_FACTORS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (hm:(complex^2^2)measure_space)
    (v:A->real) (w:B->real) (ws:(A->real)->(B->real)list)
    (f1:(B->real)->complex^2^2->complex)
    (f2:(B->real)->complex^2^2->complex) (v':A->real).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\
     v IN infinite_places k /\ v' IN infinite_places k /\
     w IN places_above (k,l) h v /\
     HD (ws v) = w /\ ~(MEM w (TL (ws v))) /\
     HD (ws v') IN places_above (k,l) h v' /\
     (!u. MEM u (TL (ws v')) ==> u IN places_above (k,l) h v') /\
     (!u. u IN infinite_places l
          ==> smooth_compact_gl2c (f1 u) /\ cbd_real_u2_bi_invariant (f1 u)) /\
     f2 w = local_casimir_hol (f1 w) /\
     (!u. ~(u = w) ==> f2 u = f1 u)
     ==> (smooth_compact_gl2c
            (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                    (TL (ws v')) (f1 (HD (ws v')))) /\
          cbd_real_u2_bi_invariant
            (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                    (TL (ws v')) (f1 (HD (ws v'))))) /\
         ITLIST (\u acc. cbd_real_gl2c_conv hm (f2 u) acc)
                (TL (ws v')) (f2 (HD (ws v'))) =
         (if v' = v
          then local_casimir_hol
                 (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                         (TL (ws v')) (f1 (HD (ws v'))))
          else ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                      (TL (ws v')) (f1 (HD (ws v'))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "haar") (CONJUNCTS_THEN2
   (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "v'") (CONJUNCTS_THEN2
    (LABEL_TAC "w") (CONJUNCTS_THEN2 (LABEL_TAC "hd") (CONJUNCTS_THEN2
     (LABEL_TAC "tl") (CONJUNCTS_THEN2 (LABEL_TAC "hd'") (CONJUNCTS_THEN2
      (LABEL_TAC "tl'") (CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2
       (LABEL_TAC "f2w") (LABEL_TAC "f2o"))))))))))) THEN
  SUBGOAL_THEN
   `!(u:B->real) (v0:A->real).
        u IN places_above (k:A ring,l:B ring) (h:A->B) v0
        ==> smooth_compact_gl2c ((f1:(B->real)->complex^2^2->complex) u) /\
            cbd_real_u2_bi_invariant (f1 u)`
  (LABEL_TAC "cla") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[places_above; IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c ((f1:(B->real)->complex^2^2->complex) w) /\
    cbd_real_u2_bi_invariant (f1 w)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cla" MATCH_MP_TAC THEN EXISTS_TAC `v:A->real` THEN
    USE_THEN "w" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c
      ((f1:(B->real)->complex^2^2->complex)
       (HD ((ws:(A->real)->(B->real)list) v'))) /\
    cbd_real_u2_bi_invariant (f1 (HD (ws v')))`
  (LABEL_TAC "chd") THENL
   [USE_THEN "cla" MATCH_MP_TAC THEN EXISTS_TAC `v':A->real` THEN
    USE_THEN "hd'" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. MEM u (TL ((ws:(A->real)->(B->real)list) v'))
        ==> smooth_compact_gl2c ((f1:(B->real)->complex^2^2->complex) u) /\
            cbd_real_u2_bi_invariant (f1 u)`
  (LABEL_TAC "ctl") THENL
   [X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
    USE_THEN "cla" MATCH_MP_TAC THEN EXISTS_TAC `v':A->real` THEN
    USE_THEN "tl'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`hm:(complex^2^2)measure_space`;
      `f1:(B->real)->complex^2^2->complex`;
      `TL ((ws:(A->real)->(B->real)list) v')`;
      `(f1:(B->real)->complex^2^2->complex) (HD (ws (v':A->real)))`]
     LSKW_FOLD_CLASS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "haar" ACCEPT_TAC;
        USE_THEN "chd" (ACCEPT_TAC o CONJUNCT1);
        USE_THEN "chd" (ACCEPT_TAC o CONJUNCT2);
        USE_THEN "ctl" ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v':A->real) = v` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
    REWRITE_TAC[] THEN USE_THEN "hd" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`hm:(complex^2^2)measure_space`;
      `f1:(B->real)->complex^2^2->complex`;
      `f2:(B->real)->complex^2^2->complex`; `w:B->real`;
      `TL ((ws:(A->real)->(B->real)list) v)`] LSKC_FOLD_CASIMIR) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "haar" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
      USE_THEN "ctl" (MP_TAC o SPEC `u:B->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "f2w" ACCEPT_TAC;
      X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
      USE_THEN "f2o" MATCH_MP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      REMOVE_THEN "tl" MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u. u IN places_above (k:A ring,l:B ring) (h:A->B) v' ==> ~(u = w)`
  (LABEL_TAC "nw") THENL
   [X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `v':A->real`;
      `w:B->real`] PLACES_ABOVE_UNIQUE_BELOW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f2:(B->real)->complex^2^2->complex)
      (HD ((ws:(A->real)->(B->real)list) v')) = f1 (HD (ws v'))`
  SUBST1_TAC THENL
   [USE_THEN "f2o" MATCH_MP_TAC THEN USE_THEN "nw" MATCH_MP_TAC THEN
    USE_THEN "hd'" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LSKW_ITLIST_EQ THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`u:B->real`; `ps:complex^2^2->complex`] THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "f2o" MATCH_MP_TAC THEN USE_THEN "nw" MATCH_MP_TAC THEN
  USE_THEN "tl'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* PART 5. The left Casimir operator at a place v, cut off outside GL2 of    *)
(* the infinite adeles, on finite sums of pure tensors and of multiples of   *)
(* pure tensors over a field without real places: it acts on the factors at  *)
(* v (ANN_ARCH_CASIMIR_TENSOR term by term).                                 *)
(* ========================================================================= *)

let LSKC_CASIMIR_TENSORS = prove
 (`!(k:A ring) (v:A->real) (n:num)
    (fk:num->(A->real)->complex^2^2->complex)
    (gk:num->(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     (!q u. q < n /\ u IN infinite_places k
            ==> smooth_compact_gl2c (fk q u) /\
                cbd_real_u2_bi_invariant (fk q u)) /\
     (!q u. gk q u = if u = v then local_casimir_hol (fk q v) else fk q u)
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k v
                     (\y. vsum {q | q < n}
                            (\q. cbd_arch_pure_tensor k (fk q) y)) x
              else Cx(&0)) =
         (\x. vsum {q | q < n} (\q. cbd_arch_pure_tensor k (gk q) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fj")
     (LABEL_TAC "gk"))))) THEN
  SUBGOAL_THEN
   `!q. (gk:num->(A->real)->complex^2^2->complex) q =
        (\u. if u = v then local_casimir_hol (fk q v) else fk q u)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `u:A->real` THEN USE_THEN "gk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q < n
        ==> cbd_arch_pure_tensor (k:A ring)
              ((fk:num->(A->real)->complex^2^2->complex) q) IN
            cbd_ann_smooth k`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_ALGEBRA_SMOOTH THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(fk:num->(A->real)->complex^2^2->complex) q`]
     LS_ARCH_TENSOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
      USE_THEN "fj" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(x:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`;
      `\q:num. cbd_arch_pure_tensor (k:A ring)
                 ((fk:num->(A->real)->complex^2^2->complex) q)`]
     CBDANN8_CASIMIR_VSUM) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPEC `n:num`)] THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`;
      `(fk:num->(A->real)->complex^2^2->complex) q`;
      `x:((A->complex)->complex)^2^2`] ANN_ARCH_CASIMIR_TENSOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
      USE_THEN "fj" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[cbd_arch_pure_tensor] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* The same for a constant a times each pure tensor: the constant goes into  *)
(* the factor at v and comes out again (CBDANN3_TENSOR_CMUL,                 *)
(* LOCAL_CASIMIR_HOL_CMUL).                                                  *)

let LSKC_CASIMIR_SCALED_TENSORS = prove
 (`!(k:A ring) (v:A->real) (a:complex) (n:num)
    (fk:num->(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     (!q u. q < n /\ u IN infinite_places k
            ==> smooth_compact_gl2c (fk q u) /\
                cbd_real_u2_bi_invariant (fk q u))
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k v
                     (\y. vsum {q | q < n}
                            (\q. a * cbd_arch_pure_tensor k (fk q) y)) x
              else Cx(&0)) =
         (\x. vsum {q | q < n}
                (\q. a *
                     cbd_arch_pure_tensor k
                       (\u. if u = v then local_casimir_hol (fk q v)
                            else fk q u) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
   (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "cl")))) THEN
  SUBGOAL_THEN
   `!q. q < n
        ==> smooth_compact_gl2c
              ((fk:num->(A->real)->complex^2^2->complex) q v) /\
            cbd_real_u2_bi_invariant (fk q v)`
  (LABEL_TAC "clv") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:((A->complex)->complex)^2^2.
        vsum {q | q < n}
             (\q. (a:complex) *
                  cbd_arch_pure_tensor (k:A ring)
                    ((fk:num->(A->real)->complex^2^2->complex) q) y)) =
    (\y. vsum {q | q < n}
           (\q. cbd_arch_pure_tensor k
                  (\u. if u = v then (\m:complex^2^2. a * fk q v m)
                       else fk q u) y))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN BETA_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `a:complex`;
      `(fk:num->(A->real)->complex^2^2->complex) q`;
      `y:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_CMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `n:num`;
    `\(q:num) (u:A->real).
        if u = v
        then (\m:complex^2^2.
                (a:complex) *
                (fk:num->(A->real)->complex^2^2->complex) q v m)
        else fk q u`;
    `\(q:num) (u:A->real).
        if u = v
        then local_casimir_hol
              (\m:complex^2^2.
                 (a:complex) *
                 (fk:num->(A->real)->complex^2^2->complex) q v m)
        else fk q u`]
   LSKC_CASIMIR_TENSORS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:num`; `u:A->real`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(u:A->real) = v` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL
         [`(fk:num->(A->real)->complex^2^2->complex) q v`; `a:complex`]
         CBDANN3_CLASS_CMUL) THEN
        ANTS_TAC THENL
         [USE_THEN "clv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN ACCEPT_TAC];
        USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`q:num`; `u:A->real`] THEN
      ASM_CASES_TAC `(u:A->real) = v` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN BETA_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `a:complex`;
    `\u:A->real.
        if u = v
        then local_casimir_hol
              ((fk:num->(A->real)->complex^2^2->complex) q v)
        else fk q u`;
    `y:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_CMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN MATCH_MP_TAC CBDANN3_TENSOR_EQ THEN
  X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(u:A->real) = v` THEN
  ASM_REWRITE_TAC[LOCAL_CASIMIR_HOL_CMUL; ETA_AX]);;

(* ========================================================================= *)
(* PART 6. The statement for a finite sum of pure tensors, and               *)
(* LS_K3_CASIMIR_ACCEPTED.                                                   *)
(* ========================================================================= *)

let LSKC_TENSORS_CASE = prove
 (`!(k:A ring) (l:B ring) h sg (v:A->real) (w:B->real)
    (n:num) (fj:num->(B->real)->complex^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     real_infinite_places l = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     v IN infinite_places k /\ w IN places_above (k,l) h v /\
     (!q u. q < n /\ u IN infinite_places l
            ==> smooth_compact_gl2c (fj q u) /\
                cbd_real_u2_bi_invariant (fj q u))
     ==> cbd_split_arch_partner (k,l) h sg
           (\y. if y IN group_carrier
                         (general_linear_group(infinite_adele_ring l))
                then arch_left_casimir l w
                       (\y. vsum {q | q < n}
                              (\q. cbd_arch_pure_tensor l (fj q) y)) y
                else Cx(&0)) =
         (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k v
                     (cbd_split_arch_partner (k,l) h sg
                        (\y. vsum {q | q < n}
                               (\q. cbd_arch_pure_tensor l (fj q) y))) x
              else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "rl") (CONJUNCTS_THEN2
     (LABEL_TAC "io") (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2
       (LABEL_TAC "w") (LABEL_TAC "cl"))))))) THEN
  USE_THEN "cyc" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs) THEN
    LABEL_TAC "deg" (MATCH_MP PRIME_GE_2 (el 4 cs))) THEN
  USE_THEN "w" (fun th -> LABEL_TAC "wl"
    (CONJUNCT1(REWRITE_RULE[places_above; IN_ELIM_THM] th))) THEN
  X_CHOOSE_THEN `hm:(complex^2^2)measure_space` (LABEL_TAC "haar")
    EXISTS_HAAR_MEASURE_GL2_COMPLEX THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    LSKW_PLACE_LISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:(A->real)->(B->real)list`
    (CONJUNCTS_THEN2 (LABEL_TAC "hd") (CONJUNCTS_THEN2 (LABEL_TAC "tl")
      (LABEL_TAC "ws")))) THEN
  SUBGOAL_THEN
   `!v':A->real.
        v' IN infinite_places k
        ==> set_of_list ((ws:(A->real)->(B->real)list) v') =
            places_above (k:A ring,l:B ring) (h:A->B) v' /\
            PAIRWISE (\u u'. ~(u = u')) (ws v')`
  (LABEL_TAC "ws2") THENL
   [X_GEN_TAC `v':A->real` THEN DISCH_TAC THEN
    USE_THEN "ws" (MP_TAC o SPEC `v':A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `hm:(complex^2^2)measure_space`] LSKW_PARTNER_TENSORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (LABEL_TAC "pt")) THEN
  SUBGOAL_THEN
   `?gj:num->(B->real)->complex^2^2->complex.
        !q u. gj q u =
              if u = w then local_casimir_hol (fj q w) else fj q u`
  (X_CHOOSE_THEN `gj:num->(B->real)->complex^2^2->complex`
    (LABEL_TAC "gj")) THENL
   [EXISTS_TAC
     `\(q:num) (u:B->real).
         if u = w
         then local_casimir_hol
               ((fj:num->(B->real)->complex^2^2->complex) q w)
         else fj q u` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `n:num`;
    `fj:num->(B->real)->complex^2^2->complex`;
    `gj:num->(B->real)->complex^2^2->complex`] LSKC_CASIMIR_TENSORS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nl" ACCEPT_TAC;
      USE_THEN "rl" ACCEPT_TAC;
      USE_THEN "wl" ACCEPT_TAC;
      USE_THEN "cl" ACCEPT_TAC;
      USE_THEN "gj" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!q u. q < n /\ u IN infinite_places (l:B ring)
          ==> smooth_compact_gl2c
                ((gj:num->(B->real)->complex^2^2->complex) q u) /\
              cbd_real_u2_bi_invariant (gj q u)`
  (LABEL_TAC "clg") THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `u:B->real`] THEN STRIP_TAC THEN
    USE_THEN "gj" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THENL
     [MATCH_MP_TAC CR_CASIMIR_HOL_U2 THEN USE_THEN "cl" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v'. q < n /\ v' IN infinite_places (k:A ring)
           ==> (smooth_compact_gl2c
                  (ITLIST (\u acc. cbd_real_gl2c_conv hm
                             ((fj:num->(B->real)->complex^2^2->complex) q u)
                             acc)
                          (TL ((ws:(A->real)->(B->real)list) v'))
                          (fj q (HD (ws v')))) /\
                cbd_real_u2_bi_invariant
                  (ITLIST (\u acc. cbd_real_gl2c_conv hm (fj q u) acc)
                          (TL (ws v')) (fj q (HD (ws v'))))) /\
               ITLIST (\u acc. cbd_real_gl2c_conv hm
                         ((gj:num->(B->real)->complex^2^2->complex) q u) acc)
                      (TL (ws v')) (gj q (HD (ws v'))) =
               (if v' = v
                then local_casimir_hol
                       (ITLIST (\u acc. cbd_real_gl2c_conv hm (fj q u) acc)
                               (TL (ws v')) (fj q (HD (ws v'))))
                else ITLIST (\u acc. cbd_real_gl2c_conv hm (fj q u) acc)
                            (TL (ws v')) (fj q (HD (ws v'))))`
  (LABEL_TAC "fac") THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v':A->real`] THEN STRIP_TAC THEN
    USE_THEN "ws" (MP_TAC o SPEC `v':A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `hm:(complex^2^2)measure_space`;
      `v:A->real`; `w:B->real`; `ws:(A->real)->(B->real)list`;
      `(fj:num->(B->real)->complex^2^2->complex) q`;
      `(gj:num->(B->real)->complex^2^2->complex) q`; `v':A->real`]
     LSKC_FACTORS) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "haar" ACCEPT_TAC;
      USE_THEN "v" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "w" ACCEPT_TAC;
      USE_THEN "hd" ACCEPT_TAC;
      USE_THEN "tl" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL
   [`n:num`; `gj:num->(B->real)->complex^2^2->complex`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "clg" ACCEPT_TAC; USE_THEN "ws2" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL
   [`n:num`; `fj:num->(B->real)->complex^2^2->complex`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "cl" ACCEPT_TAC; USE_THEN "ws2" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `Cx c0`; `n:num`;
    `\(q:num) (v':A->real).
        ITLIST (\(u:B->real) (acc:complex^2^2->complex).
                   cbd_real_gl2c_conv hm
                     ((fj:num->(B->real)->complex^2^2->complex) q u) acc)
               (TL ((ws:(A->real)->(B->real)list) v'))
               (fj q (HD (ws v')))`]
   LSKC_CASIMIR_SCALED_TENSORS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nk" ACCEPT_TAC;
      USE_THEN "rk" ACCEPT_TAC;
      USE_THEN "v" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`q:num`; `v':A->real`] THEN DISCH_TAC THEN
      USE_THEN "fac" (MP_TAC o SPECL [`q:num`; `v':A->real`]) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN BETA_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN MATCH_MP_TAC CBDANN3_TENSOR_EQ THEN
  X_GEN_TAC `v':A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "fac" (MP_TAC o SPECL [`q:num`; `v':A->real`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_CASES_TAC `(v':A->real) = v` THEN ASM_REWRITE_TAC[]);;

(* The designated partner commutes with the left Casimir operator: an        *)
(* accepted factor over l is a finite sum of pure tensors, since l has more  *)
(* than one infinite place, and l has no real place since k has none.        *)

let LS_K3_CASIMIR_ACCEPTED = prove
 (`!(k:A ring) (l:B ring) h sg pa v w.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     pa IN cbd_arch_accepted l /\
     v IN infinite_places k /\ w IN places_above (k,l) h v
     ==> cbd_split_arch_partner (k,l) h sg
           (\y. if y IN group_carrier
                         (general_linear_group(infinite_adele_ring l))
                then arch_left_casimir l w pa y else Cx(&0)) =
         (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k v
                     (cbd_split_arch_partner (k,l) h sg pa) x
              else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "io") (CONJUNCTS_THEN2
     (LABEL_TAC "pa") (CONJUNCTS_THEN2 (LABEL_TAC "v")
       (LABEL_TAC "w")))))) THEN
  USE_THEN "cyc" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs) THEN
    LABEL_TAC "deg" (MATCH_MP PRIME_GE_2 (el 4 cs))) THEN
  SUBGOAL_THEN `real_infinite_places (l:B ring) = {}` (LABEL_TAC "rl") THENL
   [REWRITE_TAC[LSKT_REAL_PLACES_EMPTY] THEN
    MATCH_MP_TAC REAL_EMBEDDINGS_EMPTY_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[GSYM LSKT_REAL_PLACES_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?u:B->real. infinite_places (l:B ring) = {u})`
  (LABEL_TAC "two") THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:B->real` (LABEL_TAC "one")) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`]
      LSKW_PLACES_ABOVE_TWO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[places_above; IN_ELIM_THM] THEN
    USE_THEN "one" (fun th -> REWRITE_TAC[th; IN_SING]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "pa" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]) THEN
  USE_THEN "two" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
    `fj:num->(B->real)->complex^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") SUBST1_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->real`; `w:B->real`;
    `n:num`; `fj:num->(B->real)->complex^2^2->complex`]
   LSKC_TENSORS_CASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

the_interface := cbd_split_arch_casimir_saved_interface;;
type_invention_error := cbd_split_arch_casimir_saved_tie;;
