(* ========================================================================= *)
(* The twisted split transform on GL2(C): regularity, linearity, injectivity *)
(* and range (Langlands-Tunnell, the place C over R).                        *)
(*                                                                           *)
(* Main theorems (ph a smooth compactly supported function on GL2(C); tST =  *)
(* twisted_split_transform of archgl2.ml):                                   *)
(*   CR_U2_IMP_SU2_BI_INVARIANT, CR_SU2_AVERAGE_U2  a bi-U(2)-invariant      *)
(*       function is su2_bi_invariant and equals its twisted average, so     *)
(*       tST ph a1 a2 is the integral of ph over the matrices [[sqrt a1, v], *)
(*       [0, sqrt a2]], v in C;                                              *)
(*   CR_SMOOTH_COMPACT_GL2C_LINEAR, CR_TWISTED_SPLIT_LINEAR  the class is a  *)
(*       vector space and tST is linear on it;                               *)
(*   CR_TWISTED_SPLIT_REGULAR  for SU(2)-bi-invariant ph the function        *)
(*       (a1,a2) |-> tST ph a1 a2 is smooth on real^2, vanishes off a        *)
(*       compact subset of the open quadrant and is symmetric;               *)
(*   CR_TWISTED_SPLIT_U2_PROFILE  (TS): for bi-U(2)-invariant ph, tST ph a1  *)
(*       a2 is pi times the integral over t > a1 + a2 of ph at the positive  *)
(*       diagonal matrix of determinant sqrt a1 * sqrt a2 and Frobenius      *)
(*       norm t;                                                             *)
(*   CR_TWISTED_SPLIT_INJECTIVE  a bi-U(2)-invariant ph with tST ph = 0 on   *)
(*       the quadrant is 0;                                                  *)
(*   CR_TWISTED_SPLIT_RANGE  every symmetric smooth function with compact    *)
(*       support in the open quadrant is tST ph for a bi-U(2)-invariant ph;  *)
(*   CR_CASIMIR_HOL_U2  local_casimir_hol keeps the bi-U(2)-invariant class. *)
(*                                                                           *)
(* Proofs. Regularity: the mean of ph over the central circle is again a     *)
(* test function ph0 (SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE) and tST ph a1 a2  *)
(* = G(sqrt a1, sqrt a2), G(s) the integral of ph0 over [[s1,v],[0,s2]]; G   *)
(* is smooth on real^2 (SMOOTH_ON_INTEGRAL_PASTECART), and composition with  *)
(* the square roots is handled in logarithmic coordinates (SMOOTH_ON_        *)
(* COMPOSE_LOG_LOG: the tree has the chain rule for smooth_on only on the    *)
(* whole space). (TS): FIBRE_TWISTED_AVERAGE_PROFILE,                        *)
(* TWISTEDTRANSFORMS_MONOMIALINPUT_EQ_FIBRESIDES and FIBRE_TERMS_ZERO_ZERO.  *)
(* Injectivity: (TS) and a continuous function whose tail integrals vanish.  *)
(* Range: in the coordinates u = sqrt a1 - sqrt a2, p = log(sqrt a1 * sqrt   *)
(* a2) a symmetric function is even in u; Whitney's theorem (EXISTS_LINEAR_  *)
(* SMOOTH_COMPACT_APPLY_SQ_EVEN_ODD of archwhitney.ml) writes it as WW(u^2,  *)
(* p), and ph(g) = Q(|det g|^2, frob g) with Q(d,t) = -(1/pi) (d/du^2 WW)    *)
(* (t - 2 sqrt d, log(d)/2) for d > 0 and 0 otherwise: Q is smooth on real^2 *)
(* with compact support in d > 0, so ph is a test function, and (TS) with    *)
(* the fundamental theorem of calculus gives tST ph = the given function.    *)
(*                                                                           *)
(* Four local lemmas (inside RT2_K5_V_SPLIT_HALF, archcasimirmatch.ml, and   *)
(* LOCAL_CASIMIR_HOL_SU2_BI_INVARIANT, archcasimir.ml) are restated with     *)
(* their proofs under new names: CR_CENTRAL_CIRCLE_INTEGRABLE,               *)
(* CR_UPPER_SLICE_INTEGRABLE, CR_TWISTED_SPLIT_CENTRAL_SLICE,                *)
(* CR_LOCAL_CASIMIR_HOL_LEFT_TRANSLATE. From cbd_real_iwasawa.ml:            *)
(* COMPLEX_RING_MATRIX_MUL_MAT2, COMPLEX_RING_MATRIX_MUL_ASSOC_2, COMPLEX_   *)
(* ROW_ISOMETRY_ROWS.                                                        *)
(*                                                                           *)
(* Part I (sections A to E) consists of general lemmas.                      *)
(* ========================================================================= *)

let cbd_real_twisted_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_iwasawa.ml";;
type_invention_error := cbd_real_twisted_saved_tie;;

let cbd_real_twisted_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Part I. General lemmas.                                                   *)
(*                                                                           *)
(* A. Smoothness on the whole space: real expressions in the coordinates,    *)
(* vectors with two components, pairs.                                       *)
(* ------------------------------------------------------------------------- *)

let SMOOTH_ON_LIFT_COMPONENT_UNIV = prove
 (`!i. smooth_on (:real^M) (\x:real^M. lift(x$i))`,
  GEN_TAC THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
  REWRITE_TAC[OPEN_UNIV; LINEAR_LIFT_COMPONENT]);;

let SMOOTH_ON_LIFT_CONST_UNIV = prove
 (`!c:real. smooth_on (:real^M) (\x:real^M. lift c)`,
  SIMP_TAC[SMOOTH_ON_CONST; OPEN_UNIV]);;

let SMOOTH_ON_LIFT_ADD_UNIV = prove
 (`!(f:real^M->real) (g:real^M->real).
     smooth_on (:real^M) (\x. lift(f x)) /\
     smooth_on (:real^M) (\x. lift(g x))
     ==> smooth_on (:real^M) (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC SMOOTH_ON_ADD THEN ASM_REWRITE_TAC[OPEN_UNIV]);;

let SMOOTH_ON_LIFT_MUL_UNIV = prove
 (`!(f:real^M->real) (g:real^M->real).
     smooth_on (:real^M) (\x. lift(f x)) /\
     smooth_on (:real^M) (\x. lift(g x))
     ==> smooth_on (:real^M) (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_MUL THEN
  ASM_REWRITE_TAC[OPEN_UNIV]);;

let SMOOTH_ON_LIFT_NEG_UNIV = prove
 (`!(f:real^M->real).
     smooth_on (:real^M) (\x. lift(f x))
     ==> smooth_on (:real^M) (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(--(f x))) = (\x. lift(-- &1 * f x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_ON_LIFT_MUL_UNIV THEN
    ASM_REWRITE_TAC[SMOOTH_ON_LIFT_CONST_UNIV]]);;

let SMOOTH_ON_LIFT_SUB_UNIV = prove
 (`!(f:real^M->real) (g:real^M->real).
     smooth_on (:real^M) (\x. lift(f x)) /\
     smooth_on (:real^M) (\x. lift(g x))
     ==> smooth_on (:real^M) (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_sub] THEN
  MATCH_MP_TAC SMOOTH_ON_LIFT_ADD_UNIV THEN
  ASM_SIMP_TAC[SMOOTH_ON_LIFT_NEG_UNIV]);;

let SMOOTH_ON_LIFT_POW_UNIV = prove
 (`!(f:real^M->real) (n:num).
     smooth_on (:real^M) (\x. lift(f x))
     ==> smooth_on (:real^M) (\x. lift(f x pow n))`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[real_pow; SMOOTH_ON_LIFT_CONST_UNIV] THEN
  DISCH_TAC THEN MATCH_MP_TAC SMOOTH_ON_LIFT_MUL_UNIV THEN
  ASM_SIMP_TAC[]);;

let SMOOTH_ON_LIFT_EXP_UNIV = prove
 (`!(f:real^M->real).
     smooth_on (:real^M) (\x. lift(f x))
     ==> smooth_on (:real^M) (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^M)`; `(:real)`; `f:real^M->real`;
                 `\(m:num) (y:real). exp y`] SMOOTH_ON_COMPOSE_REAL) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; ETA_AX; HAS_REAL_DERIVATIVE_EXP]);;

let SMOOTH_ON_LIFT_SQRT_UNIV = prove
 (`!(f:real^M->real).
     (!x. &0 < f x) /\ smooth_on (:real^M) (\x. lift(f x))
     ==> smooth_on (:real^M) (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(sqrt(f x))) =
                (\x. lift(exp(inv(&2) * log(f x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SQRT_UNIQUE THEN
    REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_EXP_N] THEN
    REWRITE_TAC[REAL_FIELD `&2 * inv(&2) * l = l`] THEN
    ASM_SIMP_TAC[EXP_LOG];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_LIFT_EXP_UNIV THEN
  MATCH_MP_TAC SMOOTH_ON_LIFT_MUL_UNIV THEN
  REWRITE_TAC[SMOOTH_ON_LIFT_CONST_UNIV] THEN MATCH_MP_TAC SMOOTH_ON_LOG THEN
  ASM_REWRITE_TAC[OPEN_UNIV]);;

(* Smoothness on the whole space of a real expression in the components.     *)
let SMOOTH_ON_LIFT_UNIV_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_ON_LIFT_CONST_UNIV;
    MATCH_ACCEPT_TAC SMOOTH_ON_LIFT_COMPONENT_UNIV;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SMOOTH_ON_LIFT_ADD_UNIV THEN CONJ_TAC;
    MATCH_MP_TAC SMOOTH_ON_LIFT_SUB_UNIV THEN CONJ_TAC;
    MATCH_MP_TAC SMOOTH_ON_LIFT_MUL_UNIV THEN CONJ_TAC;
    MATCH_MP_TAC SMOOTH_ON_LIFT_NEG_UNIV;
    MATCH_MP_TAC SMOOTH_ON_LIFT_POW_UNIV;
    MATCH_MP_TAC SMOOTH_ON_LIFT_EXP_UNIV]);;

let SMOOTH_ON_VECTOR_2_UNIV = prove
 (`!(f1:real^M->real) (f2:real^M->real).
     smooth_on (:real^M) (\x. lift(f1 x)) /\
     smooth_on (:real^M) (\x. lift(f2 x))
     ==> smooth_on (:real^M) (\x. vector[f1 x; f2 x]:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^M. vector[f1 x; f2 x]:real^2) =
    (\x. drop(lift(f1 x)) % (basis 1:real^2) +
         drop(lift(f2 x)) % (basis 2:real^2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_2; FORALL_2; LIFT_DROP;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN
  ASM_SIMP_TAC[SMOOTH_ON_CONST; OPEN_UNIV]);;

let SMOOTH_ON_PASTECART_UNIV = prove
 (`!(f:real^M->real^N) (g:real^M->real^P).
     smooth_on (:real^M) f /\ smooth_on (:real^M) g
     ==> smooth_on (:real^M) (\x. pastecart (f x) (g x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^M. pastecart ((f:real^M->real^N) x) ((g:real^M->real^P) x)) =
    (\x. pastecart (f x) (vec 0:real^P) + pastecart (vec 0:real^N) (g x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:real^M->real^N`; `\a:real^N. pastecart a (vec 0:real^P)`]
     SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV);
    MP_TAC(ISPECL
     [`g:real^M->real^P`; `\b:real^P. pastecart (vec 0:real^N) b`]
     SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear; PASTECART_ADD; VECTOR_ADD_LID; GSYM PASTECART_CMUL;
              VECTOR_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* B. Parametric integrals; composition with functions of the coordinates.   *)
(* ------------------------------------------------------------------------- *)

(* The integral over the first factor of a smooth function of compact        *)
(* support on a product is smooth in the second factor.                      *)
let SMOOTH_ON_INTEGRAL_PASTECART = prove
 (`!f:real^(M,P)finite_sum->real^E.
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)})
     ==> smooth_on (:real^P)
           (\p. integral (:real^M) (\y. f(pastecart y p)))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!z. ~((f:real^(M,P)finite_sum->real^E) z = vec 0)
                    ==> norm z <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  X_CHOOSE_THEN `g:real^M->complex` STRIP_ASSUME_TAC
   (INST_TYPE [`:M`,`:N`]
     EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
  ABBREV_TAC `w = \y:real^M. norm((g:real^M->complex)(inv(B) % y))` THEN
  SUBGOAL_THEN
   `(!y:real^M. norm y <= B ==> (w:real^M->real) y = &1) /\
    (!y:real^M. &2 * B <= norm y ==> (w:real^M->real) y = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[] THEN CONJ_TAC THEN
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THENL
     [SUBGOAL_THEN `(g:real^M->complex)(inv B % y) = Cx(&1)`
       (fun th -> REWRITE_TAC[th; COMPLEX_NORM_CX; REAL_ABS_NUM]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (B:real) ==> abs B = B`] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
      SUBGOAL_THEN `(g:real^M->complex)(inv B % y) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_NORM_CX; REAL_ABS_NUM]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (B:real) ==> abs B = B`] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:real^M->real`; `\x:real^M. x`;
                 `f:real^(M,P)finite_sum->real^E`]
        CONT_DIFF_INTEGRAL_SMUL_COMP_LEBESGUE) THEN
  ASM_REWRITE_TAC[CONTINUOUS_ON_ID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
      SUBGOAL_THEN `(\y:real^M. (g:real^M->complex)(inv B % y)) =
                    g o (\y. inv B % y)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^M)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC ARL_SMOOTH_CONT THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[COMPACT_CLOSURE; BOUNDED_POS; IN_ELIM_THM] THEN
      EXISTS_TAC `&2 * B` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:real^M` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:real^P` THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^M` THEN
  ASM_CASES_TAC
   `(f:real^(M,P)finite_sum->real^E)(pastecart (y:real^M) (p:real^P)) =
    vec 0` THEN
  ASM_REWRITE_TAC[VECTOR_MUL_RZERO] THEN
  SUBGOAL_THEN `(w:real^M->real) y = &1`
   (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPEC `pastecart (y:real^M) (p:real^P)` NORM_FSTCART) THEN
  REWRITE_TAC[FSTCART_PASTECART] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (y:real^M) (p:real^P)` o
    check (fun th -> is_forall(concl th) &&
       can (find_term (fun t -> t = `vec 0:real^E`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Composition of a smooth function of two variables with functions of the   *)
(* single coordinates whose derivatives are smooth functions of their        *)
(* values (such as log on the positive axis, whose derivative is exp(--log)).*)
let SMOOTH_ON_COMPOSE_COORDINATES_2 = prove
 (`!(hh:real^2->real^N) (lg1:real->real) (lg2:real->real)
    (ex1:real->real) (ex2:real->real) (t1:real->bool) (t2:real->bool).
     open {a:real^2 | a$1 IN t1 /\ a$2 IN t2} /\
     (!y. y IN t1 ==> (lg1 has_real_derivative ex1(lg1 y)) (atreal y)) /\
     (!y. y IN t2 ==> (lg2 has_real_derivative ex2(lg2 y)) (atreal y)) /\
     smooth_on (:real^2) (\x:real^2. lift(ex1(x$1))) /\
     smooth_on (:real^2) (\x:real^2. lift(ex2(x$2))) /\
     smooth_on (:real^2) hh
     ==> smooth_on {a:real^2 | a$1 IN t1 /\ a$2 IN t2}
                   (\a. hh(vector[lg1(a$1); lg2(a$2)]:real^2))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `s = {a:real^2 | a$1 IN (t1:real->bool) /\ a$2 IN (t2:real->bool)}` THEN
  SUBGOAL_THEN
   `!a:real^2. a IN s ==> a$1 IN (t1:real->bool) /\ a$2 IN (t2:real->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:real^2. a IN s
      ==> ((\a:real^2. vector[(lg1:real->real)(a$1);
                              (lg2:real->real)(a$2)]:real^2)
           has_derivative
           (\v:real^2. vector[(ex1:real->real)(lg1(a$1)) * v$1;
                              (ex2:real->real)(lg2(a$2)) * v$2]:real^2))
          (at a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LIFT_COMPONENT_COMPOSE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h:real^2->real^N. smooth_on (:real^2) h
                     ==> !x. h differentiable (at x)`
  ASSUME_TAC THENL
   [MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC
   `\q:real^2->real^N.
      ?h. smooth_on (:real^2) h /\
          !a:real^2. a IN s
               ==> q a = h(vector[(lg1:real->real)(a$1);
                                  (lg2:real->real)(a$2)]:real^2)` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `hh:real^2->real^N` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:real^2->real^N` THEN
    DISCH_THEN(X_CHOOSE_THEN `h:real^2->real^N` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC DIFFERENTIABLE_ON_EQ THEN
    EXISTS_TAC
     `(h:real^2->real^N) o
      (\a:real^2. vector[(lg1:real->real)(a$1);
                         (lg2:real->real)(a$2)]:real^2)` THEN
    ASM_SIMP_TAC[o_THM; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
    X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN CONJ_TAC THENL
     [REWRITE_TAC[differentiable] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`q:real^2->real^N`; `i:num`] THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `h:real^2->real^N` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    ABBREV_TAC
     `hw = \x:real^2. (if i = 1 then (ex1:real->real)(x$1)
                       else (ex2:real->real)(x$2)) %
                      higher_partial [i] (h:real^2->real^N) x` THEN
    EXISTS_TAC
     `\a:real^2. (hw:real^2->real^N)
        (vector[(lg1:real->real)(a$1); (lg2:real->real)(a$2)]:real^2)` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `hw:real^2->real^N` THEN REWRITE_TAC[] THEN
      EXPAND_TAC "hw" THEN
      SUBGOAL_THEN
       `smooth_on (:real^2)
          (\x:real^2. lift(if i = 1 then (ex1:real->real)(x$1)
                           else (ex2:real->real)(x$2)))`
      ASSUME_TAC THENL
       [ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\x:real^2. lift(if i = 1 then (ex1:real->real)(x$1)
                         else (ex2:real->real)(x$2))`;
        `higher_partial [i] (h:real^2->real^N)`]
       SMOOTH_ON_DROP_MUL_UNIV) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
      ASM_REWRITE_TAC[ALL; DIMINDEX_2];
      ALL_TAC] THEN
    X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `frechet_derivative (q:real^2->real^N) (at a) =
      frechet_derivative (h:real^2->real^N)
        (at (vector[(lg1:real->real)(a$1);
                    (lg2:real->real)(a$2)]:real^2)) o
      (\v:real^2. vector[(ex1:real->real)(lg1(a$1)) * v$1;
                         (ex2:real->real)(lg2(a$2)) * v$2]:real^2)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`(h:real^2->real^N) o
         (\a:real^2. vector[(lg1:real->real)(a$1);
                            (lg2:real->real)(a$2)]:real^2)`;
        `s:real^2->bool`] THEN
      ASM_SIMP_TAC[o_THM] THEN
      MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN EXPAND_TAC "hw" THEN
    REWRITE_TAC[higher_partial; VECTOR_2] THEN
    SUBGOAL_THEN
     `linear(frechet_derivative (h:real^2->real^N)
        (at (vector[(lg1:real->real)((a:real^2)$1);
                    (lg2:real->real)(a$2)]:real^2)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_CMUL th)]) THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `1 <= i /\ i <= 2 ==> i = 1 \/ i = 2`)) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC]);;

let SMOOTH_ON_COMPOSE_LOG_LOG = prove
 (`!hh:real^2->real^N.
     smooth_on (:real^2) hh
     ==> smooth_on {a:real^2 | &0 < a$1 /\ &0 < a$2}
                   (\a. hh(vector[log(a$1); log(a$2)]:real^2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`hh:real^2->real^N`; `log`; `log`; `\x:real. exp(--x)`;
    `\x:real. exp(--x)`; `{y:real | &0 < y}`; `{y:real | &0 < y}`]
   SMOOTH_ON_COMPOSE_COORDINATES_2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{a:real^2 | &0 < a$1 /\ &0 < a$2} =
      {a | a$1 > &0} INTER {a | a$2 > &0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt];
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG] THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG] THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG];
    SMOOTH_ON_LIFT_UNIV_TAC;
    SMOOTH_ON_LIFT_UNIV_TAC]);;

let SMOOTH_ON_COMPOSE_LOG_ID = prove
 (`!hh:real^2->real^N.
     smooth_on (:real^2) hh
     ==> smooth_on {a:real^2 | &0 < a$1}
                   (\a. hh(vector[log(a$1); a$2]:real^2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`hh:real^2->real^N`; `log`; `\y:real. y`; `\x:real. exp(--x)`;
    `\x:real. &1`; `{y:real | &0 < y}`; `(:real)`]
   SMOOTH_ON_COMPOSE_COORDINATES_2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG] THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG];
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
    SMOOTH_ON_LIFT_UNIV_TAC;
    SMOOTH_ON_LIFT_UNIV_TAC]);;

(* ------------------------------------------------------------------------- *)
(* C. Integrals over half lines.                                             *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_HALFLINE_EQ_INTERVAL = prove
 (`!(c:real^1->real^N) (tt:real) (R:real).
     (!t. R <= drop t ==> c t = vec 0) /\ tt <= R
     ==> integral {t | tt < drop t} c = integral (interval[lift tt,lift R]) c`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{lift tt}` THEN
  REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_UNIV; IN_SING; IN_INTERVAL_1;
              IN_ELIM_THM; LIFT_DROP; GSYM DROP_EQ] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(tt <= drop(t:real^1) /\ drop t <= R <=> tt < drop t /\ drop t <= R)`
  SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `tt < drop(t:real^1)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `drop(t:real^1) <= R` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(c:real^1->real^N) t = vec 0` (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let INTEGRAL_HALFLINE_VECTOR_DERIVATIVE = prove
 (`!(ff:real^1->real^N) (f:real^1->real^N) (tt:real) (R:real).
     (!t. (ff has_vector_derivative f t) (at t)) /\
     (!t. R <= drop t ==> ff t = vec 0 /\ f t = vec 0)
     ==> integral {t | tt < drop t} f = --(ff(lift tt))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!t:real^1. R <= drop t ==> (ff:real^1->real^N) t = vec 0) /\
    (!t:real^1. R <= drop t ==> (f:real^1->real^N) t = vec 0)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `R <= tt` THENL
   [SUBGOAL_THEN `(ff:real^1->real^N)(lift tt) = vec 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[LIFT_DROP]; ALL_TAC] THEN
    REWRITE_TAC[VECTOR_NEG_0] THEN MATCH_MP_TAC INTEGRAL_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^1->real^N`; `tt:real`; `R:real`]
    INTEGRAL_HALFLINE_EQ_INTERVAL) THEN
  ASM_SIMP_TAC[REAL_ARITH `~(R <= tt) ==> tt <= R`] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`ff:real^1->real^N`; `f:real^1->real^N`; `lift tt`; `lift R`]
    FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_SIMP_TAC[LIFT_DROP; HAS_VECTOR_DERIVATIVE_AT_WITHIN;
               REAL_ARITH `~(R <= tt) ==> tt <= R`; REAL_LE_REFL] THEN
  REWRITE_TAC[VECTOR_SUB_LZERO]);;

(* A continuous function of bounded support on the line whose integrals over *)
(* the half lines beyond T0 all vanish is zero beyond T0.                    *)
let CONTINUOUS_EQ_0_OF_TAIL_INTEGRALS_EQ_0 = prove
 (`!(c:real^1->complex) (t0:real).
     c continuous_on (:real^1) /\
     (?b. !t. b <= abs(drop t) ==> c t = Cx(&0)) /\
     (!tt. t0 <= tt ==> integral {t | tt < drop t} c = Cx(&0))
     ==> !t. t0 <= drop t ==> c t = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:real`) (LABEL_TAC "tail"))) THEN
  ABBREV_TAC `R = max b t0 + &1` THEN
  SUBGOAL_THEN `t0 < R /\ b <= R` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. R <= drop t ==> (c:real^1->complex) t = Cx(&0)`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!tt. t0 <= tt /\ tt <= R
        ==> integral (interval[lift tt,lift R]) (c:real^1->complex) = Cx(&0)`
  (LABEL_TAC "upper") THENL
   [X_GEN_TAC `tt:real` THEN STRIP_TAC THEN
    REMOVE_THEN "tail" (MP_TAC o SPEC `tt:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INTEGRAL_HALFLINE_EQ_INTERVAL THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!tt. t0 <= tt /\ tt <= R
        ==> integral (interval[lift t0,lift tt]) (c:real^1->complex) = Cx(&0)`
  (LABEL_TAC "lower") THENL
   [X_GEN_TAC `tt:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:real^1->complex`; `lift t0`; `lift R`; `lift tt`]
      INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[LIFT_DROP; REAL_LT_IMP_LE; REAL_LE_REFL] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      SIMP_TAC[COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  ASM_CASES_TAC `R <= drop(t:real^1)` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(ISPECL
   [`\u:real^1. integral (interval[lift t0,u]) (c:real^1->complex)`;
    `lift t0`; `lift R`; `t:real^1`]
   VECTOR_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:real^1->complex`; `lift t0`; `lift R`]
      INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\u:real^1. (vec 0:complex)`; `&1`] THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; REAL_LT_01; IN_INTERVAL_1;
                LIFT_DROP] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC SYM_CONV THEN
    REMOVE_THEN "lower" (MP_TAC o SPEC `drop(u:real^1)`) THEN
    ASM_REWRITE_TAC[LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* D. Compact sets and supports.                                             *)
(* ------------------------------------------------------------------------- *)

let COMPACT_QUADRANT_BOUNDS = prove
 (`!k:real^2->bool.
     compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2)
     ==> ?e R. &0 < e /\
               !x. x IN k ==> e <= x$1 /\ x$1 <= R /\ e <= x$2 /\ x$2 <= R`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k:real^2->bool = {}` THENL
   [MAP_EVERY EXISTS_TAC [`&1`; `&1`] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^2. x$1`; `k:real^2->bool`]
    CONTINUOUS_ATTAINS_INF) THEN
  MP_TAC(ISPECL [`\x:real^2. x$2`; `k:real^2->bool`]
    CONTINUOUS_ATTAINS_INF) THEN
  ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; LINEAR_LIFT_COMPONENT] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:real^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:real^2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`min ((y1:real^2)$1) ((y2:real^2)$2)`; `B:real`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MIN]; ALL_TAC] THEN
  X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`x:real^2`; `1`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPECL [`x:real^2`; `2`] COMPONENT_LE_NORM) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real^2`)) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let COMPACT_SUPPORT_NORM_BOUND = prove
 (`!(G:real^M->complex).
     (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
     ==> ?B. &0 < B /\ !z. B <= norm z ==> G z = Cx(&0)`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^M->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B + &1` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real^M`) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* E. U(2) is the unit scalars times the matrices of the form of SU(2).      *)
(* ------------------------------------------------------------------------- *)

(* class of bi-U(2)-invariant test functions.                              *)

let COMPLEX_ROW_ISOMETRY_SCALAR_SU2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     complex_row_isometry (ring_mat2 a b c d)
     ==> ?(z:complex) (a':complex) (b':complex).
           norm z = &1 /\ norm a' pow 2 + norm b' pow 2 = &1 /\
           a = z * a' /\ b = z * b' /\ c = z * --cnj b' /\ d = z * cnj a'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ROWS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nd")
   (CONJUNCTS_THEN2 (LABEL_TAC "n1")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "rel")))) THEN
  ABBREV_TAC `z = csqrt(a * d - b * c)` THEN
  SUBGOAL_THEN `(z:complex) pow 2 = a * d - b * c` (LABEL_TAC "z2") THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[CSQRT]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(z:complex) = &1` (LABEL_TAC "nz") THENL
   [MP_TAC(SPECL [`2`; `norm(z:complex)`; `&1`] REAL_POW_EQ) THEN
    ASM_REWRITE_TAC[ARITH_EQ; NORM_POS_LE; REAL_POS; REAL_POW_ONE;
                    GSYM COMPLEX_NORM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) * cnj z = Cx(&1)` (LABEL_TAC "zz") THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; COMPLEX_POW_ONE]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`z:complex`; `a * cnj z`; `b * cnj z`] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; REAL_MUL_RID;
                  CNJ_MUL; CNJ_CNJ] THEN
  USE_THEN "rel" (fun th ->
    MP_TAC th THEN
    MP_TAC(REWRITE_RULE[CNJ_ADD; CNJ_MUL; CNJ_CNJ; CNJ_CX]
            (AP_TERM `cnj` (CONJUNCT2(CONJUNCT2 th))))) THEN
  USE_THEN "z2" MP_TAC THEN USE_THEN "zz" MP_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Part II. The twisted split transform.                                     *)
(*                                                                           *)
(* F. Invariance under U(2), the twisted average, the class.                 *)
(* ------------------------------------------------------------------------- *)

let CR_U2_IMP_SU2_BI_INVARIANT = prove
 (`!(ph:complex^2^2->complex).
     cbd_real_u2_bi_invariant ph ==> su2_bi_invariant ph`,
  GEN_TAC THEN REWRITE_TAC[cbd_real_u2_bi_invariant; su2_bi_invariant] THEN
  DISCH_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  SUBGOAL_THEN
   `!(a:complex) (b:complex).
       norm a pow 2 + norm b pow 2 = &1
       ==> norm(a * cnj a - b * --cnj b) = &1 /\
           !(x:complex) (y:complex).
                 norm(x * a + y * --cnj b) pow 2 +
                 norm(x * b + y * cnj a) pow 2 =
                 norm x pow 2 + norm y pow 2`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_RING `a * cnj a - b * --cnj b = a * cnj a + b * cnj b`;
                COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_ADD] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[COMPLEX_ADD_SYM] THEN
    REWRITE_TAC[COMPLEX_ROW_ISOMETRY_POLY] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN REAL_ARITH_TAC]);;

(* A bi-U(2)-invariant function is invariant under unit scalars.             *)
let CR_U2_BI_INVARIANT_SCALAR = prove
 (`!(ph:complex^2^2->complex) (w:complex) (p:complex) (q:complex)
    (r:complex) (s:complex).
     cbd_real_u2_bi_invariant ph /\ norm w = &1
     ==> ph(ring_mat2 (w * p) (w * q) (w * r) (w * s)) =
         ph(ring_mat2 p q r s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (w:complex) (Cx(&0)) (Cx(&0)) w`;
    `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
    `ring_mat2 (p:complex) q r s`] o
   REWRITE_RULE[cbd_real_u2_bi_invariant]) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_ROW_ISOMETRY_MAT2;
              COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
              COMPLEX_ADD_RID; COMPLEX_ADD_LID; COMPLEX_MUL_RID;
              COMPLEX_MUL_LID; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID]);;

(* A bi-U(2)-invariant function is invariant under diag(w,1), |w| = 1.       *)
let CR_U2_BI_INVARIANT_DIAG_LEFT = prove
 (`!(ph:complex^2^2->complex) (w:complex) (p:complex) (q:complex)
    (r:complex) (s:complex).
     cbd_real_u2_bi_invariant ph /\ norm w = &1
     ==> ph(ring_mat2 (w * p) (w * q) r s) = ph(ring_mat2 p q r s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (w:complex) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
    `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
    `ring_mat2 (p:complex) q r s`] o
   REWRITE_RULE[cbd_real_u2_bi_invariant]) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_ROW_ISOMETRY_MAT2;
              COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
              COMPLEX_ADD_RID; COMPLEX_ADD_LID; COMPLEX_MUL_RID;
              COMPLEX_MUL_LID; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID]);;

let CR_U2_BI_INVARIANT_LEFT = prove
 (`!(ph:complex^2^2->complex) (k:complex^2^2) (x:complex^2^2).
     cbd_real_u2_bi_invariant ph /\ complex_row_isometry k
     ==> ph(ring_matrix_mul complex_ring k x) = ph x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:complex^2^2`; `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
    `x:complex^2^2`] o REWRITE_RULE[cbd_real_u2_bi_invariant]) THEN
  ASM_REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_MUL_RID;
                  COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID;
                  COMPLEX_SUB_RZERO; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SPEC_TAC(`ring_matrix_mul complex_ring (k:complex^2^2) (x:complex^2^2)`,
           `y:complex^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let CR_SU2_AVERAGE_U2 = prove
 (`!(ph:complex^2^2->complex) (x:complex^2^2).
     cbd_real_u2_bi_invariant ph
     ==> su2_average
           (\k:complex^2^2.
              ph(ring_matrix_mul complex_ring
                   (ring_matrix_mul complex_ring
                      (ring_matrix_inv complex_ring k) x)
                   (ring_matrix_map cnj k))) = ph x`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `p:complex`; `q:complex`;
                 `r:complex`; `s:complex`]
         SU2_AVERAGE_TWISTED_BI_INVARIANT) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN
  SUBGOAL_THEN `!x:real. norm(inv(cexp(Cx x * ii)) pow 2) = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_INV; NORM_CEXP; RE_MUL_CX;
                RE_II; REAL_MUL_RZERO; REAL_EXP_0; REAL_INV_1; REAL_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CR_U2_BI_INVARIANT_SCALAR] THEN
  REWRITE_TAC[INTEGRABLE_CONST; INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SUBGOAL_THEN `&1 / (&2 * pi) * (&2 * pi - &0) = &1` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON = prove
 (`!f:complex^2^2->complex.
     smooth_compact_gl2c f
     ==> (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                 (complex(x$5,x$6)) (complex(x$7,x$8))))
         continuous_on (:real^8)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on] o
    CONJUNCT1) THEN
  REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[]);;

let CR_SMOOTH_COMPACT_GL2C_LINEAR = prove
 (`!(ph:complex^2^2->complex) (ps:complex^2^2->complex)
    (a:complex) (b:complex).
     smooth_compact_gl2c ph /\ smooth_compact_gl2c ps
     ==> smooth_compact_gl2c (\x. a * ph x + b * ps x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (fun th ->
    ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP SMOOTH_COMPACT_GL2C_UNIV th)))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [smooth_compact_gl2c])) THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `k1:real^8->bool` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `k2:real^8->bool` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_ON_ADD THEN
    REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(k1:real^8->bool) UNION k2` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[COMPACT_UNION];
      REWRITE_TAC[IN_UNION] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]]]);;

let CR_SU2_BI_INVARIANT_LINEAR = prove
 (`!(ph:complex^2^2->complex) (ps:complex^2^2->complex)
    (a:complex) (b:complex).
     su2_bi_invariant ph /\ su2_bi_invariant ps
     ==> su2_bi_invariant (\x. a * ph x + b * ps x)`,
  REWRITE_TAC[su2_bi_invariant] THEN SIMP_TAC[]);;

let CR_U2_BI_INVARIANT_LINEAR_COMBINATION = prove
 (`!(ph:complex^2^2->complex) (ps:complex^2^2->complex)
    (a:complex) (b:complex).
     cbd_real_u2_bi_invariant ph /\ cbd_real_u2_bi_invariant ps
     ==> cbd_real_u2_bi_invariant (\x. a * ph x + b * ps x)`,
  REWRITE_TAC[cbd_real_u2_bi_invariant] THEN SIMP_TAC[]);;

let CR_INV_FROB_SQ_COORDS = prove
 (`!x:real^8.
     inv_frob_sq(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                           (complex(x$5,x$6)) (complex(x$7,x$8))) =
     norm x pow 2`,
  GEN_TAC THEN
  REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT; COMPLEX_SQNORM; RE; IM] THEN
  REWRITE_TAC[NORM_POW_2; dot; DIMINDEX_8_LOCAL] THEN
  REWRITE_TAC[NUMSEG_CONV `1..8`] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN REAL_ARITH_TAC);;

(* Invariance of the Frobenius norm and of |det| under U(2).                 *)
let CR_INV_FROB_SQ_U2 = prove
 (`!(k:complex^2^2) (g:complex^2^2).
     complex_row_isometry k
     ==> inv_frob_sq(ring_matrix_mul complex_ring k g) = inv_frob_sq g /\
         inv_frob_sq(ring_matrix_mul complex_ring g k) = inv_frob_sq g`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:complex`; `b:complex`; `c:complex`; `d:complex`;
    `p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ROWS) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(AP_TERM `cnj` (CONJUNCT2(CONJUNCT2 th)))) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; inv_frob_sq;
              RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_POW; COMPLEX_NORM_POW_2;
              CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CNJ; CNJ_SUB; CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

let CR_NORM_DET_U2 = prove
 (`!(k:complex^2^2) (g:complex^2^2).
     complex_row_isometry k
     ==> norm(ring_matrix_det complex_ring
                (ring_matrix_mul complex_ring k g)) =
         norm(ring_matrix_det complex_ring g) /\
         norm(ring_matrix_det complex_ring
                (ring_matrix_mul complex_ring g k)) =
         norm(ring_matrix_det complex_ring g)`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:complex`; `b:complex`; `c:complex`; `d:complex`;
    `p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[COMPLEX_RING
   `(a * p + b * r) * (c * q + d * s) - (a * q + b * s) * (c * p + d * r) =
    (a * d - b * c) * (p * s - q * r):complex`;
   COMPLEX_RING
   `(p * a + q * c) * (r * b + s * d) - (p * b + q * d) * (r * a + s * c) =
    (a * d - b * c) * (p * s - q * r):complex`] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID; REAL_MUL_RID]);;

let CR_FROB_GE_DET = prove
 (`!(p:complex) (q:complex) (r:complex) (s:complex).
     &2 * norm(p * s - q * r) <= inv_frob_sq(ring_mat2 p q r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * (norm(p:complex) * norm(s:complex) +
                    norm(q:complex) * norm(r:complex))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; CONV_TAC NORM_ARITH];
    MP_TAC(SPEC `norm(p:complex) - norm(s:complex)` REAL_LE_SQUARE) THEN
    MP_TAC(SPEC `norm(q:complex) - norm(r:complex)` REAL_LE_SQUARE) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* G. The transform as an integral over the upper triangular slice.          *)
(* ------------------------------------------------------------------------- *)

(* Three local lemmas of RT2_K5_V_SPLIT_HALF (archcasimirmatch.ml), restated *)
(* with their proofs: integrability over the central circle, integrability   *)
(* of the upper triangular slice, and the twisted split transform as the     *)
(* integral of the mean over the central circle.                             *)
let CR_CENTRAL_CIRCLE_INTEGRABLE = prove
 (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex) (s:complex).
     (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8))))
     continuous_on (:real^8)
     ==> (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 * s)))
         integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN
  MP_TAC ROT8_EXISTS THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:complex->real^8->real^8` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w:complex. (f:complex^2^2->complex)
       (ring_mat2 (w * p) (w * q) (w * r) (w * s)) =
     (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8))))
     ((rr:complex->real^8->real^8) w
        (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s]))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL
   [`\ps:real^1. (rr:complex->real^8->real^8)
                   (inv(cexp(Cx(drop ps) * ii)) pow 2)
                   (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s])`;
    `\x:real^8. (f:complex^2^2->complex)
                  (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8)))`;
    `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
      `\w:complex. (rr:complex->real^8->real^8) w
                     (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im
                         s])`;
      `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
    ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; ZC_UNIT_CONTINUOUS];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]]);;

let CR_UPPER_SLICE_INTEGRABLE = prove
 (`!(psi:complex^2^2->complex) (s1:real) (s2:real).
     smooth_compact_gl2c psi
     ==> (\v:complex. psi(ring_mat2 (Cx s1) v (Cx(&0)) (Cx s2)))
         integrable_on (:complex)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x:real^8. (psi:complex^2^2->complex)
       (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                  (complex(x$5,x$6)) (complex(x$7,x$8)))`;
    `vector[s1;&0;&0;&0;&0;&0;s2;&0]:real^8`;
    `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`]
   SMOOTH_COMPACT_SLICE_INTEGRABLE)) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; SLICE_J8_PROPS] THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_8_LOCAL; REAL_ADD_LID;
              REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM CX_DEF; GSYM RE_DEF; GSYM IM_DEF; COMPLEX]);;

let CR_TWISTED_SPLIT_CENTRAL_SLICE = prove
 (`!(f:complex^2^2->complex) (a1:real) (a2:real).
     su2_bi_invariant f /\
     (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8))))
     continuous_on (:real^8) /\
     &0 < a1 /\ &0 < a2
     ==> twisted_split_transform f a1 a2 =
         integral (:complex)
           (\v:complex. Cx(&1 / (&2 * pi)) *
              integral (interval[lift(&0),lift(&2 * pi)])
                (\ps. f(ring_mat2
                          (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt a1))
                          (inv(cexp(Cx(drop ps) * ii)) pow 2 * v)
                          (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
                          (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt
                              a2)))))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[twisted_split_transform] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:complex` THEN
  MATCH_MP_TAC SU2_AVERAGE_TWISTED_BI_INVARIANT THEN
  ASM_SIMP_TAC[CR_CENTRAL_CIRCLE_INTEGRABLE]);;

(* For an SU(2)-bi-invariant test function the twisted split transform is    *)
(* the integral over the upper triangular slice of a test function (the mean *)
(* over the central circle).                                                 *)
let CR_TWISTED_SPLIT_CENTRAL = prove
 (`!ph:complex^2^2->complex.
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> ?ph0:complex^2^2->complex.
           smooth_compact_gl2c ph0 /\
           !(a1:real) (a2:real).
              &0 < a1 /\ &0 < a2
              ==> twisted_split_transform ph a1 a2 =
                  integral (:complex)
                    (\v. ph0(ring_mat2 (Cx(sqrt a1)) v (Cx(&0))
                                       (Cx(sqrt a2))))`,
  GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `\g:complex^2^2.
       Cx(&1 / (&2 * pi)) *
       integral (interval[lift(&0),lift(&2 * pi)])
         (\ps. (ph:complex^2^2->complex)
                 (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$2)))` THEN
  ASM_SIMP_TAC[SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  MATCH_MP_TAC CR_TWISTED_SPLIT_CENTRAL_SLICE THEN
  ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON]);;

(* ------------------------------------------------------------------------- *)
(* H. Regularity.                                                            *)
(* ------------------------------------------------------------------------- *)

let CR_OPEN_QUADRANT = prove
 (`open {a:real^2 | &0 < a$1 /\ &0 < a$2}`,
  SUBGOAL_THEN
   `{a:real^2 | &0 < a$1 /\ &0 < a$2} =
    {a | a$1 > &0} INTER {a | a$2 > &0}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt];
    SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]]);;

let CR_OPEN_HALFPLANE = prove
 (`open {x:real^2 | &0 < x$1}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

let CR_EXP_HALF_LOG = prove
 (`!t:real. &0 < t ==> exp(log t / &2) = sqrt t`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_UNIQUE THEN
  REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_EXP_N] THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 * l / &2 = l`; EXP_LOG]);;

(* The upper triangular slice of a test function on GL2(C), as a function of *)
(* the off-diagonal entry and the two diagonal entries, is smooth with       *)
(* compact support.                                                          *)
let CR_UPPER_SLICE_SMOOTH_PASTECART = prove
 (`!ps0:complex^2^2->complex.
     smooth_compact_gl2c ps0
     ==> smooth_on (:real^(2,2)finite_sum)
           (\z. ps0(ring_mat2 (Cx((sndcart z)$1)) (fstcart z) (Cx(&0))
                              (Cx((sndcart z)$2)))) /\
         compact(closure
           {z:real^(2,2)finite_sum |
              ~(ps0(ring_mat2 (Cx((sndcart z)$1)) (fstcart z) (Cx(&0))
                              (Cx((sndcart z)$2))) = Cx(&0))})`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  SUBGOAL_THEN
   `linear(\z:real^(2,2)finite_sum.
       vector[(sndcart z)$1; &0; (fstcart z)$1; (fstcart z)$2; &0; &0;
              (sndcart z)$2; &0]:real^8) /\
    (!(x:real^(2,2)finite_sum) (y:real^(2,2)finite_sum).
       (vector[(sndcart x)$1; &0; (fstcart x)$1; (fstcart x)$2; &0; &0;
               (sndcart x)$2; &0]:real^8) =
       vector[(sndcart y)$1; &0; (fstcart y)$1; (fstcart y)$2; &0; &0;
              (sndcart y)$2; &0]
       ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL] THEN
      REAL_ARITH_TAC;
      REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [PASTECART_EQ] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
                  DIMINDEX_2; FORALL_2] THEN
      CONV_TAC TAUT];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\z:real^(2,2)finite_sum.
       vector[(sndcart z)$1; &0; (fstcart z)$1; (fstcart z)$2; &0; &0;
              (sndcart z)$2; &0]:real^8`
   LINEAR_INJECTIVE_BOUNDED_BELOW_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^8. (ps0:complex^2^2->complex)
         (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                    (complex(x$5,x$6)) (complex(x$7,x$8)))`;
      `\z:real^(2,2)finite_sum.
         vector[(sndcart z)$1; &0; (fstcart z)$1; (fstcart z)$2; &0; &0;
                (sndcart z)$2; &0]:real^8`;
      `vec 0:real^8`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID; VECTOR_8_LOCAL] THEN
    REWRITE_TAC[GSYM CX_DEF; GSYM RE_DEF; GSYM IM_DEF; COMPLEX];
    REWRITE_TAC[COMPACT_CLOSURE; BOUNDED_POS; IN_ELIM_THM] THEN
    EXISTS_TAC `B / c:real` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
    X_GEN_TAC `z:real^(2,2)finite_sum` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(vector[(sndcart z)$1; &0; (fstcart z)$1; (fstcart z)$2; &0; &0;
                  (sndcart (z:real^(2,2)finite_sum))$2; &0]:real^8)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_8_LOCAL] THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM CX_DEF; GSYM RE_DEF; GSYM IM_DEF; COMPLEX]]);;

let CR_UPPER_SLICE_INTEGRAL_SMOOTH = prove
 (`!ps0:complex^2^2->complex.
     smooth_compact_gl2c ps0
     ==> smooth_on (:real^2)
           (\p:real^2. integral (:complex)
              (\v. ps0(ring_mat2 (Cx(p$1)) v (Cx(&0)) (Cx(p$2)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_UPPER_SLICE_SMOOTH_PASTECART) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_ON_INTEGRAL_PASTECART) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; COMPLEX_VEC_0]);;

(* A compact subset of the open quadrant that contains the squares of the    *)
(* diagonal entries of every upper triangular matrix in the support.         *)
let CR_UPPER_SLICE_SUPPORT = prove
 (`!ps0:complex^2^2->complex.
     smooth_compact_gl2c ps0
     ==> ?k:real^2->bool.
           compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2) /\
           !(s1:real) (s2:real) (v:complex).
              ~(ps0(ring_mat2 (Cx s1) v (Cx(&0)) (Cx s2)) = Cx(&0))
              ==> vector[s1 pow 2; s2 pow 2] IN k`,
  GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `k8:real^8->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "van"))))) THEN
  EXISTS_TAC
   `IMAGE (\x:real^8. vector[x$1 pow 2; x$7 pow 2]:real^2)
          (k8 INTER {x:real^8 | x$2 = &0 /\ x$5 = &0 /\ x$6 = &0 /\
                                x$8 = &0})` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC ARL_SMOOTH_CONT THEN
      MATCH_MP_TAC SMOOTH_ON_VECTOR_2_UNIV THEN CONJ_TAC THEN
      SMOOTH_ON_LIFT_UNIV_TAC;
      MATCH_MP_TAC COMPACT_INTER_CLOSED THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `{x:real^8 | x$2 = &0 /\ x$5 = &0 /\ x$6 = &0 /\ x$8 = &0} =
        {x | x$2 = &0} INTER {x | x$5 = &0} INTER {x | x$6 = &0} INTER
        {x | x$8 = &0}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM];
        SIMP_TAC[CLOSED_INTER; CLOSED_STANDARD_HYPERPLANE]]];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_INTER; IN_ELIM_THM; VECTOR_2] THEN
    X_GEN_TAC `y:real^8` THEN STRIP_TAC THEN
    REMOVE_THEN "det" (MP_TAC o SPEC `y:real^8`) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[GSYM CX_DEF; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
                GSYM CX_MUL; CX_INJ; REAL_ENTIRE; DE_MORGAN_THM;
                REAL_LT_POW_2];
    MAP_EVERY X_GEN_TAC [`s1:real`; `s2:real`; `v:complex`] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `vector[s1; &0; Re v; Im v; &0; &0; s2; &0]:real^8` THEN
    REWRITE_TAC[VECTOR_8_LOCAL; IN_INTER; IN_ELIM_THM] THEN
    REMOVE_THEN "van" (MP_TAC o SPEC
     `vector[s1; &0; Re v; Im v; &0; &0; s2; &0]:real^8`) THEN
    REWRITE_TAC[VECTOR_8_LOCAL; GSYM CX_DEF; COMPLEX] THEN
    ASM_REWRITE_TAC[]]);;

let CR_TWISTED_SPLIT_REGULAR = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> smooth_on (:real^2)
           (\x:real^2. twisted_split_transform ph (x$1) (x$2)) /\
         (?k:real^2->bool.
             compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2) /\
             (!x. ~(x IN k)
                  ==> twisted_split_transform ph (x$1) (x$2) = Cx(&0))) /\
         (!a1 a2:real. twisted_split_transform ph a2 a1 =
                       twisted_split_transform ph a1 a2)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_TWISTED_SPLIT_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph0:complex^2^2->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tst"))) THEN
  MP_TAC(SPEC `ph0:complex^2^2->complex` CR_UPPER_SLICE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mem")))) THEN
  SUBGOAL_THEN
   `!x:real^2. ~(x IN k)
       ==> twisted_split_transform (ph:complex^2^2->complex) (x$1) (x$2) =
           Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `&0 < (x:real^2)$1 /\ &0 < x$2` THENL
     [ALL_TAC; ASM_REWRITE_TAC[twisted_split_transform]] THEN
    ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC INTEGRAL_EQ_0 THEN
    REWRITE_TAC[IN_UNIV; COMPLEX_VEC_0] THEN X_GEN_TAC `v:complex` THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "mem" (MP_TAC o SPECL
     [`sqrt((x:real^2)$1)`; `sqrt((x:real^2)$2)`; `v:complex`]) THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `vector[(x:real^2)$1; x$2] = x` SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_UNIV_OF_COMPACT_SUPPORT_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`{a:real^2 | &0 < a$1 /\ &0 < a$2}`; `k:real^2->bool`] THEN
    ASM_REWRITE_TAC[CR_OPEN_QUADRANT; COMPLEX_VEC_0; SUBSET;
                    IN_ELIM_THM] THEN
    MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
    EXISTS_TAC
     `\a:real^2. integral (:complex)
        (\v. (ph0:complex^2^2->complex)
               (ring_mat2 (Cx(exp(log(a$1) / &2))) v (Cx(&0))
                          (Cx(exp(log(a$2) / &2)))))` THEN
    REWRITE_TAC[CR_OPEN_QUADRANT] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:real^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CR_EXP_HALF_LOG];
      ALL_TAC] THEN
    MP_TAC(ISPEC
     `\x:real^2. integral (:complex)
        (\v. (ph0:complex^2^2->complex)
               (ring_mat2 (Cx(exp(x$1 / &2))) v (Cx(&0))
                          (Cx(exp(x$2 / &2)))))`
     SMOOTH_ON_COMPOSE_LOG_LOG) THEN
    REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`\x:real^2. vector[exp(x$1 / &2); exp(x$2 / &2)]:real^2`;
      `\p:real^2. integral (:complex)
         (\v. (ph0:complex^2^2->complex)
                (ring_mat2 (Cx(p$1)) v (Cx(&0)) (Cx(p$2))))`]
     ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
    REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_VECTOR_2_UNIV THEN CONJ_TAC THEN
      REWRITE_TAC[real_div] THEN SMOOTH_ON_LIFT_UNIV_TAC;
      MATCH_MP_TAC CR_UPPER_SLICE_INTEGRAL_SMOOTH THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `k:real^2->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN
    REWRITE_TAC[twisted_split_transform] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [CONJ_SYM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:complex` THEN
    SUBGOAL_THEN
     `inv_frob_sq(ring_mat2 (Cx(sqrt a2)) (v:complex) (Cx(&0))
                            (Cx(sqrt a1))) =
      inv_frob_sq(ring_mat2 (Cx(sqrt a1)) v (Cx(&0)) (Cx(sqrt a2)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ph:complex^2^2->complex`; `Cx(sqrt a2)`; `v:complex`; `Cx(&0)`;
      `Cx(sqrt a1)`; `sqrt a1 * sqrt a2`] FIBRE_TWISTED_AVERAGE_PROFILE) THEN
    MP_TAC(ISPECL
     [`ph:complex^2^2->complex`; `Cx(sqrt a1)`; `v:complex`; `Cx(&0)`;
      `Cx(sqrt a2)`; `sqrt a1 * sqrt a2`] FIBRE_TWISTED_AVERAGE_PROFILE) THEN
    ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON; REAL_LT_MUL;
                 SQRT_POS_LT; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
                 GSYM CX_MUL; CX_INJ; REAL_MUL_SYM] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC]);;

let CR_TWISTED_SPLIT_BOX = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> ?e R. &0 < e /\
               !x:real^2. ~(e <= x$1 /\ x$1 <= R /\ e <= x$2 /\ x$2 <= R)
                          ==> twisted_split_transform ph (x$1) (x$2) =
                              Cx(&0)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CR_TWISTED_SPLIT_REGULAR) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `k:real^2->bool` COMPACT_QUADRANT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^2` THEN
  DISCH_TAC THEN ASM_MESON_TAC[]);;

let CR_TWISTED_SPLIT_SMOOTH = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> smooth_on (:real^2)
           (\x:real^2. twisted_split_transform ph (x$1) (x$2))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CR_TWISTED_SPLIT_REGULAR) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* ------------------------------------------------------------------------- *)
(* I. Linearity.                                                             *)
(* ------------------------------------------------------------------------- *)

let CR_TWISTED_SPLIT_LINEAR = prove
 (`!(ph:complex^2^2->complex) (ps:complex^2^2->complex)
    (a:complex) (b:complex) (a1:real) (a2:real).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ su2_bi_invariant ps
     ==> twisted_split_transform (\x. a * ph x + b * ps x) a1 a2 =
         a * twisted_split_transform ph a1 a2 +
         b * twisted_split_transform ps a1 a2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < a1 /\ &0 < a2` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[twisted_split_transform; COMPLEX_MUL_RZERO;
                    COMPLEX_ADD_LID]] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c (\x:complex^2^2. a * ph x + b * ps x) /\
    su2_bi_invariant (\x:complex^2^2. a * ph x + b * ps x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_LINEAR; CR_SU2_BI_INVARIANT_LINEAR];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON
    (ASSUME `smooth_compact_gl2c (ph:complex^2^2->complex)`)) THEN
  ASSUME_TAC(MATCH_MP CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON
    (ASSUME `smooth_compact_gl2c (ps:complex^2^2->complex)`)) THEN
  ASSUME_TAC(BETA_RULE(MATCH_MP CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON
    (ASSUME `smooth_compact_gl2c
       (\x:complex^2^2. a * (ph:complex^2^2->complex) x + b * ps x)`))) THEN
  ASM_SIMP_TAC[CR_TWISTED_SPLIT_CENTRAL_SLICE] THEN
  SUBGOAL_THEN
   `!(p:complex) (q:complex) (r:complex) (s:complex).
      (\t:real^1. (ph:complex^2^2->complex)
              (ring_mat2 (inv(cexp(Cx(drop t) * ii)) pow 2 * p)
                         (inv(cexp(Cx(drop t) * ii)) pow 2 * q)
                         (inv(cexp(Cx(drop t) * ii)) pow 2 * r)
                         (inv(cexp(Cx(drop t) * ii)) pow 2 * s)))
      integrable_on interval[lift(&0),lift(&2 * pi)] /\
      (\t:real^1. (ps:complex^2^2->complex)
              (ring_mat2 (inv(cexp(Cx(drop t) * ii)) pow 2 * p)
                         (inv(cexp(Cx(drop t) * ii)) pow 2 * q)
                         (inv(cexp(Cx(drop t) * ii)) pow 2 * r)
                         (inv(cexp(Cx(drop t) * ii)) pow 2 * s)))
      integrable_on interval[lift(&0),lift(&2 * pi)]`
  (fun th -> SIMP_TAC[th; INTEGRAL_ADD; INTEGRABLE_COMPLEX_LMUL;
                      INTEGRAL_COMPLEX_LMUL]) THENL
   [REPEAT GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC CR_CENTRAL_CIRCLE_INTEGRABLE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING
   `(c:complex) * (a * x + b * y) = a * (c * x) + b * (c * y)`] THEN
  MP_TAC(SPECL [`sqrt a1`; `sqrt a2`] (MATCH_MP CR_UPPER_SLICE_INTEGRABLE
    (MATCH_MP SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE (ASSUME
      `smooth_compact_gl2c (ph:complex^2^2->complex)`)))) THEN
  MP_TAC(SPECL [`sqrt a1`; `sqrt a2`] (MATCH_MP CR_UPPER_SLICE_INTEGRABLE
    (MATCH_MP SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE (ASSUME
      `smooth_compact_gl2c (ps:complex^2^2->complex)`)))) THEN
  BETA_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_COMPLEX_LMUL; INTEGRAL_COMPLEX_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* J. The profile of a bi-U(2)-invariant function; injectivity.              *)
(* ------------------------------------------------------------------------- *)

let CR_SUM_PRODUCT_POS = prove
 (`!(D:real) (tt:real).
     &0 < D /\ &2 * D <= tt
     ==> ?a1 a2. &0 < a1 /\ &0 < a2 /\ a1 + a2 = tt /\
                 sqrt a1 * sqrt a2 = D`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = sqrt(tt pow 2 - &4 * D pow 2)` THEN
  SUBGOAL_THEN `&0 <= tt pow 2 - &4 * D pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_RING
     `tt pow 2 - &4 * D pow 2 = (tt - &2 * D) * (tt + &2 * D)`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= w /\ w pow 2 = tt pow 2 - &4 * D pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `w < tt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`D:real`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(tt + w) / &2`; `(tt - w) / &2`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SQRT_MUL] THEN
    SUBGOAL_THEN `(tt + w) / &2 * (tt - w) / &2 = D pow 2` SUBST1_TAC THENL
     [UNDISCH_TAC `w pow 2 = tt pow 2 - &4 * D pow 2` THEN
      CONV_TAC REAL_RING;
      ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE]]]);;

(* The value of a bi-U(2)-invariant function at a matrix of determinant D >  *)
(* 0 is its value at the positive diagonal matrix with the same determinant  *)
(* and the same Frobenius norm.                                              *)
let CR_U2_PROFILE = prove
 (`!(ph:complex^2^2->complex) (p:complex) (q:complex) (r:complex)
    (s:complex) (D:real).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     &0 < D /\ p * s - q * r = Cx D
     ==> ph(ring_mat2 p q r s) =
         ph(ring_mat2
              (Cx((sqrt(inv_frob_sq(ring_mat2 p q r s) + &2 * D) +
                   sqrt(inv_frob_sq(ring_mat2 p q r s) - &2 * D)) / &2))
              (Cx(&0)) (Cx(&0))
              (Cx((sqrt(inv_frob_sq(ring_mat2 p q r s) + &2 * D) -
                   sqrt(inv_frob_sq(ring_mat2 p q r s) - &2 * D)) / &2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `p:complex`; `q:complex`;
                 `r:complex`; `s:complex`; `D:real`]
         FIBRE_TWISTED_AVERAGE_PROFILE) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT;
               CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON; CR_SU2_AVERAGE_U2] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!x:real. norm(inv(cexp(Cx x * ii)) pow 2) = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_INV; NORM_CEXP; RE_MUL_CX;
                RE_II; REAL_MUL_RZERO; REAL_EXP_0; REAL_INV_1; REAL_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CR_U2_BI_INVARIANT_SCALAR] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SUBGOAL_THEN `&1 / (&2 * pi) * (&2 * pi - &0) = &1` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

(* (TS): the twisted split transform of a bi-U(2)-invariant test function is *)
(* pi times the integral of its diagonal profile beyond a1 + a2.             *)
let CR_TWISTED_SPLIT_U2_PROFILE = prove
 (`!(ph:complex^2^2->complex) (a1:real) (a2:real).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     &0 < a1 /\ &0 < a2
     ==> twisted_split_transform ph a1 a2 =
         integral {t:real^1 | a1 + a2 < drop t}
           (\t. ph(ring_mat2
                  (Cx((sqrt(drop t + &2 * (sqrt a1 * sqrt a2)) +
                       sqrt(drop t - &2 * (sqrt a1 * sqrt a2))) / &2))
                  (Cx(&0)) (Cx(&0))
                  (Cx((sqrt(drop t + &2 * (sqrt a1 * sqrt a2)) -
                       sqrt(drop t - &2 * (sqrt a1 * sqrt a2))) / &2))) *
                Cx pi)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = sqrt a1 * sqrt a2` THEN
  SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \t:real. (ph:complex^2^2->complex)
          (ring_mat2 (Cx((sqrt(t + &2 * D) + sqrt(t - &2 * D)) / &2))
                     (Cx(&0)) (Cx(&0))
                     (Cx((sqrt(t + &2 * D) - sqrt(t - &2 * D)) / &2)))` THEN
  SUBGOAL_THEN
   `twisted_split_transform (ph:complex^2^2->complex) a1 a2 =
    split_fibre_side 0 0 (c:real->complex) a1 a2`
  SUBST1_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[split_fibre_side; FIBRE_TERMS_ZERO_ZERO] THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `twisted_split_transform
      (\g:complex^2^2. (c:real->complex)(inv_frob_sq g)) a1 a2` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[twisted_split_transform] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:complex` THEN
    ASM_SIMP_TAC[CR_SU2_AVERAGE_U2] THEN
    REWRITE_TAC[FIBRE_FROB_SU2_AVERAGE] THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CR_U2_PROFILE THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL];
    MP_TAC(ISPECL [`c:real->complex`; `a1:real`; `a2:real`; `&1`; `pi / &2`]
      TWISTEDTRANSFORMS_MONOMIALINPUT_EQ_FIBRESIDES) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC FIBRE_PROFILE_CONTINUOUS THEN
        ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON];
        EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC FIBRE_PROFILE_SUPPORT THEN
        ASM_SIMP_TAC[SMOOTH_COMPACT_GL2C_UNIV];
        MP_TAC PI_POS THEN REAL_ARITH_TAC;
        MP_TAC PI_POS THEN REAL_ARITH_TAC];
      SIMP_TAC[]]]);;

let CR_TWISTED_SPLIT_INJECTIVE = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2
                   ==> twisted_split_transform ph a1 a2 = Cx(&0))
     ==> !x:complex^2^2. ph x = Cx(&0)`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zero"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON) THEN
  SUBGOAL_THEN
   `!(p:complex) (q:complex) (r:complex) (s:complex) (D:real).
       &0 < D /\ p * s - q * r = Cx D
       ==> (ph:complex^2^2->complex)(ring_mat2 p q r s) = Cx(&0)`
  (LABEL_TAC "pos") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ph:complex^2^2->complex`; `p:complex`; `q:complex`;
                   `r:complex`; `s:complex`; `D:real`] CR_U2_PROFILE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`\t:real^1. (ph:complex^2^2->complex)
          (ring_mat2
            (Cx((sqrt(drop t + &2 * D) + sqrt(drop t - &2 * D)) / &2))
            (Cx(&0)) (Cx(&0))
            (Cx((sqrt(drop t + &2 * D) - sqrt(drop t - &2 * D)) / &2))) *
          Cx pi`;
      `&2 * D`] CONTINUOUS_EQ_0_OF_TAIL_INTEGRALS_EQ_0) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
        MATCH_MP_TAC FIBRE_PROFILE_CONTINUOUS THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`ph:complex^2^2->complex`; `D:real`]
          FIBRE_PROFILE_SUPPORT) THEN
        ASM_SIMP_TAC[SMOOTH_COMPACT_GL2C_UNIV] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
        X_GEN_TAC `tt:real` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`D:real`; `tt:real`] CR_SUM_PRODUCT_POS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `a2:real`
          STRIP_ASSUME_TAC)) THEN
        UNDISCH_THEN `a1 + a2:real = tt` (SUBST1_TAC o SYM) THEN
        UNDISCH_THEN `sqrt a1 * sqrt a2 = D` (SUBST1_TAC o SYM) THEN
        MP_TAC(SPECL [`ph:complex^2^2->complex`; `a1:real`; `a2:real`]
          CR_TWISTED_SPLIT_U2_PROFILE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "zero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `lift(inv_frob_sq(ring_mat2 (p:complex) q r s))`) THEN
    REWRITE_TAC[LIFT_DROP; COMPLEX_ENTIRE; CX_INJ; PI_NZ] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPECL [`p:complex`; `q:complex`; `r:complex`; `s:complex`]
      CR_FROB_GE_DET) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  ASM_CASES_TAC `p * s - q * r = Cx(&0)` THENL
   [UNDISCH_TAC `smooth_compact_gl2c (ph:complex^2^2->complex)` THEN
    REWRITE_TAC[smooth_compact_gl2c] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `k8:real^8->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "van"))))) THEN
    USE_THEN "van" (MP_TAC o SPEC
     `vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s]:real^8`) THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX] THEN DISCH_THEN MATCH_MP_TAC THEN
    DISCH_TAC THEN
    REMOVE_THEN "det" (MP_TAC o SPEC
     `vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s]:real^8`) THEN
    ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; COMPLEX_RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  ABBREV_TAC `d:complex = p * s - q * r` THEN
  ABBREV_TAC `w:complex = cnj d / Cx(norm d)` THEN
  SUBGOAL_THEN `norm(w:complex) = &1 /\ w * d = Cx(norm d)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
                REAL_ABS_NORM] THEN
    ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO] THEN EXPAND_TAC "w" THEN
    SUBGOAL_THEN `~(Cx(norm(d:complex)) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
    MP_TAC(SPEC `d:complex` COMPLEX_MUL_CNJ) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `w:complex`; `p:complex`;
                 `q:complex`; `r:complex`; `s:complex`]
         CR_U2_BI_INVARIANT_DIAG_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "pos" MATCH_MP_TAC THEN EXISTS_TAC `norm(d:complex)` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
  REWRITE_TAC[COMPLEX_RING
   `(w * p) * s - (w * q) * r = w * (p * s - q * r):complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* K. The range.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The even function behind a symmetric function on the quadrant: in the     *)
(* coordinates u = sqrt a1 - sqrt a2, p = log(sqrt a1 * sqrt a2).            *)
let CR_RANGE_EVEN = prove
 (`!(hh:real->real->complex).
     smooth_on (:real^2) (\x:real^2. hh (x$1) (x$2)) /\
     (?k:real^2->bool.
         compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2) /\
         (!x. ~(x IN k) ==> hh (x$1) (x$2) = Cx(&0))) /\
     (!a1 a2:real. hh a2 a1 = hh a1 a2)
     ==> ?H:real^(1,1)finite_sum->complex.
            smooth_on (:real^(1,1)finite_sum) H /\
            (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0)) /\
            (!(x:real^1) (p:real^1).
                H(pastecart (--x) p) = H(pastecart x p)) /\
            (!(u:real) (p:real).
                H(pastecart (lift u) (lift p)) =
                hh ((u pow 2 + &2 * exp p +
                     u * sqrt(u pow 2 + &4 * exp p)) / &2)
                   ((u pow 2 + &2 * exp p -
                     u * sqrt(u pow 2 + &4 * exp p)) / &2))`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k:real^2->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van"))))
     (LABEL_TAC "sym"))) THEN
  EXISTS_TAC
   `\z:real^(1,1)finite_sum. (hh:real->real->complex)
       ((drop(fstcart z) pow 2 + &2 * exp(drop(sndcart z)) +
         drop(fstcart z) *
         sqrt(drop(fstcart z) pow 2 + &4 * exp(drop(sndcart z)))) / &2)
       ((drop(fstcart z) pow 2 + &2 * exp(drop(sndcart z)) -
         drop(fstcart z) *
         sqrt(drop(fstcart z) pow 2 + &4 * exp(drop(sndcart z)))) / &2)` THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; DROP_NEG] THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "sym" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `smooth_on (:real^(1,1)finite_sum)
        (\z:real^(1,1)finite_sum. lift(drop(fstcart z))) /\
      smooth_on (:real^(1,1)finite_sum)
        (\z:real^(1,1)finite_sum. lift(drop(sndcart z)))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[LIFT_DROP; ETA_AX] THEN CONJ_TAC THEN
      MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
      REWRITE_TAC[OPEN_UNIV; LINEAR_FSTCART; LINEAR_SNDCART];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^(1,1)finite_sum)
        (\z:real^(1,1)finite_sum.
           lift(sqrt(drop(fstcart z) pow 2 + &4 * exp(drop(sndcart z)))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_LIFT_SQRT_UNIV THEN CONJ_TAC THENL
       [X_GEN_TAC `z:real^(1,1)finite_sum` THEN
        MP_TAC(SPEC `drop(fstcart(z:real^(1,1)finite_sum))`
          REAL_LE_POW_2) THEN
        MP_TAC(SPEC `drop(sndcart(z:real^(1,1)finite_sum))`
          REAL_EXP_POS_LT) THEN
        REAL_ARITH_TAC;
        SMOOTH_ON_LIFT_UNIV_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z:real^(1,1)finite_sum.
         vector[(drop(fstcart z) pow 2 + &2 * exp(drop(sndcart z)) +
                 drop(fstcart z) *
                 sqrt(drop(fstcart z) pow 2 + &4 * exp(drop(sndcart z)))) /
                &2;
                (drop(fstcart z) pow 2 + &2 * exp(drop(sndcart z)) -
                 drop(fstcart z) *
                 sqrt(drop(fstcart z) pow 2 + &4 * exp(drop(sndcart z)))) /
                &2]:real^2`;
      `\x:real^2. (hh:real->real->complex) (x$1) (x$2)`]
     ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_VECTOR_2_UNIV THEN CONJ_TAC THEN
    REWRITE_TAC[real_div] THEN SMOOTH_ON_LIFT_UNIV_TAC;
    REMOVE_THEN "sym" (K ALL_TAC) THEN
    MP_TAC(SPEC `k:real^2->bool` COMPACT_QUADRANT_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `R:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box")))) THEN
    EXISTS_TAC
     `cball(vec 0:real^(1,1)finite_sum,
            (&1 + &2 * R) + abs(log e) + abs(log R))` THEN
    REWRITE_TAC[COMPACT_CBALL; IN_CBALL_0] THEN
    X_GEN_TAC `z:real^(1,1)finite_sum` THEN DISCH_TAC THEN
    ABBREV_TAC `u = drop(fstcart(z:real^(1,1)finite_sum))` THEN
    ABBREV_TAC `p = drop(sndcart(z:real^(1,1)finite_sum))` THEN
    ABBREV_TAC `A1 = (u pow 2 + &2 * exp p +
                      u * sqrt(u pow 2 + &4 * exp p)) / &2` THEN
    ABBREV_TAC `A2 = (u pow 2 + &2 * exp p -
                      u * sqrt(u pow 2 + &4 * exp p)) / &2` THEN
    USE_THEN "van" (MP_TAC o SPEC `vector[A1; A2]:real^2`) THEN
    REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "box" (MP_TAC o SPEC `vector[A1; A2]:real^2`) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(norm(z:real^(1,1)finite_sum) <=
        (&1 + &2 * R) + abs(log e) + abs(log R))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < exp p` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(u pow 2 + &4 * exp p) pow 2 = u pow 2 + &4 * exp p`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN
      MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `A1 * A2 = exp p pow 2 /\ A1 + A2 = u pow 2 + &2 * exp p`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["A1"; "A2"] THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      UNDISCH_TAC
       `sqrt(u pow 2 + &4 * exp p) pow 2 = u pow 2 + &4 * exp p` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `e <= exp p /\ exp p <= R` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
      REWRITE_TAC[ARITH_EQ] THEN
      (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      UNDISCH_THEN `A1 * A2 = exp p pow 2` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `log e <= p /\ p <= log R` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `p = log(exp p)` SUBST1_TAC THENL
       [REWRITE_TAC[LOG_EXP]; ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs u <= &1 + &2 * R` ASSUME_TAC THENL
     [MP_TAC(SPEC `abs u - &1` REAL_LE_POW_2) THEN
      REWRITE_TAC[REAL_RING
       `(x - &1) pow 2 = x pow 2 - &2 * x + &1`; REAL_POW2_ABS] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fstcart(z:real^(1,1)finite_sum)`;
                   `sndcart(z:real^(1,1)finite_sum)`] NORM_PASTECART_LE) THEN
    ASM_REWRITE_TAC[PASTECART_FST_SND; NORM_1] THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[REAL_POW_NEG; ARITH] THEN
    USE_THEN "sym" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    BINOP_TAC THEN REAL_ARITH_TAC]);;

(* Whitney's theorem on even functions gives a function of u pow 2.          *)
let CR_RANGE_WHITNEY = prove
 (`!(hh:real->real->complex).
     smooth_on (:real^2) (\x:real^2. hh (x$1) (x$2)) /\
     (?k:real^2->bool.
         compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2) /\
         (!x. ~(x IN k) ==> hh (x$1) (x$2) = Cx(&0))) /\
     (!a1 a2:real. hh a2 a1 = hh a1 a2)
     ==> ?(WW:real^(1,1)finite_sum->complex)
          (WD:real^(1,1)finite_sum->complex) (B:real).
            smooth_on (:real^(1,1)finite_sum) WD /\
            (!z. B <= norm z ==> WW z = Cx(&0) /\ WD z = Cx(&0)) /\
            (!(t:real^1) (p:real^1).
                ((\t. WW(pastecart t p)) has_vector_derivative
                 WD(pastecart t p)) (at t)) /\
            (!(u:real) (p:real).
                WW(pastecart (lift(u pow 2)) (lift p)) =
                hh ((u pow 2 + &2 * exp p +
                     u * sqrt(u pow 2 + &4 * exp p)) / &2)
                   ((u pow 2 + &2 * exp p -
                     u * sqrt(u pow 2 + &4 * exp p)) / &2))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CR_RANGE_EVEN) THEN
  DISCH_THEN(X_CHOOSE_THEN `H:real^(1,1)finite_sum->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "even") (LABEL_TAC "val"))))) THEN
  X_CHOOSE_THEN `W:(real^1->complex)->real^1->complex`
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")))
   (INST_TYPE [`:1`,`:N`] EXISTS_LINEAR_SMOOTH_COMPACT_APPLY_SQ_EVEN_ODD) THEN
  SUBGOAL_THEN
   `?WW:real^(1,1)finite_sum->complex.
        !q. WW q = (W:(real^1->complex)->real^1->complex)
                     (\x. (H:real^(1,1)finite_sum->complex)
                            (pastecart x (sndcart q))) (fstcart q)`
  (X_CHOOSE_THEN `WW:real^(1,1)finite_sum->complex` (LABEL_TAC "wwdef")) THENL
   [EXISTS_TAC
     `\q:real^(1,1)finite_sum.
         (W:(real^1->complex)->real^1->complex)
           (\x. (H:real^(1,1)finite_sum->complex)
                  (pastecart x (sndcart q))) (fstcart q)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:real) (p:real^1).
       (WW:real^(1,1)finite_sum->complex)(pastecart (lift(u pow 2)) p) =
       (H:real^(1,1)finite_sum->complex)(pastecart (lift u) p)`
  (LABEL_TAC "wval") THENL
   [REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MP_TAC(ISPEC `H:real^(1,1)finite_sum->complex` ARL_SLICES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `p:real^1` o CONJUNCT1) THEN DISCH_TAC THEN
    REMOVE_THEN "w1" (MP_TAC o SPEC
     `\x:real^1. (H:real^(1,1)finite_sum->complex)(pastecart x p)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "w2" (MP_TAC o SPEC `H:real^(1,1)finite_sum->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "wwdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "wwdef" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`WW:real^(1,1)finite_sum->complex`; `[1]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `WW:real^(1,1)finite_sum->complex`
    COMPACT_SUPPORT_NORM_BOUND) THEN
  MP_TAC(ISPEC `higher_partial [1] (WW:real^(1,1)finite_sum->complex)`
    COMPACT_SUPPORT_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`WW:real^(1,1)finite_sum->complex`;
    `higher_partial [1] (WW:real^(1,1)finite_sum->complex)`;
    `B1 + B2:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^(1,1)finite_sum` THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_PASTECART_HIGHER_PARTIAL_1 THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^(1,1)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]]);;

(* The radial profile: a smooth function Q of (|det|^2, frob) with compact   *)
(* support in the open half plane.                                           *)
let CR_RANGE_PROFILE = prove
 (`!(WD:real^(1,1)finite_sum->complex) (B:real).
     smooth_on (:real^(1,1)finite_sum) WD /\
     (!z. B <= norm z ==> WD z = Cx(&0))
     ==> ?Q:real^2->complex.
           smooth_on (:real^2) Q /\
           (?kq. compact kq /\ (!x. x IN kq ==> &0 < x$1) /\
                 (!x. ~(x IN kq) ==> Q x = Cx(&0))) /\
           (!(d:real) (t:real).
               &0 < d
               ==> Q(vector[d; t]) =
                   Cx(--(inv pi)) *
                   WD(pastecart (lift(t - &2 * sqrt d))
                                (lift(log d / &2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wd")) THEN
  ABBREV_TAC
   `Y = \x:real^2. Cx(--(inv pi)) *
          (WD:real^(1,1)finite_sum->complex)
            (pastecart (lift(x$2 - &2 * exp(x$1 / &2))) (lift(x$1 / &2)))` THEN
  SUBGOAL_THEN `smooth_on (:real^2) (Y:real^2->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN
    MP_TAC(ISPECL
     [`\x:real^2. pastecart (lift(x$2 - &2 * exp(x$1 / &2)))
                            (lift(x$1 / &2))`;
      `WD:real^(1,1)finite_sum->complex`] ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_PASTECART_UNIV THEN CONJ_TAC THEN
    REWRITE_TAC[real_div] THEN SMOOTH_ON_LIFT_UNIV_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:real^2. if &0 < x$1 then (Y:real^2->complex)(vector[log(x$1); x$2])
               else Cx(&0)` THEN
  REWRITE_TAC[VECTOR_2] THEN
  SUBGOAL_THEN
   `?kq:real^2->bool.
       compact kq /\ (!x. x IN kq ==> &0 < x$1) /\
       (!x. ~(x IN kq)
            ==> (if &0 < x$1 then (Y:real^2->complex)(vector[log(x$1); x$2])
                 else Cx(&0)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `interval[vector[exp(--(&2 * abs B));
                      --(abs B + &2 * exp(abs B))]:real^2,
               vector[exp(&2 * abs B); abs B + &2 * exp(abs B)]]` THEN
    REWRITE_TAC[COMPACT_INTERVAL; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_2] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN MP_TAC(SPEC `--(&2 * abs B)` REAL_EXP_POS_LT) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:real^2` THEN
    ASM_CASES_TAC `&0 < (x:real^2)$1` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
    EXPAND_TAC "Y" THEN
    REWRITE_TAC[VECTOR_2; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
    REMOVE_THEN "wd" (MP_TAC o SPEC
     `pastecart (lift((x:real^2)$2 - &2 * exp(log(x$1) / &2)))
                (lift(log(x$1) / &2))`) THEN
    ASM_REWRITE_TAC[REAL_NOT_LE] THEN
    MP_TAC(ISPEC
     `pastecart (lift((x:real^2)$2 - &2 * exp(log(x$1) / &2)))
                (lift(log(x$1) / &2))` NORM_FSTCART) THEN
    MP_TAC(ISPEC
     `pastecart (lift((x:real^2)$2 - &2 * exp(log(x$1) / &2)))
                (lift(log(x$1) / &2))` NORM_SNDCART) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; NORM_LIFT] THEN
    ABBREV_TAC `y = log((x:real^2)$1)` THEN
    SUBGOAL_THEN `(x:real^2)$1 = exp y` SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN ASM_SIMP_TAC[EXP_LOG]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`y / &2`; `abs B`] REAL_EXP_MONO_LE) THEN
    MP_TAC(SPEC `y / &2` REAL_EXP_POS_LT) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_UNIV_OF_COMPACT_SUPPORT_OPEN THEN
    MAP_EVERY EXISTS_TAC [`{x:real^2 | &0 < x$1}`; `kq:real^2->bool`] THEN
    ASM_REWRITE_TAC[CR_OPEN_HALFPLANE; COMPLEX_VEC_0; SUBSET;
                    IN_ELIM_THM] THEN
    MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
    EXISTS_TAC `\a:real^2. (Y:real^2->complex)(vector[log(a$1); a$2])` THEN
    REWRITE_TAC[CR_OPEN_HALFPLANE; IN_ELIM_THM] THEN CONJ_TAC THENL
     [SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_ON_COMPOSE_LOG_ID THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `kq:real^2->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Y" THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_SIMP_TAC[CR_EXP_HALF_LOG]]);;

(* The function g |-> Q(|det g|^2, frob g) is a bi-U(2)-invariant test       *)
(* function.                                                                 *)
let CR_RANGE_CLASS = prove
 (`!(Q:real^2->complex).
     smooth_on (:real^2) Q /\
     (?kq. compact kq /\ (!x. x IN kq ==> &0 < x$1) /\
           (!x. ~(x IN kq) ==> Q x = Cx(&0)))
     ==> smooth_compact_gl2c
           (\g. Q(vector[norm(ring_matrix_det complex_ring g) pow 2;
                         inv_frob_sq g])) /\
         cbd_real_u2_bi_invariant
           (\g. Q(vector[norm(ring_matrix_det complex_ring g) pow 2;
                         inv_frob_sq g]))`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `kq:real^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "van"))))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[cbd_real_u2_bi_invariant] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CR_NORM_DET_U2; CR_INV_FROB_SQ_U2]] THEN
  SUBGOAL_THEN
   `smooth_on (:real^8)
     (\x:real^8.
        vector[norm(ring_matrix_det complex_ring
                 (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                            (complex(x$5,x$6)) (complex(x$7,x$8)))) pow 2;
               inv_frob_sq
                 (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                            (complex(x$5,x$6)) (complex(x$7,x$8)))]:real^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_VECTOR_2_UNIV THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; inv_frob_sq;
                RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[COMPLEX_SQNORM; complex_sub; complex_mul; complex_add;
                complex_neg; RE; IM] THEN
    CONJ_TAC THEN SMOOTH_ON_LIFT_UNIV_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(ISPECL
     [`\x:real^8.
        vector[norm(ring_matrix_det complex_ring
                 (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                            (complex(x$5,x$6)) (complex(x$7,x$8)))) pow 2;
               inv_frob_sq
                 (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                            (complex(x$5,x$6)) (complex(x$7,x$8)))]:real^2`;
      `Q:real^2->complex`] ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `{x:real^8 |
       (vector[norm(ring_matrix_det complex_ring
                 (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                            (complex(x$5,x$6)) (complex(x$7,x$8)))) pow 2;
               inv_frob_sq
                 (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                            (complex(x$5,x$6)) (complex(x$7,x$8)))]:real^2)
       IN kq}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `Bq:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `Bq + &1` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real^8` THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      MP_TAC(ISPECL
       [`vector[norm(ring_matrix_det complex_ring
               (ring_mat2 (complex((x:real^8)$1,x$2)) (complex(x$3,x$4))
                          (complex(x$5,x$6)) (complex(x$7,x$8)))) pow 2;
             inv_frob_sq
               (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                          (complex(x$5,x$6)) (complex(x$7,x$8)))]:real^2`;
        `2`] COMPONENT_LE_NORM) THEN
      REWRITE_TAC[VECTOR_2; CR_INV_FROB_SQ_COORDS] THEN
      MP_TAC(SPEC `norm(x:real^8) - &1 / &2` REAL_LE_POW_2) THEN
      REWRITE_TAC[REAL_RING
       `(n - &1 / &2) pow 2 = n pow 2 - n + &1 / &4`] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[COMPACT_IMP_CLOSED] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP ARL_SMOOTH_CONT o check (fun th ->
        can (find_term (fun t -> t = `(:real^8)`)) (concl th))) THEN
      SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]];
    X_GEN_TAC `x:real^8` THEN
    DISCH_THEN(fun th -> USE_THEN "pos" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[VECTOR_2; REAL_LT_POW_2; COMPLEX_NORM_ZERO];
    X_GEN_TAC `x:real^8` THEN DISCH_TAC THEN
    USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CR_TWISTED_SPLIT_RANGE = prove
 (`!(hh:real->real->complex).
     smooth_on (:real^2) (\x:real^2. hh (x$1) (x$2)) /\
     (?k:real^2->bool.
         compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2) /\
         (!x. ~(x IN k) ==> hh (x$1) (x$2) = Cx(&0))) /\
     (!a1 a2:real. hh a2 a1 = hh a1 a2)
     ==> ?ph:complex^2^2->complex.
            smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
            !a1 a2:real. &0 < a1 /\ &0 < a2
                         ==> twisted_split_transform ph a1 a2 = hh a1 a2`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CR_RANGE_WHITNEY) THEN
  DISCH_THEN(X_CHOOSE_THEN `WW:real^(1,1)finite_sum->complex`
   (X_CHOOSE_THEN `WD:real^(1,1)finite_sum->complex`
     (X_CHOOSE_THEN `B:real`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "supp")
           (CONJUNCTS_THEN2 (LABEL_TAC "der") (LABEL_TAC "val"))))))) THEN
  MP_TAC(ISPECL [`WD:real^(1,1)finite_sum->complex`; `B:real`]
    CR_RANGE_PROFILE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:real^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")))) THEN
  MP_TAC(SPEC `Q:real^2->complex` CR_RANGE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `\g:complex^2^2.
       (Q:real^2->complex)
         (vector[norm(ring_matrix_det complex_ring g) pow 2;
                 inv_frob_sq g])` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CR_TWISTED_SPLIT_U2_PROFILE] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; inv_frob_sq;
              RING_MAT2_COMPONENT; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
              GSYM CX_MUL; REAL_MUL_RZERO; COMPLEX_NORM_CX;
              REAL_POW2_ABS] THEN
  SUBGOAL_THEN
   `&0 < sqrt a1 /\ &0 < sqrt a2 /\ sqrt a1 pow 2 = a1 /\
    sqrt a2 pow 2 = a2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < sqrt a1 * sqrt a2 /\ &2 * (sqrt a1 * sqrt a2) <= a1 + a2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `sqrt a1 - sqrt a2` REAL_LE_POW_2) THEN
    REWRITE_TAC[REAL_RING
     `(x - y) pow 2 = x pow 2 + y pow 2 - &2 * (x * y)`] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `D = sqrt a1 * sqrt a2` THEN
  TRANS_TAC EQ_TRANS
   `integral {t:real^1 | a1 + a2 < drop t}
      (\t. --((WD:real^(1,1)finite_sum->complex)
               (pastecart (lift(drop t - &2 * D))
                          (lift(log(D pow 2) / &2)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    ABBREV_TAC `sp = sqrt(drop(t:real^1) + &2 * D)` THEN
    ABBREV_TAC `sm = sqrt(drop(t:real^1) - &2 * D)` THEN
    SUBGOAL_THEN
     `sp pow 2 = drop(t:real^1) + &2 * D /\ sm pow 2 = drop t - &2 * D`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["sp"; "sm"] THEN CONJ_TAC THEN
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((sp + sm) / &2 * (sp - sm) / &2) pow 2 = D pow 2 /\
      ((sp + sm) / &2) pow 2 + &0 pow 2 + &0 pow 2 +
      ((sp - sm) / &2) pow 2 = drop(t:real^1)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN
      UNDISCH_TAC `sp pow 2 = drop(t:real^1) + &2 * D` THEN
      UNDISCH_TAC `sm pow 2 = drop(t:real^1) - &2 * D` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    USE_THEN "q" (fun th -> ASM_SIMP_TAC[th; REAL_POW_LT]) THEN
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[CX_NEG; CX_INV] THEN
    MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. --((WW:real^(1,1)finite_sum->complex)
                    (pastecart (lift(drop t - &2 * D))
                               (lift(log(D pow 2) / &2))))`;
    `\t:real^1. --((WD:real^(1,1)finite_sum->complex)
                    (pastecart (lift(drop t - &2 * D))
                               (lift(log(D pow 2) / &2))))`;
    `a1 + a2:real`; `abs B + &2 * D + &1`]
   INTEGRAL_HALFLINE_VECTOR_DERIVATIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_NEG THEN
      MP_TAC(ISPECL
       [`\t:real^1. lift(drop t - &2 * D)`;
        `\s:real^1. (WW:real^(1,1)finite_sum->complex)
                      (pastecart s (lift(log(D pow 2) / &2)))`;
        `vec 1:real^1`;
        `(WD:real^(1,1)finite_sum->complex)
           (pastecart (lift(drop(t:real^1) - &2 * D))
                      (lift(log(D pow 2) / &2)))`;
        `t:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
      ASM_REWRITE_TAC[o_DEF; DROP_VEC; VECTOR_MUL_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `(\t:real^1. lift(drop t - &2 * D)) = (\t. t - lift(&2 * D))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; LIFT_SUB; LIFT_DROP]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. lift(&2 * D)`;
        `vec 0:real^1`; `at (t:real^1)`] HAS_VECTOR_DERIVATIVE_SUB) THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                  VECTOR_SUB_RZERO];
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      REWRITE_TAC[VECTOR_NEG_EQ_0] THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      USE_THEN "supp" MATCH_MP_TAC THEN
      MP_TAC(ISPEC
       `pastecart (lift(drop(t:real^1) - &2 * D))
                  (lift(log(D pow 2) / &2))` NORM_FSTCART) THEN
      REWRITE_TAC[FSTCART_PASTECART; NORM_LIFT] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_NEG_NEG; LIFT_DROP] THEN
  SUBGOAL_THEN `(a1 + a2) - &2 * D = (sqrt a1 - sqrt a2) pow 2`
  SUBST1_TAC THENL
   [EXPAND_TAC "D" THEN
    UNDISCH_TAC `sqrt a1 pow 2 = a1` THEN
    UNDISCH_TAC `sqrt a2 pow 2 = a2` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  USE_THEN "val" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `exp(log(D pow 2) / &2) = D` SUBST1_TAC THENL
   [ASM_SIMP_TAC[CR_EXP_HALF_LOG; REAL_POW_LT; POW_2_SQRT;
                 REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt((sqrt a1 - sqrt a2) pow 2 + &4 * D) = sqrt a1 + sqrt a2`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(sqrt a1 - sqrt a2) pow 2 + &4 * D = (sqrt a1 + sqrt a2) pow 2`
    SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN CONV_TAC REAL_RING;
      MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  BINOP_TAC THEN EXPAND_TAC "D" THEN
  UNDISCH_TAC `sqrt a1 pow 2 = a1` THEN
  UNDISCH_TAC `sqrt a2 pow 2 = a2` THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* L. The Casimir operator keeps the class.                                  *)
(* ------------------------------------------------------------------------- *)

(* A local lemma of LOCAL_CASIMIR_HOL_SU2_BI_INVARIANT (archcasimir.ml),     *)
(* restated: the operator commutes with left translations.                   *)
let CR_LOCAL_CASIMIR_HOL_LEFT_TRANSLATE = prove
 (`!(w:complex^2^2->complex) (A:complex^2^2) (g:complex^2^2).
     local_casimir_hol (\x. w(ring_matrix_mul complex_ring A x)) g =
     local_casimir_hol w (ring_matrix_mul complex_ring A g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2]);;

let CR_CASIMIR_HOL_U2 = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2c (local_casimir_hol ph) /\
         cbd_real_u2_bi_invariant (local_casimir_hol ph)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_U2_IMP_SU2_BI_INVARIANT) THEN
  MP_TAC(SPECL [`ph:complex^2^2->complex`; `Cx(&0)`]
    MATCH_CASHOL_REGULAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; ETA_AX] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(k:complex^2^2) (x:complex^2^2).
       complex_row_isometry k
       ==> local_casimir_hol ph (ring_matrix_mul complex_ring k x) =
           local_casimir_hol (ph:complex^2^2->complex) x`
  (LABEL_TAC "left") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM CR_LOCAL_CASIMIR_HOL_LEFT_TRANSLATE] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:complex^2^2` THEN
    MATCH_MP_TAC CR_U2_BI_INVARIANT_LEFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_real_u2_bi_invariant] THEN
  MAP_EVERY X_GEN_TAC
   [`k1:complex^2^2`; `k2:complex^2^2`; `x:complex^2^2`] THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `local_casimir_hol (ph:complex^2^2->complex)
      (ring_matrix_mul complex_ring (k1:complex^2^2) (x:complex^2^2))` THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "left" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SPEC_TAC(`ring_matrix_mul complex_ring (k1:complex^2^2) (x:complex^2^2)`,
           `y:complex^2^2`) THEN
  UNDISCH_TAC `complex_row_isometry (k2:complex^2^2)` THEN
  SPEC_TAC(`k2:complex^2^2`,`k2:complex^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_SCALAR_SU2) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` (X_CHOOSE_THEN `a':complex`
    (X_CHOOSE_THEN `b':complex` STRIP_ASSUME_TAC))) THEN
  TRANS_TAC EQ_TRANS
   `local_casimir_hol (ph:complex^2^2->complex)
      (ring_matrix_mul complex_ring
         (ring_mat2 z (Cx(&0)) (Cx(&0)) z) (ring_mat2 p q r s))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "left" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_MUL_RZERO;
                    COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; COMPLEX_ADD_RID;
                    COMPLEX_ADD_LID; COMPLEX_NORM_MUL; REAL_MUL_LID;
                    REAL_MUL_RID]] THEN
  MP_TAC(ISPECL
   [`Cx(&1)`; `Cx(&0)`; `a':complex`; `b':complex`;
    `ring_matrix_mul complex_ring
       (ring_mat2 z (Cx(&0)) (Cx(&0)) z) (ring_mat2 (p:complex) q r s)`]
   (REWRITE_RULE[su2_bi_invariant] (ASSUME
     `su2_bi_invariant (local_casimir_hol (ph:complex^2^2->complex))`))) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

the_interface := cbd_real_twisted_saved_interface;;
