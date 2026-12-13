(* ========================================================================= *)
(* Orbital integrals of GL2(R) at elliptic elements (Langlands-Tunnell, the  *)
(* place C over R).                                                          *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   GL2_REAL_ORBITAL_INTEGRAL_ELLIPTIC_HALF  for a continuous function f    *)
(*       with compact support on GL2(R), a Haar measure mu of GL2(R), r > 0, *)
(*       sin th <> 0 and a Haar measure nu of the centralizer of r rot th,   *)
(*       an orbital integral of f at r rot th is                             *)
(*         mu(cbd_real_box_r) / nu({t | det t in [1,e^2]}) times             *)
(*         elliptic_transform f r th / (4 sin(th)^2)                         *)
(*       (the second half of the statement of which GL2_REAL_ORBITAL_        *)
(*       INTEGRAL_SPLIT_HALF of archorbsplit.ml is the first half);          *)
(*   CR_SMOOTH_COMPACT_GL2R_CONTINUOUS_MAP  a smooth_compact_gl2r function   *)
(*       is continuous for the general linear topology and the closure of    *)
(*       its support is compact.                                             *)
(*                                                                           *)
(* Method. An orbital integral over R does not depend on the section         *)
(* function (ORBITAL_INTEGRAL_ON_EXISTS_UNIQUE_CONTINUOUS_REAL_REGULAR_      *)
(* SEMISIMPLE of twistedorbital.ml), so one explicit section function        *)
(* suffices: the constant inv(nu(box)) on the compact set                    *)
(*   Z = {g | N g <= det g^2 <= e^2 N g, g^-1 (r rot th) g in K},            *)
(* N g = g11^2 + g21^2, K the closure of the support of f. Its fibres        *)
(* {t | t g in Z} over the points of the orbit are translates of the box of  *)
(* the centralizer (TWISTED_SECTION_FN_ON_INDICATOR; no                      *)
(* coordinates on the centralizer are needed, only the invariance of nu).    *)
(* The integral of the section function against mu is computed from          *)
(* "Haar = c det^-2 Lebesgue" (GL2_REAL_HAAR_INTEGRAL_EQ_LEBESGUE_DENSITY of *)
(* archorbsplit.ml) and the two elliptic charts of archorbreal.ml,           *)
(*   (rho,al,y,x) |-> rho rot(al) [[y,x],[0,1]]^-1  (det > 0)  and its       *)
(* mirror (det < 0), which cover {det <> 0} up to a null set: in the chart   *)
(* det g^2 / N g = rho^2, so Z is "rho in [1,e]" and the integrand is a      *)
(* product of a function of (rho,al) and the function                        *)
(*   (y,x) |-> f([[y,x],[0,1]] (r rot(+-th)) [[y,x],[0,1]]^-1) / y^2         *)
(* of the definition of elliptic_transform (continuous with compact support  *)
(* in y > 0). The constant c is identified by mu(cbd_real_box_r) = 2 pi c    *)
(* (GL2_REAL_HAAR_SPLIT_BOX_MEASURE_N of archorbsplit.ml).                   *)
(*                                                                           *)
(* Part I (sections A and B) consists of general lemmas.                     *)
(* FLT/cbd_real_twistedorb.ml is loaded for its general lemmas on            *)
(* section functions, Haar measures of subgroups and integrals.              *)
(* ========================================================================= *)

let cbd_real_orbell_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twistedorb.ml";;
type_invention_error := cbd_real_orbell_saved_tie;;

let cbd_real_orbell_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Part I. General lemmas.                                                   *)
(*                                                                           *)
(* A. The topological group GL2(R): entries, compact sets, the conjugation   *)
(* map.                                                                      *)
(* ------------------------------------------------------------------------- *)

(* ASM_REAL_ARITH_TAC without the assumptions that contain a bound variable  *)
(* (quantified facts, sets), on which REAL_ARITH can fail.                   *)
let CR_ORBELL_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
   (fun th -> not(can (find_term is_abs) (concl th))))) THEN
  REAL_ARITH_TAC;;

(* Continuity of real valued maps built from continuous ones.                *)
let CR_ORBELL_CONT_TAC =
  REPEAT(FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST;
    CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV]);;

let HAUSDORFF_SPACE_GL2_REAL = prove
 (`hausdorff_space (general_linear_topology real_ring
   euclideanreal:(real^2^2)topology)`,
  MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
  REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEANREAL;
              REAL_RING_CLAUSES]);;

let CONTINUOUS_MAP_GL2_REAL_ENTRIES = prove
 (`continuous_map (general_linear_topology real_ring
   euclideanreal,euclideanreal) (\x:real^2^2. x$1$1) /\
   continuous_map (general_linear_topology real_ring
     euclideanreal,euclideanreal) (\x:real^2^2. x$1$2) /\
   continuous_map (general_linear_topology real_ring
     euclideanreal,euclideanreal) (\x:real^2^2. x$2$1) /\
   continuous_map (general_linear_topology real_ring
     euclideanreal,euclideanreal) (\x:real^2^2. x$2$2)`,
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`real_ring`; `euclideanreal`; i; j]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)))
   [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`] THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES; DIMINDEX_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let CONTINUOUS_MAP_GL2_REAL_DET = prove
 (`continuous_map (general_linear_topology real_ring
   euclideanreal,euclideanreal) (\x:real^2^2. det x)`,
  REWRITE_TAC[DET_2] THEN
  STRIP_ASSUME_TAC CONTINUOUS_MAP_GL2_REAL_ENTRIES THEN
  CR_ORBELL_CONT_TAC);;

(* A closed bounded set of real 2 x 2 matrices on which the determinant is   *)
(* bounded away from 0 is compact in GL2(R).                                 *)
let COMPACT_IN_GL2_REAL_BOUNDED = prove
 (`!b d. &0 < d
         ==> compact_in (general_linear_topology real_ring euclideanreal)
              {g:real^2^2 | abs(g$1$1) <= b /\ abs(g$1$2) <= b /\
                            abs(g$2$1) <= b /\ abs(g$2$2) <= b /\
                            d <= abs(det g)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{g:real^2^2 | abs(g$1$1) <= b /\ abs(g$1$2) <= b /\
                  abs(g$2$1) <= b /\ abs(g$2$2) <= b /\
                  d <= abs(det g)} =
    IMAGE (\x:real^4. vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
          {x:real^4 | abs(x$1) <= b /\ abs(x$2) <= b /\ abs(x$3) <= b /\
                      abs(x$4) <= b /\ d <= abs(x$1 * x$4 - x$2 * x$3)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:real^2^2` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `vector[(g:real^2^2)$1$1; g$1$2; g$2$1; g$2$2]:real^4` THEN
      ASM_REWRITE_TAC[VECTOR_4] THEN CONJ_TAC THENL
       [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
        UNDISCH_TAC `d <= abs(det(g:real^2^2))` THEN REWRITE_TAC[DET_2]];
      DISCH_THEN(X_CHOOSE_THEN `x:real^4` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[DET_2; VECTOR_2]];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC
   `subtopology euclidean
     {x:real^4 | abs(x$1) <= b /\ abs(x$2) <= b /\ abs(x$3) <= b /\
                 abs(x$4) <= b /\ d <= abs(x$1 * x$4 - x$2 * x$3)}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_EUCLIDEAN] THEN
    REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `interval[vector[--b; --b; --b; --b]:real^4,
                           vector[b; b; b; b]]` THEN
      REWRITE_TAC[BOUNDED_INTERVAL; SUBSET; IN_INTERVAL; IN_ELIM_THM;
                  DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:real^4 | abs(x$1) <= b /\ abs(x$2) <= b /\ abs(x$3) <= b /\
                  abs(x$4) <= b /\ d <= abs(x$1 * x$4 - x$2 * x$3)} =
      interval[vector[--b; --b; --b; --b],vector[b; b; b; b]] INTER
      {x:real^4 | x IN topspace euclidean /\
                  (\x:real^4. abs(x$1 * x$4 - x$2 * x$3)) x IN {y | y >= d}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_INTERVAL; IN_ELIM_THM; DIMINDEX_4;
                  FORALL_4; VECTOR_4; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
      GEN_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_INTER THEN
    CONJ_TAC THENL [REWRITE_TAC[CLOSED_INTERVAL]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [CLOSED_IN] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_GE] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    MP_TAC(ISPECL
     [`subtopology euclidean
        {x:real^4 | abs(x$1) <= b /\ abs(x$2) <= b /\ abs(x$3) <= b /\
                    abs(x$4) <= b /\ d <= abs(x$1 * x$4 - x$2 * x$3)}`;
      `\x:real^4. x`] CONTINUOUS_MAP_REAL4_INTO_GL2) THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID];
      X_GEN_TAC `x:real^4` THEN STRIP_TAC THEN
      UNDISCH_TAC `d <= abs((x:real^4)$1 * x$4 - x$2 * x$3)` THEN
      UNDISCH_TAC `&0 < d` THEN REAL_ARITH_TAC]]);;

(* The entries of the elements of a compact subset of GL2(R) are bounded.    *)
let COMPACT_IN_GL2_REAL_ENTRY_BOUND = prove
 (`!s:real^2^2->bool.
     compact_in (general_linear_topology real_ring euclideanreal) s
     ==> ?b. &0 < b /\
             !x:real^2^2.
                 x IN s
                 ==> abs(x$1$1) <= b /\ abs(x$1$2) <= b /\
                     abs(x$2$1) <= b /\ abs(x$2$2) <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c:real^2^2->real.
       continuous_map (general_linear_topology real_ring
         euclideanreal,euclideanreal) c
       ==> ?b. &0 < b /\ !x. x IN s ==> abs(c x) <= b`
  (LABEL_TAC "bd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
       `euclidean:(complex)topology`;
      `\x:real^2^2. Cx((c:real^2^2->real) x)`; `s:real^2^2->bool`]
     IMAGE_COMPACT_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC CONTINUOUS_MAP_GL2_REAL_ENTRIES THEN
  USE_THEN "bd" (MP_TAC o SPEC `\x:real^2^2. x$1$1`) THEN
  USE_THEN "bd" (MP_TAC o SPEC `\x:real^2^2. x$1$2`) THEN
  USE_THEN "bd" (MP_TAC o SPEC `\x:real^2^2. x$2$1`) THEN
  REMOVE_THEN "bd" (MP_TAC o SPEC `\x:real^2^2. x$2$2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b3:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b1 + b2 + b3 + b4:real` THEN
  CONJ_TAC THENL [CR_ORBELL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real^2^2` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real^2^2` o
    check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN CR_ORBELL_ARITH_TAC);;

(* The points where a function does not vanish lie in the closure of its     *)
(* support.                                                                  *)
let GL2_REAL_SUPPORT_IN_CLOSURE = prove
 (`!(f:real^2^2->real^N) x.
     invertible x /\ ~(f x = vec 0)
     ==> x IN general_linear_topology real_ring euclideanreal closure_of {x |
       ~(f x = vec 0)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  GENERAL_LINEAR_GROUP_REAL_RING]);;

(* Conjugation x |-> x^-1 d x is continuous on GL2(R).                       *)
let CONTINUOUS_MAP_GL2_REAL_CONJUGATION = prove
 (`!d:real^2^2.
     invertible d
     ==> continuous_map (general_linear_topology real_ring
       euclideanreal,general_linear_topology real_ring euclideanreal)
       (\g:real^2^2. matrix_inv g ** d ** g)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC TOPOLOGICAL_GROUP_GL2_REAL THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\g:real^2^2. group_mul (general_linear_group real_ring) (group_inv
     (general_linear_group real_ring) g)
                   (group_mul (general_linear_group real_ring) (d:real^2^2) g)`
                     THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    DISJ2_TAC THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                    GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM]]);;

(* Open subsets of a subspace cut out by an open interval of values of a     *)
(* continuous function.                                                      *)
let OPEN_IN_SUBTOPOLOGY_REAL_INTERVAL_PREIMAGE = prove
 (`!(top:A topology) (h:A->bool) (c:A->real) a b.
     h SUBSET topspace top /\ continuous_map (top,euclideanreal) c
     ==> open_in (subtopology top h) {t | t IN h /\ a < c t /\ c t < b}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
  EXISTS_TAC
   `{t:A | t IN topspace top /\ (c:A->real) t IN real_interval(a,b)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* B. Integrals over real^4 and real^2; the Haar measure of GL2(R) in the    *)
(* split chart with the constant of its Lebesgue density.                    *)
(* ------------------------------------------------------------------------- *)

(* The product of two absolutely integrable functions of (p1,p2) and of      *)
(* (p3,p4) is absolutely integrable on real^4 (the value of the integral is  *)
(* REAL4_HAS_INTEGRAL_PRODUCT of archorbsplit.ml).                           *)
let REAL4_ABSOLUTELY_INTEGRABLE_PRODUCT = prove
 (`!(g:real^2->real) (h:real^2->real^P).
     (\x. lift(g x)) absolutely_integrable_on (:real^2) /\
     h absolutely_integrable_on (:real^2)
     ==> (\p:real^4. g(vector[p$1; p$2]) % h(vector[p$3; p$4]))
         absolutely_integrable_on (:real^4)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[absolutely_integrable_on] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:real^2->real`; `h:real^2->real^P`]
      REAL4_HAS_INTEGRAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE);
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL; LIFT_CMUL] THEN
  MP_TAC(ISPECL [`\x:real^2. abs((g:real^2->real) x)`;
                 `\z:real^2. lift(norm((h:real^2->real^P) z))`]
    REAL4_HAS_INTEGRAL_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x:real^2. lift((g:real^2->real) x)`; `(:real^2)`]
        ABSOLUTELY_INTEGRABLE_NORM) THEN
      ASM_REWRITE_TAC[NORM_LIFT];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE)]);;

(* The indicator of the angles 0 < al < 2 pi.                                *)
let CR_ORBELL_ANGLE_INDICATOR = prove
 (`(\t:real^1. lift(if &0 < drop t /\ drop t < &2 * pi then &1 else &0))
   absolutely_integrable_on (:real^1) /\
   integral (:real^1)
     (\t:real^1. lift(if &0 < drop t /\ drop t < &2 * pi then &1 else &0)) =
   lift(&2 * pi)`,
  SUBGOAL_THEN
   `(\t:real^1. lift(if &0 < drop t /\ drop t < &2 * pi then &1 else &0)) =
    (\t. if t IN interval(lift(&0),lift(&2 * pi)) then lift(&1) else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_INTERVAL_1; LIFT_DROP] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV;
              ABSOLUTELY_INTEGRABLE_ON_OPEN_INTERVAL; INTEGRAL_OPEN_INTERVAL;
              ABSOLUTELY_INTEGRABLE_CONST; INTEGRAL_CONST] THEN
  SUBGOAL_THEN `&0 <= &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CONTENT_1; LIFT_DROP; GSYM LIFT_CMUL] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The polar part of the elliptic charts: rho in [1,e] against d rho / rho   *)
(* and the angle in (0,2 pi).                                                *)
let CR_ORBELL_POLAR_BOX = prove
 (`(\x:real^2. lift((if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1) else &0) *
                    (if &0 < x$2 /\ x$2 < &2 * pi then &1 else &0)))
   absolutely_integrable_on (:real^2) /\
   integral (:real^2)
     (\x:real^2. lift((if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1) else &0) *
                      (if &0 < x$2 /\ x$2 < &2 * pi then &1 else &0))) =
   lift(&2 * pi)`,
  SUBGOAL_THEN
   `(\t:real^1. lift(if &1 <= drop t /\ drop t <= exp(&1)
                     then inv(drop t) else &0))
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[integrable_on] THEN EXISTS_TAC `lift(&1)` THEN
      REWRITE_TAC[CONJUNCT1 HAS_INTEGRAL_INV_1_EXP_1_UNIV]] THEN
    REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `i = 1` SUBST1_TAC THENL
      [UNDISCH_TAC `i <= 1` THEN UNDISCH_TAC `1 <= i` THEN ARITH_TAC;
       ALL_TAC]) THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ] THEN CR_ORBELL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_ASSUME_TAC CR_ORBELL_ANGLE_INDICATOR THEN
  MP_TAC(ISPECL
   [`\t:real^1. if &1 <= drop t /\ drop t <= exp(&1)
                then inv(drop t) else &0`;
    `\t:real^1. lift(if &0 < drop t /\ drop t < &2 * pi then &1 else &0)`]
    REAL2_HAS_INTEGRAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE
                (CONJUNCT1 HAS_INTEGRAL_INV_1_EXP_1_UNIV)] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID] THEN
  REWRITE_TAC[GSYM LIFT_CMUL] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN CONJ_TAC THENL
     [REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN REPEAT STRIP_TAC THEN
      (SUBGOAL_THEN `i = 1` SUBST1_TAC THENL
        [UNDISCH_TAC `i <= 1` THEN UNDISCH_TAC `1 <= i` THEN ARITH_TAC;
         ALL_TAC]) THEN
      REWRITE_TAC[GSYM drop; LIFT_DROP] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ; REAL_POS] THEN
      CR_ORBELL_ARITH_TAC;
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE)];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP INTEGRAL_UNIQUE)]);;

(* The integral of a Haar measure of GL2(R) in the split chart, with the     *)
(* constant c of its density against Lebesgue measure (the proof of GL2_     *)
(* REAL_HAAR_INTEGRAL_SPLIT_CHART of archorbsplit.ml, with c as a            *)
(* parameter).                                                               *)
let GL2_REAL_HAAR_SPLIT_CHART_OF_DENSITY =
  let ainv = prove
   (`!t u. u = t ==> abs t * inv(u pow 2) = inv(abs t)`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    ASM_CASES_TAC `abs(t:real) = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_INV_0];
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD]) in
  prove
 (`!(mu:(real^2^2)measure_space) c. (!fq:real^2^2->real^N. borel_measurable_map
   (general_linear_topology real_ring euclideanreal,euclidean) fq ==>
   (measure_integrable mu fq <=> measure_integrable (restrict_measure
   lebesgue_measure {x:real^4 | ~(det(vector[vector[x$1; x$2]; vector[x$3;
   x$4]]:real^2^2) = &0)}) (\x:real^4. inv(det(vector[vector[x$1; x$2];
   vector[x$3; x$4]]:real^2^2) pow 2) % fq(vector[vector[x$1; x$2]; vector[x$3;
   x$4]]))) /\ measure_integral mu fq = c % measure_integral (restrict_measure
   lebesgue_measure {x:real^4 | ~(det(vector[vector[x$1; x$2]; vector[x$3;
   x$4]]:real^2^2) = &0)}) (\x:real^4. inv(det(vector[vector[x$1; x$2];
   vector[x$3; x$4]]:real^2^2) pow 2) % fq(vector[vector[x$1; x$2]; vector[x$3;
   x$4]]))) ==> (!fq:real^2^2->real^N. borel_measurable_map
   (general_linear_topology real_ring euclideanreal,euclidean) fq ==>
   (measure_integrable mu fq <=> measure_integrable (restrict_measure
   lebesgue_measure {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi})
   (\p:real^4. inv(abs(p$1 * p$2)) % fq(vector[vector[p$1 * cos(p$3) + p$1 *
   p$4 * sin(p$3); p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)]; vector[p$2 *
   sin(p$3); p$2 * cos(p$3)]]:real^2^2))) /\ measure_integral mu fq = c %
   measure_integral (restrict_measure lebesgue_measure {p:real^4 | ~(p$1 * p$2
   = &0) /\ &0 < p$3 /\ p$3 < pi}) (\p:real^4. inv(abs(p$1 * p$2)) %
   fq(vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3); p$1 * p$4 * cos(p$3)
   - p$1 * sin(p$3)]; vector[p$2 * sin(p$3); p$2 * cos(p$3)]]:real^2^2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `fq:real^2^2->real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fq:real^2^2->real^N`) THEN
  ASM_REWRITE_TAC[DET_2; VECTOR_2] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SPLIT_PRODUCT_REAL4_LEBESGUE_INTEGRAL] THEN
  BETA_TAC THEN REWRITE_TAC[VECTOR_4; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `!p:real^4. abs(p$1 * p$2) *
       inv(((p$1 * cos(p$3) + p$1 * p$4 * sin(p$3)) * p$2 * cos(p$3) -
            (p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)) * p$2 * sin(p$3)) pow 2) =
       inv(abs(p$1 * p$2))`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC ainv THEN
  MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

(* The measure of the box of archorbsplit.ml (cbd_real_box_r) in terms of    *)
(* the constant of the Lebesgue density.                                     *)
let CR_ORBELL_BOX_R_MEASURE = prove
 (`!(mu:(real^2^2)measure_space) c.
     haar_measure (general_linear_group real_ring) (general_linear_topology
       real_ring euclideanreal) mu /\ (!fq:real^2^2->complex.
       borel_measurable_map (general_linear_topology real_ring
       euclideanreal,euclidean) fq ==> (measure_integrable mu fq <=>
       measure_integrable (restrict_measure lebesgue_measure {x:real^4 |
       ~(det(vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) = &0)})
       (\x:real^4. inv(det(vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
       pow 2) % fq(vector[vector[x$1; x$2]; vector[x$3; x$4]]))) /\
       measure_integral mu fq = c % measure_integral (restrict_measure
       lebesgue_measure {x:real^4 | ~(det(vector[vector[x$1; x$2]; vector[x$3;
       x$4]]:real^2^2) = &0)}) (\x:real^4. inv(det(vector[vector[x$1; x$2];
       vector[x$3; x$4]]:real^2^2) pow 2) % fq(vector[vector[x$1; x$2];
       vector[x$3; x$4]])))
     ==> measure_value mu cbd_real_box_r = &2 * pi * c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_box_r] THEN
  MATCH_MP_TAC(INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_SPLIT_BOX_MEASURE_N) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_SPLIT_CHART_OF_DENSITY) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part II. The orbital integrals of GL2(R) at elliptic elements.            *)
(*                                                                           *)
(* C. Real arithmetic and 2 x 2 matrix algebra for the element r rot th.     *)
(* ------------------------------------------------------------------------- *)

let CR_ORBELL_RATIO_ALGEBRA = prove
 (`!nn s ee. &0 < nn
             ==> (nn <= s * nn <=> &1 <= s) /\
                 (s * nn <= ee * nn <=> s <= ee)`,
  REPEAT STRIP_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ];
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ]]);;

let CR_ORBELL_SQUARE_BOUNDS = prove
 (`!x. &0 < x
       ==> (&1 <= x pow 2 <=> &1 <= x) /\
           (x pow 2 <= exp(&2) <=> x <= exp(&1))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `exp(&2) = exp(&1) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `x:real`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(SPECL [`x:real`; `exp(&1)`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN
  REWRITE_TAC[REAL_POW_ONE] THEN ASM_REAL_ARITH_TAC);;

let CR_ORBELL_ABS_LE_SQUARE = prove
 (`!a x. a pow 2 <= x ==> abs a <= &1 + x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `a - &1` REAL_LE_SQUARE) THEN
  MP_TAC(SPEC `a + &1` REAL_LE_SQUARE) THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

(* From kk nn <= bd uu, kk qq <= bd uu and nn <= uu^2 <= ee nn, uu^2 <= nn   *)
(* qq: bounds for uu from both sides and for nn and qq from above.           *)
let CR_ORBELL_BOUND_ALGEBRA = prove
 (`!kk bd ee nn qq uu.
     &0 < kk /\ &0 < bd /\ &0 < ee /\ &0 < uu /\ &0 <= nn /\ &0 <= qq /\
     kk * nn <= bd * uu /\ kk * qq <= bd * uu /\
     nn <= uu pow 2 /\ uu pow 2 <= ee * nn /\ uu pow 2 <= nn * qq
     ==> kk <= uu * bd /\
         nn * kk pow 2 <= ee * bd pow 2 /\
         qq * kk pow 2 <= ee * bd pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `kk * uu <= ee * bd` ASSUME_TAC THENL
   [MP_TAC(SPECL [`kk * uu`; `ee * bd`; `uu:real`] REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`kk:real`; `uu pow 2`; `ee * nn`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`ee:real`; `kk * nn`; `bd * uu`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= qq` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `qq:real`; `uu pow 2`] REAL_LE_LMUL_EQ) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`nn:real`; `uu pow 2`; `qq:real`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `uu pow 2 <= nn * qq` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`kk:real`; `&1`; `qq:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `kk * qq <= bd * uu` THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`kk:real`; `kk * nn`; `bd * uu`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`bd:real`; `kk * uu`; `ee * bd`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`kk:real`; `kk * qq`; `bd * uu`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`bd:real`; `kk * uu`; `ee * bd`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]);;

(* The element r rot th is invertible.                                       *)
let CR_ORBELL_ELL_INVERTIBLE = prove
 (`!r th. &0 < r ==> invertible (ring_mat2 (r * cos th) (r * sin th) (--(r *
   sin th)) (r * cos th):real^2^2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; RING_MAT2_COMPONENT] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
  CONV_TAC REAL_RING);;

(* Conjugation by a product t g with t commuting with e.                     *)
let CR_ORBELL_CONJ_LMUL = prove
 (`!(t:real^2^2) (g:real^2^2) (e:real^2^2).
     invertible t /\ invertible g /\ t ** e = e ** t
     ==> matrix_inv(t ** g) ** e ** (t ** g) = matrix_inv g ** e ** g`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MATRIX_INV_MUL] THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  REWRITE_TAC[MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN
  UNDISCH_TAC `(t:real^2^2) ** (e:real^2^2) = e ** t` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MATRIX_MUL_ASSOC; MATRIX_INV; MATRIX_MUL_LID]);;

(* The conjugate g^-1 (r rot t) g in terms of the entries of g.              *)
let CR_ORBELL_CONJ_MAT2 = prove
 (`!r t a b c d.
     ~(a * d - b * c = &0)
     ==> matrix_inv(ring_mat2 a b c d) ** (ring_mat2 (r * cos t) (r * sin t)
       (--(r * sin t)) (r * cos t):real^2^2) ** ring_mat2 a b c d =
         ring_mat2
          (r * cos t + (r * sin t) * (a * b + c * d) / (a * d - b * c))
          ((r * sin t) * (b pow 2 + d pow 2) / (a * d - b * c))
          (--((r * sin t) * (a pow 2 + c pow 2) / (a * d - b * c)))
          (r * cos t - (r * sin t) * (a * b + c * d) / (a * d - b * c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `matrix_inv(ring_mat2 a b c d:real^2^2) =
    ring_mat2 (d / (a * d - b * c)) (--b / (a * d - b * c))
              (--c / (a * d - b * c)) (a / (a * d - b * c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; ARITH] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* The matrix [[y,x],[0,1]] (r rot t) [[y,x],[0,1]]^-1 of the definition of  *)
(* elliptic_transform, explicitly.                                           *)
let CR_ORBELL_SLICE_MAT2 = prove
 (`!r t y x.
     ~(y = &0)
     ==> ring_mat2 y x (&0) (&1) ** (ring_mat2 (r * cos t) (r * sin t) (--(r *
       sin t)) (r * cos t):real^2^2) **
         matrix_inv(ring_mat2 y x (&0) (&1)) =
         ring_mat2 (r * cos t - (r * sin t) * x / y)
                   ((r * sin t) * (x pow 2 + y pow 2) / y)
                   (--(r * sin t) / y)
                   (r * cos t + (r * sin t) * x / y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `matrix_inv(ring_mat2 y x (&0) (&1):real^2^2) =
    ring_mat2 (inv y) (--(x * inv y)) (&0) (&1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; ARITH] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* The slice matrix is invertible.                                           *)
let CR_ORBELL_SLICE_INVERTIBLE = prove
 (`!r t y x.
     &0 < r /\ ~(y = &0)
     ==> invertible(ring_mat2 y x (&0) (&1) ** (ring_mat2 (r * cos t) (r * sin
       t) (--(r * sin t)) (r * cos t):real^2^2) **
                    matrix_inv(ring_mat2 y x (&0) (&1)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INVERTIBLE_MATRIX_MUL; INVERTIBLE_MATRIX_INV] THEN
  ASM_SIMP_TAC[CR_ORBELL_ELL_INVERTIBLE] THEN
  REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; RING_MAT2_COMPONENT] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;

(* The two elliptic charts: determinant, the invariant N and conjugation.    *)
let CR_ORBELL_CHART_POS = prove
 (`!r th (p:real^4).
     ~(p$1 = &0) /\ ~(p$3 = &0)
     ==> det (vector[vector[p$1 * cos(p$2) / p$3; p$1 * sin(p$2) - p$1 *
       cos(p$2) * p$4 / p$3]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * cos(p$2) +
       p$1 * sin(p$2) * p$4 / p$3]]:real^2^2) = p$1 pow 2 / p$3 /\
         (vector[vector[p$1 * cos(p$2) / p$3; p$1 * sin(p$2) - p$1 * cos(p$2) *
           p$4 / p$3]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * cos(p$2) + p$1 *
           sin(p$2) * p$4 / p$3]]:real^2^2)$1$1 pow 2 + (vector[vector[p$1 *
           cos(p$2) / p$3; p$1 * sin(p$2) - p$1 * cos(p$2) * p$4 / p$3];
           vector[--(p$1 * sin(p$2)) / p$3; p$1 * cos(p$2) + p$1 * sin(p$2) *
           p$4 / p$3]]:real^2^2)$2$1 pow 2 = p$1 pow 2 / p$3 pow 2 /\
         matrix_inv (vector[vector[p$1 * cos(p$2) / p$3; p$1 * sin(p$2) - p$1 *
           cos(p$2) * p$4 / p$3]; vector[--(p$1 * sin(p$2)) / p$3; p$1 *
           cos(p$2) + p$1 * sin(p$2) * p$4 / p$3]]:real^2^2) ** (ring_mat2 (r *
           cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) **
           (vector[vector[p$1 * cos(p$2) / p$3; p$1 * sin(p$2) - p$1 * cos(p$2)
           * p$4 / p$3]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * cos(p$2) + p$1
           * sin(p$2) * p$4 / p$3]]:real^2^2) =
         (ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) ** (ring_mat2 (r *
           cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) **
           matrix_inv (ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DET_2; VECTOR_2] THEN
    MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
    UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[VECTOR_2] THEN
    MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
    UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[ELLIPTIC_CHART_MATRIX_REAL4] THEN
    MATCH_MP_TAC ELLIPTIC_CHART_CONJ_REAL2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC ELLIPTIC_ELT_COMM_REAL2]);;

let CR_ORBELL_CHART_NEG = prove
 (`!r th (p:real^4).
     ~(p$1 = &0) /\ ~(p$3 = &0)
     ==> det (vector[vector[p$1 * cos(p$2) / p$3; --(p$1 * cos(p$2) * p$4 /
       p$3) - p$1 * sin(p$2)]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * sin(p$2)
       * p$4 / p$3 - p$1 * cos(p$2)]]:real^2^2) = --(p$1 pow 2 / p$3) /\
         (vector[vector[p$1 * cos(p$2) / p$3; --(p$1 * cos(p$2) * p$4 / p$3) -
           p$1 * sin(p$2)]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * sin(p$2) *
           p$4 / p$3 - p$1 * cos(p$2)]]:real^2^2)$1$1 pow 2 +
           (vector[vector[p$1 * cos(p$2) / p$3; --(p$1 * cos(p$2) * p$4 / p$3)
           - p$1 * sin(p$2)]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * sin(p$2) *
           p$4 / p$3 - p$1 * cos(p$2)]]:real^2^2)$2$1 pow 2 = p$1 pow 2 / p$3
           pow 2 /\
         matrix_inv (vector[vector[p$1 * cos(p$2) / p$3; --(p$1 * cos(p$2) *
           p$4 / p$3) - p$1 * sin(p$2)]; vector[--(p$1 * sin(p$2)) / p$3; p$1 *
           sin(p$2) * p$4 / p$3 - p$1 * cos(p$2)]]:real^2^2) ** (ring_mat2 (r *
           cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) **
           (vector[vector[p$1 * cos(p$2) / p$3; --(p$1 * cos(p$2) * p$4 / p$3)
           - p$1 * sin(p$2)]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * sin(p$2) *
           p$4 / p$3 - p$1 * cos(p$2)]]:real^2^2) =
         (ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) ** (ring_mat2 (r *
           cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
           cos(--th)):real^2^2) ** matrix_inv (ring_mat2 ((p:real^4)$3) (p$4)
           (&0) (&1):real^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DET_2; VECTOR_2] THEN
    MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
    UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[VECTOR_2] THEN
    MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
    UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ELLIPTIC_NEG_CHART_MATRIX_REAL4] THEN
  SUBGOAL_THEN
   `invertible (ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) /\
    invertible(ring_mat2 (&1) (&0) (&0) (-- &1):real^2^2) /\
    invertible(ring_mat2 (p$1 * cos(p$2)) (p$1 * sin(p$2))
                         (--(p$1 * sin(p$2))) (p$1 * cos(p$2)):real^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; RING_MAT2_COMPONENT] THEN
    MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
    UNDISCH_TAC `~((p:real^4)$1 = &0)` THEN
    UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_mat2 ((p:real^4)$1 * cos(p$2)) (p$1 * sin(p$2))
               (--(p$1 * sin(p$2))) (p$1 * cos(p$2)):real^2^2`;
    `(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
      th):real^2^2)`;
    `(ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) ** ring_mat2 (&1) (&0)
      (&0) (-- &1):real^2^2`]
   MATRIX_CONJ_RIGHT_INV_COMMUTING) THEN
  ASM_REWRITE_TAC[INVERTIBLE_MATRIX_MUL] THEN
  ANTS_TAC THENL
   [MATCH_ACCEPT_TAC ELLIPTIC_ELT_COMM_REAL2; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `matrix_inv(ring_mat2 (&1) (&0) (&0) (-- &1):real^2^2) =
    ring_mat2 (&1) (&0) (&0) (-- &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
    SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATRIX_INV_MUL] THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  REWRITE_TAC[MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC; EPS_CONJ_ELLIPTIC_REAL2]);;

(* ------------------------------------------------------------------------- *)
(* D. The centralizer of r rot th and its box.                               *)
(* ------------------------------------------------------------------------- *)

let CR_ORBELL_CENT_MEMBER = prove
 (`!r th.
     &0 < r /\ ~(sin th = &0)
     ==> !t:real^2^2.
           t IN group_centralizer (general_linear_group real_ring) {(ring_mat2
             (r * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2)}
             <=>
           ?x1 x2. ~(x1 pow 2 + x2 pow 2 = &0) /\
                   t = vector[vector[x1; x2]; vector[--x2; x1]]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RING_MAT2_REAL_VECTOR] THEN
  ASM_SIMP_TAC[CENTRALIZER_ELLIPTIC_GL2_REAL] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(x:real^2)$1`; `(x:real^2)$2`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `x2:real`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `vector[x1; x2]:real^2` THEN ASM_REWRITE_TAC[VECTOR_2]]);;

let CR_ORBELL_TORUS_DET = prove
 (`!x1 x2. det(vector[vector[x1; x2]; vector[--x2; x1]]:real^2^2) =
           x1 pow 2 + x2 pow 2`,
  REWRITE_TAC[DET_2; VECTOR_2] THEN REAL_ARITH_TAC);;

let CR_ORBELL_TORUS_MUL = prove
 (`!x1 x2 (g:real^2^2).
     ((vector[vector[x1; x2]; vector[--x2; x1]]:real^2^2) ** g)$1$1 pow 2 +
       ((vector[vector[x1; x2]; vector[--x2; x1]]:real^2^2) ** g)$2$1 pow 2 =
     (x1 pow 2 + x2 pow 2) * (g$1$1 pow 2 + g$2$1 pow 2) /\
     det((vector[vector[x1; x2]; vector[--x2; x1]]:real^2^2) ** g) = (x1 pow 2
       + x2 pow 2) * det g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DET_MUL; CR_ORBELL_TORUS_DET] THEN
  SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let CR_ORBELL_TORUS_COMM = prove
 (`!r th x1 x2.
     (vector[vector[x1; x2]; vector[--x2; x1]]:real^2^2) ** (ring_mat2 (r * cos
       th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) = (ring_mat2 (r
       * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) **
       (vector[vector[x1; x2]; vector[--x2; x1]]:real^2^2)`,
  SIMP_TAC[CART_EQ; matrix_mul; ring_mat2; LAMBDA_BETA; DIMINDEX_2;
           FORALL_2; SUM_2; ARITH; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let CR_ORBELL_TORUS_SCALE = prove
 (`!cc x1 x2.
     (vector[vector[cc; &0]; vector[-- &0; cc]]:real^2^2) ** (vector[vector[x1;
       x2]; vector[--x2; x1]]:real^2^2) =
     (vector[vector[cc * x1; cc * x2]; vector[--(cc * x2); cc * x1]]
      :real^2^2)`,
  SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
           ARITH; VECTOR_2] THEN
  REAL_ARITH_TAC);;

(* The box of the centralizer has finite positive measure.                   *)
let CR_ORBELL_BOX = prove
 (`!r th nu.
     &0 < r /\ ~(sin th = &0) /\
     haar_measure (subgroup_generated (general_linear_group real_ring)
       (group_centralizer (general_linear_group real_ring) {(ring_mat2 (r * cos
       th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2)}))
                  (subtopology (general_linear_topology real_ring
                    euclideanreal) (group_centralizer (general_linear_group
                    real_ring) {(ring_mat2 (r * cos th) (r * sin th) (--(r *
                    sin th)) (r * cos th):real^2^2)})) nu
     ==> {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
       {(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
       th):real^2^2)} /\ det t IN real_interval[&1,exp(&2)]} IN measure_finite
       nu /\ &0 < measure_value nu {t:real^2^2 | t IN group_centralizer
       (general_linear_group real_ring) {(ring_mat2 (r * cos th) (r * sin th)
       (--(r * sin th)) (r * cos th):real^2^2)} /\ det t IN
       real_interval[&1,exp(&2)]}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_SUBGROUP_COMPACT_FINITE_POS THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group real_ring:(real^2^2)group`; `general_linear_topology
     real_ring euclideanreal:(real^2^2)topology`; `group_centralizer
     (general_linear_group real_ring) {(ring_mat2 (r * cos th) (r * sin th)
     (--(r * sin th)) (r * cos th):real^2^2)}`;
    `{t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
      {(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
      th):real^2^2)} /\ &1 < det t /\ det t < exp(&2)}`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&3 <= exp(&2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&2` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ORBELL_CENT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cen") THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
       {(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
       th):real^2^2)} /\ det t IN real_interval[&1,exp(&2)]} =
      IMAGE (\x:real^2. vector[vector[x$1; x$2]; vector[--(x$2); x$1]]
                        :real^2^2)
            (cball(vec 0,exp(&1)) DIFF ball(vec 0,&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; CR_NORM2_ANNULUS;
                  IN_REAL_INTERVAL] THEN
      X_GEN_TAC `t:real^2^2` THEN
      USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `x2:real` STRIP_ASSUME_TAC))
         MP_TAC) THEN
        ASM_REWRITE_TAC[CR_ORBELL_TORUS_DET] THEN DISCH_TAC THEN
        EXISTS_TAC `vector[x1; x2]:real^2` THEN ASM_REWRITE_TAC[VECTOR_2];
        DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[CR_ORBELL_TORUS_DET] THEN
        MAP_EVERY EXISTS_TAC [`(x:real^2)$1`; `(x:real^2)$2`] THEN
        REWRITE_TAC[] THEN
        UNDISCH_TAC `&1 <= (x:real^2)$1 pow 2 + x$2 pow 2` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `subtopology euclidean
        (cball(vec 0:real^2,exp(&1)) DIFF ball(vec 0,&1))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
                  COMPACT_IN_EUCLIDEAN] THEN
      MATCH_MP_TAC COMPACT_DIFF THEN REWRITE_TAC[COMPACT_CBALL; OPEN_BALL];
      MP_TAC(ISPECL
       [`subtopology euclidean
          (cball(vec 0:real^2,exp(&1)) DIFF ball(vec 0,&1))`;
        `\x:real^2. vector[x$1; x$2; --(x$2); x$1]:real^4`]
       CONTINUOUS_MAP_REAL4_INTO_GL2) THEN
      REWRITE_TAC[VECTOR_4; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;
                  CR_NORM2_ANNULUS] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
        MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        REWRITE_TAC[linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4;
                    VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
        REAL_ARITH_TAC;
        GEN_TAC THEN REAL_ARITH_TAC]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_REAL_INTERVAL_PREIMAGE THEN
    REWRITE_TAC[ETA_AX; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                REWRITE_RULE[subgroup_of] SUBGROUP_GROUP_CENTRALIZER;
                REWRITE_RULE[ETA_AX] CONTINUOUS_MAP_GL2_REAL_DET];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `vector[vector[&3 / &2; &0]; vector[-- &0; &3 / &2]]
                :real^2^2` THEN
    REWRITE_TAC[CR_ORBELL_TORUS_DET] THEN CONJ_TAC THENL
     [USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY EXISTS_TAC [`&3 / &2`; `&0`] THEN REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
      CONV_TAC REAL_RAT_REDUCE_CONV THEN CR_ORBELL_ARITH_TAC];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; CR_ORBELL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* E. The compact set Z and the section function.                            *)
(* ------------------------------------------------------------------------- *)

(* Bounds for the entries and the determinant of g from bounds for two       *)
(* entries of g^-1 (r rot th) g and from N g <= det g^2 <= e^2 N g.          *)
let CR_ORBELL_ENTRY_BOUNDS = prove
 (`!rs bd a b c d.
     ~(rs = &0) /\ &0 < bd /\ ~(a * d - b * c = &0) /\
     abs(rs * (b pow 2 + d pow 2) / (a * d - b * c)) <= bd /\
     abs(--(rs * (a pow 2 + c pow 2) / (a * d - b * c))) <= bd /\
     a pow 2 + c pow 2 <= (a * d - b * c) pow 2 /\
     (a * d - b * c) pow 2 <= exp(&2) * (a pow 2 + c pow 2)
     ==> abs a <= &1 + (exp(&2) * bd pow 2) / abs rs pow 2 /\
         abs b <= &1 + (exp(&2) * bd pow 2) / abs rs pow 2 /\
         abs c <= &1 + (exp(&2) * bd pow 2) / abs rs pow 2 /\
         abs d <= &1 + (exp(&2) * bd pow 2) / abs rs pow 2 /\
         abs rs / bd <= abs(a * d - b * c)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `dd = a * d - b * c` THEN
  ABBREV_TAC `nn = a pow 2 + c pow 2` THEN
  ABBREV_TAC `qq = b pow 2 + d pow 2` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= nn /\ &0 <= qq /\ a pow 2 <= nn /\ c pow 2 <= nn /\
                b pow 2 <= qq /\ d pow 2 <= qq`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nn"; "qq"] THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_LE_POW_2))
     [`a:real`; `b:real`; `c:real`; `d:real`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs rs /\ &0 < abs dd` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `dd pow 2 <= nn * qq` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dd"; "nn"; "qq"] THEN
    MP_TAC(SPEC `a * b + c * d` REAL_LE_SQUARE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs rs * nn <= bd * abs dd /\ abs rs * qq <= bd * abs dd`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `abs(--(rs * nn / dd)) <= bd` THEN
    UNDISCH_TAC `abs(rs * qq / dd) <= bd` THEN
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_DIV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nn <= abs dd pow 2 /\ abs dd pow 2 <= exp(&2) * nn /\
    abs dd pow 2 <= nn * qq`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  MP_TAC(SPECL [`abs rs`; `bd:real`; `exp(&2)`; `nn:real`; `qq:real`;
                `abs dd`] CR_ORBELL_BOUND_ALGEBRA) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nn <= (exp(&2) * bd pow 2) / abs rs pow 2 /\
    qq <= (exp(&2) * bd pow 2) / abs rs pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_ORBELL_ABS_LE_SQUARE THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `nn:real` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CR_ORBELL_ABS_LE_SQUARE THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `qq:real` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CR_ORBELL_ABS_LE_SQUARE THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `nn:real` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CR_ORBELL_ABS_LE_SQUARE THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `qq:real` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ]]);;

(* The set on which the section function is constant is compact.             *)
let CR_ORBELL_SECTION_COMPACT = prove
 (`!(f:real^2^2->complex) r th.
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of {x |
       ~((f:real^2^2->complex) x = vec 0)}) /\ &0 < r /\ ~(sin th = &0)
     ==> compact_in (general_linear_topology real_ring euclideanreal)
       {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2
       /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g
       ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
       th):real^2^2) ** g IN (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)})}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `bd:real` STRIP_ASSUME_TAC o
    MATCH_MP COMPACT_IN_GL2_REAL_ENTRY_BOUND) THEN
  SUBGOAL_THEN `~(r * sin th = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ORBELL_ELL_INVERTIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{g:real^2^2 |
       abs(g$1$1) <= &1 + (exp(&2) * bd pow 2) / abs(r * sin th) pow 2 /\
       abs(g$1$2) <= &1 + (exp(&2) * bd pow 2) / abs(r * sin th) pow 2 /\
       abs(g$2$1) <= &1 + (exp(&2) * bd pow 2) / abs(r * sin th) pow 2 /\
       abs(g$2$2) <= &1 + (exp(&2) * bd pow 2) / abs(r * sin th) pow 2 /\
       abs(r * sin th) / bd <= abs(det g)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GL2_REAL_BOUNDED THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[GSYM REAL_ABS_NZ];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:real^2^2` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `matrix_inv(g:real^2^2) ** (ring_mat2 (r * cos
      th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~((g:real^2^2)$1$1 * g$2$2 - g$1$2 * g$2$1 = &0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `invertible(g:real^2^2)` THEN
      REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:real`; `th:real`; `(g:real^2^2)$1$1`;
                  `(g:real^2^2)$1$2`; `(g:real^2^2)$2$1`;
                  `(g:real^2^2)$2$2`] CR_ORBELL_CONJ_MAT2) THEN
    ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    STRIP_TAC THEN REWRITE_TAC[DET_2] THEN
    MATCH_MP_TAC CR_ORBELL_ENTRY_BOUNDS THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:real^2^2)$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2` THEN
    UNDISCH_TAC
     `det(g:real^2^2) pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2)` THEN
    REWRITE_TAC[DET_2] THEN SIMP_TAC[];
    SUBGOAL_THEN
     `{g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2 /\
       det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g **
       (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
       th):real^2^2) ** g IN (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} =
      {g:real^2^2 | g IN topspace(general_linear_topology real_ring
        euclideanreal) /\
                    (\g:real^2^2. g$1$1 pow 2 + g$2$1 pow 2 - det g pow 2) g
                    IN {y | y <= &0}} INTER
      {g:real^2^2 | g IN topspace(general_linear_topology real_ring
        euclideanreal) /\
                    (\g:real^2^2. det g pow 2 -
                                  exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2)) g
                    IN {y | y <= &0}} INTER
      {g:real^2^2 | g IN topspace(general_linear_topology real_ring
        euclideanreal) /\
                    (\g:real^2^2. matrix_inv g ** (ring_mat2 (r * cos th) (r *
                      sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g) g
                      IN (general_linear_topology real_ring euclideanreal
                      closure_of {x | ~((f:real^2^2->complex) x = vec 0)})}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  GENERAL_LINEAR_GROUP_REAL_RING] THEN
      X_GEN_TAC `g:real^2^2` THEN
      ASM_CASES_TAC `invertible(g:real^2^2)` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `matrix_inv(g:real^2^2) ** (ring_mat2 (r * cos th) (r * sin
        th) (--(r * sin th)) (r * cos th):real^2^2) ** g IN
        (general_linear_topology real_ring euclideanreal closure_of {x |
        ~((f:real^2^2->complex) x = vec 0)})` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclideanreal` THEN
      REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_LE] THEN
      REWRITE_TAC[DET_2] THEN
      STRIP_ASSUME_TAC CONTINUOUS_MAP_GL2_REAL_ENTRIES THEN
      CR_ORBELL_CONT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclideanreal` THEN
      REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_LE] THEN
      REWRITE_TAC[DET_2] THEN
      STRIP_ASSUME_TAC CONTINUOUS_MAP_GL2_REAL_ENTRIES THEN
      CR_ORBELL_CONT_TAC;
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `general_linear_topology real_ring
        euclideanreal:(real^2^2)topology` THEN
      REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GL2_REAL_CONJUGATION THEN
      ASM_REWRITE_TAC[]]]);;

(* The fibres of the compact set over the points of the orbit are translates *)
(* of the box of the centralizer.                                            *)
let CR_ORBELL_FIBRE = prove
 (`!(f:real^2^2->complex) r th.
     &0 < r /\ ~(sin th = &0)
     ==> !x. x IN group_carrier(general_linear_group real_ring) /\
             ~(f(group_mul (general_linear_group real_ring) (group_inv
               (general_linear_group real_ring) x)
                   (group_mul (general_linear_group real_ring) (ring_mat2 (r *
                     cos th) (r * sin th) (--(r * sin th)) (r * cos
                     th):real^2^2) x)) = vec 0)
             ==> ?a. a IN group_centralizer (general_linear_group real_ring)
               {(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
               th):real^2^2)} /\
                     !t. t IN group_centralizer (general_linear_group
                       real_ring) {(ring_mat2 (r * cos th) (r * sin th) (--(r *
                       sin th)) (r * cos th):real^2^2)}
                         ==> (group_mul (general_linear_group real_ring) t x IN
                           {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1
                           pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) *
                           (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g **
                           (ring_mat2 (r * cos th) (r * sin th) (--(r * sin
                           th)) (r * cos th):real^2^2) ** g IN
                           (general_linear_topology real_ring euclideanreal
                           closure_of {x | ~((f:real^2^2->complex) x = vec
                           0)})} <=>
                              group_mul (general_linear_group real_ring) a t IN
                                {t:real^2^2 | t IN group_centralizer
                                (general_linear_group real_ring) {(ring_mat2 (r
                                * cos th) (r * sin th) (--(r * sin th)) (r *
                                cos th):real^2^2)} /\ det t IN
                                real_interval[&1,exp(&2)]})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^2^2` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ORBELL_CENT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cen") THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ORBELL_ELL_INVERTIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(det(x:real^2^2) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM INVERTIBLE_DET_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `matrix_inv(x:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th)
    (--(r * sin th)) (r * cos th):real^2^2) ** x IN (general_linear_topology
    real_ring euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec
    0)})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_REAL_SUPPORT_IN_CLOSURE THEN
    ASM_REWRITE_TAC[INVERTIBLE_MATRIX_MUL; INVERTIBLE_MATRIX_INV];
    ALL_TAC] THEN
  ABBREV_TAC `nn = (x:real^2^2)$1$1 pow 2 + x$2$1 pow 2` THEN
  SUBGOAL_THEN `&0 < nn` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(a = &0) ==> &0 < a`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
      REWRITE_TAC[REAL_SOS_EQ_0] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(det(x:real^2^2) = &0)` THEN
      ASM_REWRITE_TAC[DET_2] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?cc. &0 < cc /\ cc pow 2 * nn = det(x:real^2^2) pow 2`
  (X_CHOOSE_THEN `cc:real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `sqrt(det(x:real^2^2) pow 2 / nn)` THEN
    SUBGOAL_THEN `&0 < det(x:real^2^2) pow 2 / nn` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[REAL_LT_POW_2];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < nn` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `vector[vector[cc; &0]; vector[-- &0; cc]]:real^2^2` THEN
  CONJ_TAC THENL
   [USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXISTS_TAC [`cc:real`; `&0`] THEN
    REWRITE_TAC[REAL_SOS_EQ_0] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^2^2` THEN
  USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `x2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `&0 < x1 pow 2 + x2 pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(a = &0) ==> &0 < a`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `matrix_inv((vector[vector[x1; x2]; vector[--x2; x1]]:real^2^2) **
     (x:real^2^2)) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r
     * cos th):real^2^2) ** ((vector[vector[x1; x2]; vector[--x2;
     x1]]:real^2^2) ** x) =
    matrix_inv x ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r *
      cos th):real^2^2) ** x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CR_ORBELL_CONJ_LMUL THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[INVERTIBLE_DET_NZ; CR_ORBELL_TORUS_DET] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC CR_ORBELL_TORUS_COMM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CR_ORBELL_TORUS_SCALE; CR_ORBELL_TORUS_MUL;
                  CR_ORBELL_TORUS_DET; IN_REAL_INTERVAL;
                  INVERTIBLE_MATRIX_MUL; INVERTIBLE_DET_NZ; REAL_ENTIRE] THEN
  SUBGOAL_THEN
   `?y1 y2. ~(y1 pow 2 + y2 pow 2 = &0) /\
            (vector[vector[cc * x1; cc * x2]; vector[--(cc * x2); cc * x1]]
             :real^2^2) =
            vector[vector[y1; y2]; vector[--y2; y1]]`
   (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXISTS_TAC [`cc * x1:real`; `cc * x2:real`] THEN
    REWRITE_TAC[REAL_SOS_EQ_0; REAL_ENTIRE] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    UNDISCH_TAC `~(x1 pow 2 + x2 pow 2 = &0)` THEN
    REWRITE_TAC[REAL_SOS_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((x1 pow 2 + x2 pow 2) * det(x:real^2^2)) pow 2 =
    (cc pow 2 * (x1 pow 2 + x2 pow 2)) * ((x1 pow 2 + x2 pow 2) * nn)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `cc pow 2 * nn = det(x:real^2^2) pow 2` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(x1 pow 2 + x2 pow 2) * nn`;
                `cc pow 2 * (x1 pow 2 + x2 pow 2)`; `exp(&2)`]
    CR_ORBELL_RATIO_ALGEBRA) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    (* the determinant of a t is (cc^2 + 0^2) (x1^2 + x2^2) by now *)
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_ADD_RID]]);;

(* The section function of the elliptic case.                                *)
let CR_ORBELL_SECTION = prove
 (`!(f:real^2^2->complex) r th nu.
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of {x |
       ~((f:real^2^2->complex) x = vec 0)}) /\ &0 < r /\ ~(sin th = &0) /\
     haar_measure (subgroup_generated (general_linear_group real_ring)
       (group_centralizer (general_linear_group real_ring) {(ring_mat2 (r * cos
       th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2)}))
                  (subtopology (general_linear_topology real_ring
                    euclideanreal) (group_centralizer (general_linear_group
                    real_ring) {(ring_mat2 (r * cos th) (r * sin th) (--(r *
                    sin th)) (r * cos th):real^2^2)})) nu
     ==> section_fn_on (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) (ring_mat2 (r * cos
       th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) nu f
           (\x. if x IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2
             <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1
             pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th)
             (--(r * sin th)) (r * cos th):real^2^2) ** g IN
             (general_linear_topology real_ring euclideanreal closure_of {x |
             ~((f:real^2^2->complex) x = vec 0)})} then inv(measure_value nu
             {t:real^2^2 | t IN group_centralizer (general_linear_group
             real_ring) {(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
             (r * cos th):real^2^2)} /\ det t IN real_interval[&1,exp(&2)]})
             else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SECTION_FN_ON_TWISTED] THEN
  MATCH_MP_TAC TWISTED_SECTION_FN_ON_INDICATOR THEN
  EXISTS_TAC `group_centralizer (general_linear_group real_ring) {(ring_mat2 (r
    * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2)}` THEN
  MP_TAC(SPECL [`r:real`; `th:real`; `nu:(real^2^2)measure_space`]
    CR_ORBELL_BOX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HAUSDORFF_SPACE_GL2_REAL; SUBGROUP_GROUP_CENTRALIZER] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_ORBELL_SECTION_COMPACT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC CR_ORBELL_FIBRE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* F. The compact set in the two elliptic charts; the functions of the       *)
(* definition of elliptic_transform.                                         *)
(* ------------------------------------------------------------------------- *)

(* In the chart rho rot(al) [[y,x],[0,1]]^-1 the set Z is "rho in [1,e]".    *)
let CR_ORBELL_CHART_ZE_POS = prove
 (`!(f:real^2^2->complex) r th (p:real^4).
     &0 < p$1 /\ &0 < p$3
     ==> ((vector[vector[p$1 * cos(p$2) / p$3; p$1 * sin(p$2) - p$1 * cos(p$2)
       * p$4 / p$3]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * cos(p$2) + p$1 *
       sin(p$2) * p$4 / p$3]]:real^2^2) IN {g:real^2^2 | invertible g /\ g$1$1
       pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1
       pow 2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin
       th) (--(r * sin th)) (r * cos th):real^2^2) ** g IN
       (general_linear_topology real_ring euclideanreal closure_of {x |
       ~((f:real^2^2->complex) x = vec 0)})} <=>
          &1 <= p$1 /\ p$1 <= exp(&1) /\
          (ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) ** (ring_mat2 (r
            * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) **
            matrix_inv (ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) IN
            (general_linear_topology real_ring euclideanreal closure_of {x |
            ~((f:real^2^2->complex) x = vec 0)}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`; `p:real^4`] CR_ORBELL_CHART_POS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[INVERTIBLE_DET_NZ] THEN
  SUBGOAL_THEN
   `&0 < (p:real^4)$1 pow 2 / p$3 pow 2 /\ ~(p$1 pow 2 / p$3 = &0) /\
    (p$1 pow 2 / p$3) pow 2 = p$1 pow 2 * (p$1 pow 2 / p$3 pow 2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT];
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT];
      UNDISCH_TAC `&0 < (p:real^4)$3` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CR_ORBELL_RATIO_ALGEBRA; CR_ORBELL_SQUARE_BOUNDS]);;

let CR_ORBELL_CHART_ZE_NEG = prove
 (`!(f:real^2^2->complex) r th (p:real^4).
     &0 < p$1 /\ &0 < p$3
     ==> ((vector[vector[p$1 * cos(p$2) / p$3; --(p$1 * cos(p$2) * p$4 / p$3) -
       p$1 * sin(p$2)]; vector[--(p$1 * sin(p$2)) / p$3; p$1 * sin(p$2) * p$4 /
       p$3 - p$1 * cos(p$2)]]:real^2^2) IN {g:real^2^2 | invertible g /\ g$1$1
       pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1
       pow 2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin
       th) (--(r * sin th)) (r * cos th):real^2^2) ** g IN
       (general_linear_topology real_ring euclideanreal closure_of {x |
       ~((f:real^2^2->complex) x = vec 0)})} <=>
          &1 <= p$1 /\ p$1 <= exp(&1) /\
          (ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) ** (ring_mat2 (r
            * cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
            cos(--th)):real^2^2) ** matrix_inv (ring_mat2 ((p:real^4)$3) (p$4)
            (&0) (&1):real^2^2) IN (general_linear_topology real_ring
            euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec
            0)}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`; `p:real^4`] CR_ORBELL_CHART_NEG) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[INVERTIBLE_DET_NZ] THEN
  SUBGOAL_THEN
   `&0 < (p:real^4)$1 pow 2 / p$3 pow 2 /\ ~(--(p$1 pow 2 / p$3) = &0) /\
    (--(p$1 pow 2 / p$3)) pow 2 = p$1 pow 2 * (p$1 pow 2 / p$3 pow 2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT];
      REWRITE_TAC[REAL_NEG_EQ_0] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT];
      UNDISCH_TAC `&0 < (p:real^4)$3` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CR_ORBELL_RATIO_ALGEBRA; CR_ORBELL_SQUARE_BOUNDS]);;

(* Bounds for y and x from bounds for two entries e12, e21 of the slice      *)
(* matrix: e21 y = -(r sin t), e12 y = (r sin t) (x^2 + y^2).                *)
let CR_ORBELL_SLICE_ALGEBRA = prove
 (`!kk bd y x e21 e12.
     &0 < kk /\ &0 < bd /\ &0 < y /\
     abs e21 <= bd /\ abs e12 <= bd /\
     abs(e21 * y) = kk /\ abs(e12 * y) = kk * (x pow 2 + y pow 2)
     ==> kk / bd <= y /\ y <= bd / kk /\ abs x <= bd / kk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `kk <= bd * y /\ kk * (x pow 2 + y pow 2) <= bd * y`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`abs e21`; `bd:real`; `y:real`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`abs e12`; `bd:real`; `y:real`] REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `abs(e21 * y) = kk` THEN
    UNDISCH_TAC `abs(e12 * y) = kk * (x pow 2 + y pow 2)` THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= kk * x pow 2 /\ &0 <= kk * y pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `kk * y <= bd` ASSUME_TAC THENL
   [MP_TAC(SPECL [`kk * y`; `bd:real`; `y:real`] REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `kk * (x pow 2 + y pow 2) <= bd * y` THEN
    UNDISCH_TAC `&0 <= kk * x pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `kk <= bd * y` THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    UNDISCH_TAC `kk * y <= bd` THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[ARITH_EQ; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN
    MP_TAC(SPECL [`kk:real`; `kk * x pow 2`; `bd * y`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`bd:real`; `kk * y`; `bd:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `kk * (x pow 2 + y pow 2) <= bd * y` THEN
    UNDISCH_TAC `&0 <= kk * y pow 2` THEN REAL_ARITH_TAC]);;

let CR_ORBELL_SLICE_BOUNDS = prove
 (`!r t bd y x.
     &0 < r /\ ~(sin t = &0) /\ &0 < bd /\ &0 < y /\
     abs((ring_mat2 y x (&0) (&1) ** (ring_mat2 (r * cos t) (r * sin t) (--(r *
       sin t)) (r * cos t):real^2^2) **
          matrix_inv(ring_mat2 y x (&0) (&1)))$1$2) <= bd /\
     abs((ring_mat2 y x (&0) (&1) ** (ring_mat2 (r * cos t) (r * sin t) (--(r *
       sin t)) (r * cos t):real^2^2) **
          matrix_inv(ring_mat2 y x (&0) (&1)))$2$1) <= bd
     ==> abs(r * sin t) / bd <= y /\ y <= bd / abs(r * sin t) /\
         abs x <= bd / abs(r * sin t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `t:real`; `y:real`; `x:real`]
    CR_ORBELL_SLICE_MAT2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; RING_MAT2_COMPONENT])) THEN
  MATCH_MP_TAC CR_ORBELL_SLICE_ALGEBRA THEN
  MAP_EVERY EXISTS_TAC
   [`--(r * sin t) / y`; `(r * sin t) * (x pow 2 + y pow 2) / y`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(--(r * sin t) / y) * y = --(r * sin t) /\
    ((r * sin t) * (x pow 2 + y pow 2) / y) * y =
    (r * sin t) * (x pow 2 + y pow 2)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_ABS_NZ; REAL_ENTIRE] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    REWRITE_TAC[REAL_ABS_NEG];
    GEN_REWRITE_TAC LAND_CONV [REAL_ABS_MUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_LE_POW_2]]);;

(* Continuity of the function of the definition of elliptic_transform on a   *)
(* set of points with positive first coordinate.                             *)
let CR_ORBELL_SLICE_CONTINUOUS = prove
 (`!(f:real^2^2->complex) r t (s:real^2->bool).
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       f /\ &0 < r /\
     (!z:real^2. z IN s ==> &0 < z$1)
     ==> continuous_map (subtopology euclidean s,euclidean)
           (\z:real^2. inv(z$1 pow 2) % f (ring_mat2 ((z:real^2)$1) (z$2) (&0)
             (&1) ** (ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r *
             cos t):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0)
             (&1)):real^2^2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:real^2. z IN s ==> ~(z$1 = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology euclidean (s:real^2->bool),euclideanreal)
                   (\z:real^2. z$1) /\
    continuous_map (subtopology euclidean (s:real^2->bool),euclideanreal)
                   (\z:real^2. z$2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; REAL_POW_EQ_0]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology real_ring
    euclideanreal:(real^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\z:real^2. vector[vector[r * cos t - (r * sin t) * z$2 / z$1;
                             (r * sin t) * (z$2 pow 2 + z$1 pow 2) / z$1];
                      vector[--(r * sin t) / z$1;
                             r * cos t + (r * sin t) * z$2 / z$1]]
               :real^2^2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
    X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CR_ORBELL_SLICE_MAT2] THEN
    REWRITE_TAC[RING_MAT2_REAL_VECTOR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subtopology euclidean (s:real^2->bool)`;
    `\z:real^2. vector[r * cos t - (r * sin t) * z$2 / z$1;
                       (r * sin t) * (z$2 pow 2 + z$1 pow 2) / z$1;
                       --(r * sin t) / z$1;
                       r * cos t + (r * sin t) * z$2 / z$1]:real^4`]
   CONTINUOUS_MAP_REAL4_INTO_GL2) THEN
  REWRITE_TAC[VECTOR_4; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
                VECTOR_4] THEN
    CR_ORBELL_CONT_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY];
    X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
    SUBGOAL_THEN `~((z:real^2)$1 = &0) /\ ~(r = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; CONV_TAC REAL_FIELD]]);;

(* The function (y,x) |-> f([[y,x],[0,1]] (r rot t) [[y,x],[0,1]]^-1) / y^2  *)
(* on y > 0, extended by 0, is absolutely integrable: it is continuous with  *)
(* compact support in y > 0.                                                 *)
let CR_ORBELL_SLICE_INTEGRABLE = prove
 (`!(f:real^2^2->complex) r t.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       (f:real^2^2->complex) /\ compact_in (general_linear_topology real_ring
       euclideanreal) (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)}) /\ &0 < r /\ ~(sin
       t = &0)
     ==> (\z:real^2. if &0 < z$1 then inv(z$1 pow 2) % (f:real^2^2->complex)
       (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) ** (ring_mat2 (r * cos t) (r *
       sin t) (--(r * sin t)) (r * cos t):real^2^2) ** matrix_inv(ring_mat2
       (z$1) (z$2) (&0) (&1)):real^2^2) else vec 0) absolutely_integrable_on
       (:real^2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `bd:real` STRIP_ASSUME_TAC o
    MATCH_MP COMPACT_IN_GL2_REAL_ENTRY_BOUND) THEN
  SUBGOAL_THEN `&0 < abs(r * sin t)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_ABS_NZ; REAL_ENTIRE] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `kk = abs(r * sin t)` THEN
  SUBGOAL_THEN `&0 < kk / bd` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(\z:real^2. if &0 < z$1 then inv(z$1 pow 2) % (f:real^2^2->complex)
     (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) ** (ring_mat2 (r * cos t) (r *
     sin t) (--(r * sin t)) (r * cos t):real^2^2) ** matrix_inv(ring_mat2 (z$1)
     (z$2) (&0) (&1)):real^2^2) else vec 0)`;
    `vector[kk / bd; --(bd / kk)]:real^2`;
    `vector[bd / kk; bd / kk]:real^2`]
   ABSOLUTELY_INTEGRABLE_COMPACT_SUPPORT_INTERVAL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `!z:real^2. z IN interval[vector[kk / bd; --(bd / kk)],
                             vector[bd / kk; bd / kk]]
               ==> &0 < z$1`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `kk / bd <= (z:real^2)$1` THEN
    UNDISCH_TAC `&0 < kk / bd` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\z:real^2. inv(z$1 pow 2) % (f:real^2^2->complex) (ring_mat2
      ((z:real^2)$1) (z$2) (&0) (&1) ** (ring_mat2 (r * cos t) (r * sin t)
      (--(r * sin t)) (r * cos t):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2)
      (&0) (&1)):real^2^2)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CR_ORBELL_SLICE_CONTINUOUS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^2` THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  DISCH_THEN(LABEL_TAC "out") THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1)
    ** (ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t):real^2^2)
    ** matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2) = vec 0`
   (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) ** (ring_mat2 (r *
    cos t) (r * sin t) (--(r * sin t)) (r * cos t):real^2^2) **
    matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2) IN
    (general_linear_topology real_ring euclideanreal closure_of {x |
    ~((f:real^2^2->complex) x = vec 0)})` ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_REAL_SUPPORT_IN_CLOSURE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CR_ORBELL_SLICE_INVERTIBLE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
    (ring_mat2 (r * cos t) (r * sin t) (--(r * sin t)) (r * cos t):real^2^2) **
    matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2)` o check (is_forall o
    concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `t:real`; `bd:real`; `(z:real^2)$1`;
                `(z:real^2)$2`] CR_ORBELL_SLICE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "out" MP_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* G. The integral over the image of an elliptic chart.                      *)
(* ------------------------------------------------------------------------- *)

let CR_ORBELL_IN_DD = prove
 (`!p:real^4. p IN {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 *
   pi} <=>
              &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi`,
  REWRITE_TAC[IN_ELIM_THM]);;

let CR_ORBELL_DET_VECTOR4 = prove
 (`!x:real^4. det(vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) =
              x$1 * x$4 - x$2 * x$3`,
  REWRITE_TAC[DET_2; VECTOR_2]);;

(* A chart g on the domain of the elliptic charts under which the integrand  *)
(* fv becomes the product of [1 <= p1 <= e] / p1 and a function hh of        *)
(* (p3,p4): the integral of fv over the image of the chart.                  *)
let CR_ORBELL_CHART_TRANSFER = prove
 (`!(g:real^4->real^4) (g':real^4->real^4->real^4) (fv:real^4->complex)
    (hh:real^2->complex).
     (!x. x IN {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi}
       ==> (g has_derivative g' x) (at x)) /\
     (!x y. x IN {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi}
       /\ y IN {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi}
       /\ g x = g y ==> x = y) /\
     hh absolutely_integrable_on (:real^2) /\
     (!z:real^2. z$1 <= &0 ==> hh z = vec 0) /\
     (!p. p IN {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi}
          ==> abs(det(matrix(g' p))) % fv(g p) =
              (if &1 <= p$1 /\ p$1 <= exp(&1) then inv(p$1) else &0) %
              hh(vector[p$3; p$4]))
     ==> fv absolutely_integrable_on IMAGE g {p:real^4 | &0 < p$1 /\ &0 < p$3
       /\ &0 < p$2 /\ p$2 < &2 * pi} /\
         integral (IMAGE g {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2
           < &2 * pi}) fv = (&2 * pi) % integral (:real^2) hh`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "der") (CONJUNCTS_THEN2
   (LABEL_TAC "inj") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "hz") (LABEL_TAC "pt"))))) THEN
  SUBGOAL_THEN `lebesgue_measurable {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 <
    p$2 /\ p$2 < &2 * pi}` ASSUME_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    SUBGOAL_THEN
     `{p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi} =
      {p:real^4 | p$1 > &0} INTER {p:real^4 | p$3 > &0} INTER
      {p:real^4 | p$2 > &0} INTER {p:real^4 | p$2 < &2 * pi}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC CR_ORBELL_POLAR_BOX THEN
  MP_TAC(ISPECL
   [`\x:real^2. (if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1) else &0) *
                (if &0 < x$2 /\ x$2 < &2 * pi then &1 else &0)`;
    `hh:real^2->complex`] REAL4_HAS_INTEGRAL_PRODUCT) THEN
  MP_TAC(ISPECL
   [`\x:real^2. (if &1 <= x$1 /\ x$1 <= exp(&1) then inv(x$1) else &0) *
                (if &0 < x$2 /\ x$2 < &2 * pi then &1 else &0)`;
    `hh:real^2->complex`] REAL4_ABSOLUTELY_INTEGRABLE_PRODUCT) THEN
  ASM_REWRITE_TAC[VECTOR_2; LIFT_DROP] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p:real^4.
      (if p IN {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi}
       then abs(det(matrix((g':real^4->real^4->real^4) p))) %
            (fv:real^4->complex)((g:real^4->real^4) p)
       else vec 0) =
      ((if &1 <= p$1 /\ p$1 <= exp(&1) then inv(p$1) else &0) *
       (if &0 < p$2 /\ p$2 < &2 * pi then &1 else &0)) %
      (hh:real^2->complex)(vector[p$3; p$4])`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:real^4` THEN COND_CASES_TAC THENL
     [REMOVE_THEN "pt" (MP_TAC o SPEC `p:real^4`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CR_ORBELL_IN_DD]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RID];
      FIRST_X_ASSUM(ASSUME_TAC o
        GEN_REWRITE_RULE RAND_CONV [CR_ORBELL_IN_DD]) THEN
      ASM_CASES_TAC `&0 < (p:real^4)$3` THENL
       [ASM_CASES_TAC `&0 < (p:real^4)$2 /\ p$2 < &2 * pi` THENL
         [SUBGOAL_THEN `~(&1 <= (p:real^4)$1 /\ p$1 <= exp(&1))`
           (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; VECTOR_MUL_LZERO]) THEN
          CR_ORBELL_ARITH_TAC;
          ASM_REWRITE_TAC[REAL_MUL_RZERO; VECTOR_MUL_LZERO]];
        USE_THEN "hz" (MP_TAC o SPEC `vector[(p:real^4)$3; p$4]:real^2`) THEN
        REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
         [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fv:real^4->complex`; `g:real^4->real^4`;
    `g':real^4->real^4->real^4`; `{p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2
      /\ p$2 < &2 * pi}`;
    `(&2 * pi) % integral (:real^2) (hh:real^2->complex)`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^4` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
    USE_THEN "der" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    ASM_REWRITE_TAC[]]);;

(* The integrand of the section function over the images of the two charts.  *)
let CR_ORBELL_HALF_POS = prove
 (`!(f:real^2^2->complex) r th kap.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       (f:real^2^2->complex) /\ compact_in (general_linear_topology real_ring
       euclideanreal) (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)}) /\ &0 < r /\ ~(sin
       th = &0)
     ==> (\x:real^4. inv((x$1 * x$4 - x$2 * x$3) pow 2) % ((if
       (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) IN {g:real^2^2 |
       invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2
       <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2
       (r * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g
       IN (general_linear_topology real_ring euclideanreal closure_of {x |
       ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
       (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2]; vector[x$3;
       x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
       (r * cos th):real^2^2) ** (vector[vector[x$1; x$2]; vector[x$3;
       x$4]]:real^2^2)))) absolutely_integrable_on IMAGE (\x:real^4. vector[x$1
       * cos(x$2) / x$3; x$1 * sin(x$2) - x$1 * cos(x$2) * x$4 / x$3; --(x$1 *
       sin(x$2)) / x$3; x$1 * cos(x$2) + x$1 * sin(x$2) * x$4 / x$3]:real^4)
       {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi} /\
         integral (IMAGE (\x:real^4. vector[x$1 * cos(x$2) / x$3; x$1 *
           sin(x$2) - x$1 * cos(x$2) * x$4 / x$3; --(x$1 * sin(x$2)) / x$3; x$1
           * cos(x$2) + x$1 * sin(x$2) * x$4 / x$3]:real^4) {p:real^4 | &0 <
           p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi}) (\x:real^4. inv((x$1
           * x$4 - x$2 * x$3) pow 2) % ((if (vector[vector[x$1; x$2];
           vector[x$3; x$4]]:real^2^2) IN {g:real^2^2 | invertible g /\ g$1$1
           pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) *
           (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos
           th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g IN
           (general_linear_topology real_ring euclideanreal closure_of {x |
           ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
           (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2];
           vector[x$3; x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th)
           (--(r * sin th)) (r * cos th):real^2^2) ** (vector[vector[x$1; x$2];
           vector[x$3; x$4]]:real^2^2)))) =
         (&2 * pi) % integral (:real^2) (\z:real^2. kap % (if &0 < z$1 then
           inv(z$1 pow 2) % (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1)
           (z$2) (&0) (&1) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin
           th)) (r * cos th):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0)
           (&1)):real^2^2) else vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`]
    CR_ORBELL_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(\x:real^4. vector[x$1 * cos(x$2) / x$3; x$1 * sin(x$2) - x$1 * cos(x$2) *
     x$4 / x$3; --(x$1 * sin(x$2)) / x$3; x$1 * cos(x$2) + x$1 * sin(x$2) * x$4
     / x$3]:real^4)`; `(\p:real^4. \h:real^4. (vector [vector[cos(p$2) / p$3;
     --(p$1 * sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3 pow 2; &0];
     vector[sin(p$2) - cos(p$2) * p$4 / p$3; p$1 * cos(p$2) + p$1 * sin(p$2) *
     p$4 / p$3; p$1 * cos(p$2) * p$4 / p$3 pow 2; --(p$1 * cos(p$2)) / p$3];
     vector[--(sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3; p$1 * sin(p$2) / p$3
     pow 2; &0]; vector[cos(p$2) + sin(p$2) * p$4 / p$3; --(p$1 * sin(p$2)) +
     p$1 * cos(p$2) * p$4 / p$3; --(p$1 * sin(p$2) * p$4) / p$3 pow 2; p$1 *
     sin(p$2) / p$3]] :real^4^4) ** h)`; `(\x:real^4. inv((x$1 * x$4 - x$2 *
     x$3) pow 2) % ((if (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
     IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2
     /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g **
     (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
     th):real^2^2) ** g IN (general_linear_topology real_ring euclideanreal
     closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
     (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2]; vector[x$3;
     x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
     (r * cos th):real^2^2) ** (vector[vector[x$1; x$2]; vector[x$3;
     x$4]]:real^2^2))))`; `(\z:real^2. kap % (if &0 < z$1 then inv(z$1 pow 2) %
     (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
     (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
     th):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2)
     else vec 0))`]
   CR_ORBELL_CHART_TRANSFER) THEN
  REWRITE_TAC[CR_ORBELL_IN_DD; VECTOR_4; VECTOR_2] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ELLIPTIC_PRODUCT_REAL4_HAS_DERIVATIVE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    MATCH_ACCEPT_TAC ELLIPTIC_PRODUCT_REAL4_INJECTIVE;
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 < (z:real^2)$1)`
     (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `p:real^4` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ELLIPTIC_PRODUCT_REAL4_DET; REAL_LT_IMP_NZ] THEN
  MP_TAC(REWRITE_RULE[DET_2; VECTOR_2]
   (SPECL [`r:real`; `th:real`; `p:real^4`] CR_ORBELL_CHART_POS)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`; `p:real^4`]
    CR_ORBELL_CHART_ZE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC
   `(f:real^2^2->complex)((ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2)
     ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
     th):real^2^2) ** matrix_inv (ring_mat2 ((p:real^4)$3) (p$4) (&0)
     (&1):real^2^2)) = vec 0`
  THENL [ASM_REWRITE_TAC[VECTOR_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) **
    (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
    th):real^2^2) ** matrix_inv (ring_mat2 ((p:real^4)$3) (p$4) (&0)
    (&1):real^2^2) IN (general_linear_topology real_ring euclideanreal
    closure_of {x | ~((f:real^2^2->complex) x = vec 0)})` ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_REAL_SUPPORT_IN_CLOSURE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CR_ORBELL_SLICE_INVERTIBLE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_MUL_RZERO; VECTOR_MUL_ASSOC;
              REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `abs((p:real^4)$1 pow 3 / p$3 pow 4) = p$1 pow 3 / p$3 pow 4`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < (p:real^4)$1` THEN UNDISCH_TAC `&0 < (p:real^4)$3` THEN
  CONV_TAC REAL_FIELD);;

let CR_ORBELL_HALF_NEG = prove
 (`!(f:real^2^2->complex) r th kap.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       (f:real^2^2->complex) /\ compact_in (general_linear_topology real_ring
       euclideanreal) (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)}) /\ &0 < r /\ ~(sin
       th = &0)
     ==> (\x:real^4. inv((x$1 * x$4 - x$2 * x$3) pow 2) % ((if
       (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) IN {g:real^2^2 |
       invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2
       <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2
       (r * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g
       IN (general_linear_topology real_ring euclideanreal closure_of {x |
       ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
       (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2]; vector[x$3;
       x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
       (r * cos th):real^2^2) ** (vector[vector[x$1; x$2]; vector[x$3;
       x$4]]:real^2^2)))) absolutely_integrable_on IMAGE (\x:real^4. vector[x$1
       * cos(x$2) / x$3; --(x$1 * cos(x$2) * x$4 / x$3) - x$1 * sin(x$2);
       --(x$1 * sin(x$2)) / x$3; x$1 * sin(x$2) * x$4 / x$3 - x$1 *
       cos(x$2)]:real^4) {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 <
       &2 * pi} /\
         integral (IMAGE (\x:real^4. vector[x$1 * cos(x$2) / x$3; --(x$1 *
           cos(x$2) * x$4 / x$3) - x$1 * sin(x$2); --(x$1 * sin(x$2)) / x$3;
           x$1 * sin(x$2) * x$4 / x$3 - x$1 * cos(x$2)]:real^4) {p:real^4 | &0
           < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi}) (\x:real^4.
           inv((x$1 * x$4 - x$2 * x$3) pow 2) % ((if (vector[vector[x$1; x$2];
           vector[x$3; x$4]]:real^2^2) IN {g:real^2^2 | invertible g /\ g$1$1
           pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) *
           (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos
           th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g IN
           (general_linear_topology real_ring euclideanreal closure_of {x |
           ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
           (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2];
           vector[x$3; x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th)
           (--(r * sin th)) (r * cos th):real^2^2) ** (vector[vector[x$1; x$2];
           vector[x$3; x$4]]:real^2^2)))) =
         (&2 * pi) % integral (:real^2) (\z:real^2. kap % (if &0 < z$1 then
           inv(z$1 pow 2) % (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1)
           (z$2) (&0) (&1) ** (ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r
           * sin(--th))) (r * cos(--th)):real^2^2) ** matrix_inv(ring_mat2
           (z$1) (z$2) (&0) (&1)):real^2^2) else vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(sin(--th) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SIN_NEG; REAL_NEG_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `--th:real`]
    CR_ORBELL_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(\x:real^4. vector[x$1 * cos(x$2) / x$3; --(x$1 * cos(x$2) * x$4 / x$3) -
     x$1 * sin(x$2); --(x$1 * sin(x$2)) / x$3; x$1 * sin(x$2) * x$4 / x$3 - x$1
     * cos(x$2)]:real^4)`; `(\p:real^4. \h:real^4. (vector [vector[cos(p$2) /
     p$3; --(p$1 * sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3 pow 2; &0];
     vector[--(cos(p$2) * p$4 / p$3) - sin(p$2); p$1 * sin(p$2) * p$4 / p$3 -
     p$1 * cos(p$2); p$1 * cos(p$2) * p$4 / p$3 pow 2; --(p$1 * cos(p$2) /
     p$3)]; vector[--(sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3; p$1 * sin(p$2)
     / p$3 pow 2; &0]; vector[sin(p$2) * p$4 / p$3 - cos(p$2); p$1 * cos(p$2) *
     p$4 / p$3 + p$1 * sin(p$2); --(p$1 * sin(p$2) * p$4) / p$3 pow 2; p$1 *
     sin(p$2) / p$3]] :real^4^4) ** h)`; `(\x:real^4. inv((x$1 * x$4 - x$2 *
     x$3) pow 2) % ((if (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
     IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2
     /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g **
     (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
     th):real^2^2) ** g IN (general_linear_topology real_ring euclideanreal
     closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
     (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2]; vector[x$3;
     x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
     (r * cos th):real^2^2) ** (vector[vector[x$1; x$2]; vector[x$3;
     x$4]]:real^2^2))))`; `(\z:real^2. kap % (if &0 < z$1 then inv(z$1 pow 2) %
     (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
     (ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
     cos(--th)):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0)
     (&1)):real^2^2) else vec 0))`]
   CR_ORBELL_CHART_TRANSFER) THEN
  REWRITE_TAC[CR_ORBELL_IN_DD; VECTOR_4; VECTOR_2] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ELLIPTIC_PRODUCT_NEG_REAL4_HAS_DERIVATIVE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    MATCH_ACCEPT_TAC ELLIPTIC_PRODUCT_NEG_REAL4_INJECTIVE;
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 < (z:real^2)$1)`
     (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `p:real^4` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ELLIPTIC_PRODUCT_NEG_REAL4_DET; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[REAL_ABS_NEG] THEN
  MP_TAC(REWRITE_RULE[DET_2; VECTOR_2]
   (SPECL [`r:real`; `th:real`; `p:real^4`] CR_ORBELL_CHART_NEG)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`; `p:real^4`]
    CR_ORBELL_CHART_ZE_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC
   `(f:real^2^2->complex)((ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2)
     ** (ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
     cos(--th)):real^2^2) ** matrix_inv (ring_mat2 ((p:real^4)$3) (p$4) (&0)
     (&1):real^2^2)) = vec 0`
  THENL [ASM_REWRITE_TAC[VECTOR_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 ((p:real^4)$3) (p$4) (&0) (&1):real^2^2) **
    (ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
    cos(--th)):real^2^2) ** matrix_inv (ring_mat2 ((p:real^4)$3) (p$4) (&0)
    (&1):real^2^2) IN (general_linear_topology real_ring euclideanreal
    closure_of {x | ~((f:real^2^2->complex) x = vec 0)})` ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_REAL_SUPPORT_IN_CLOSURE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CR_ORBELL_SLICE_INVERTIBLE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_MUL_RZERO; VECTOR_MUL_ASSOC;
              REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `abs((p:real^4)$1 pow 3 / p$3 pow 4) = p$1 pow 3 / p$3 pow 4`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < (p:real^4)$1` THEN UNDISCH_TAC `&0 < (p:real^4)$3` THEN
  CONV_TAC REAL_FIELD);;

(* The elliptic transform as the sum of two integrals over real^2.           *)
let CR_ORBELL_ELLIPTIC_TRANSFORM = prove
 (`!(f:real^2^2->complex) r th.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       (f:real^2^2->complex) /\ compact_in (general_linear_topology real_ring
       euclideanreal) (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)}) /\ &0 < r /\ ~(sin
       th = &0)
     ==> elliptic_transform f r th =
         Cx(&4 * sin th pow 2) *
         (integral (:real^2) (\z:real^2. if &0 < z$1 then inv(z$1 pow 2) %
           (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
           (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
           th):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0)
           (&1)):real^2^2) else vec 0) + integral (:real^2) (\z:real^2. if &0 <
           z$1 then inv(z$1 pow 2) % (f:real^2^2->complex) (ring_mat2
           ((z:real^2)$1) (z$2) (&0) (&1) ** (ring_mat2 (r * cos(--th)) (r *
           sin(--th)) (--(r * sin(--th))) (r * cos(--th)):real^2^2) **
           matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2) else vec 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(sin(--th) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SIN_NEG; REAL_NEG_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `--th:real`]
    CR_ORBELL_SLICE_INTEGRABLE) THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`]
    CR_ORBELL_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[elliptic_transform] THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `\z:real^2. (\z:real^2. if &0 < z$1 then inv(z$1 pow 2) %
    (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
    (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
    th):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2) else
    vec 0) z + (\z:real^2. if &0 < z$1 then inv(z$1 pow 2) %
    (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
    (ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
    cos(--th)):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0)
    (&1)):real^2^2) else vec 0) z`
    REAL2_FUBINI_ABSOLUTELY_INTEGRABLE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT2) THEN
  MP_TAC(ISPECL [`(\z:real^2. if &0 < z$1 then inv(z$1 pow 2) %
    (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
    (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
    th):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2) else
    vec 0)`; `(\z:real^2. if &0 < z$1 then inv(z$1 pow 2) %
    (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
    (ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
    cos(--th)):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0)
    (&1)):real^2^2) else vec 0)`; `(:real^2)`] INTEGRAL_ADD) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN
  X_GEN_TAC `y:real^1` THEN REWRITE_TAC[VECTOR_2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_INV; CX_POW; complex_div] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[VECTOR_ADD_LID; INTEGRAL_0]]);;

(* ------------------------------------------------------------------------- *)
(* H. The value of the integral of the section function and the theorem.     *)
(* ------------------------------------------------------------------------- *)

(* The integral of the explicit section function against a measure with      *)
(* Lebesgue density c det^-2.                                                *)
let CR_ORBELL_VALUE = prove
 (`!(f:real^2^2->complex) (mu:(real^2^2)measure_space) r th kap c.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       (f:real^2^2->complex) /\ compact_in (general_linear_topology real_ring
       euclideanreal) (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)}) /\ &0 < r /\ ~(sin
       th = &0) /\ (!fq:real^2^2->complex. borel_measurable_map
       (general_linear_topology real_ring euclideanreal,euclidean) fq ==>
       (measure_integrable mu fq <=> measure_integrable (restrict_measure
       lebesgue_measure {x:real^4 | ~(det(vector[vector[x$1; x$2]; vector[x$3;
       x$4]]:real^2^2) = &0)}) (\x:real^4. inv(det(vector[vector[x$1; x$2];
       vector[x$3; x$4]]:real^2^2) pow 2) % fq(vector[vector[x$1; x$2];
       vector[x$3; x$4]]))) /\ measure_integral mu fq = c % measure_integral
       (restrict_measure lebesgue_measure {x:real^4 | ~(det(vector[vector[x$1;
       x$2]; vector[x$3; x$4]]:real^2^2) = &0)}) (\x:real^4.
       inv(det(vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) pow 2) %
       fq(vector[vector[x$1; x$2]; vector[x$3; x$4]])))
     ==> measure_integral mu
           (\g:real^2^2. (if g IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 +
             g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow
             2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r *
             sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g IN
             (general_linear_topology real_ring euclideanreal closure_of {x |
             ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
                         f(matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th)
                           (--(r * sin th)) (r * cos th):real^2^2) ** g)) =
         Cx(&2 * pi * c * kap) * elliptic_transform f r th /
         Cx(&4 * sin th pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dens"))))) THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ORBELL_ELL_INVERTIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(sin(--th) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SIN_NEG; REAL_NEG_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_measurable_map (general_linear_topology real_ring
     euclideanreal,euclidean)
      (\g:real^2^2. (if g IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1
        pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1
        pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th) (--(r *
        sin th)) (r * cos th):real^2^2) ** g IN (general_linear_topology
        real_ring euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec
        0)})} then kap else &0) %
                    (f:real^2^2->complex)(matrix_inv g ** (ring_mat2 (r * cos
                      th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2)
                      ** g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_VECTOR_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_INDICATOR_REAL THEN
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      REWRITE_TAC[HAUSDORFF_SPACE_GL2_REAL] THEN
      MATCH_MP_TAC CR_ORBELL_SECTION_COMPACT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONJ_CONTINUOUS_MAP_GL2_REAL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "dens" (MP_TAC o SPEC
   `\g:real^2^2. (if g IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow
     2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2)
     /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
     (r * cos th):real^2^2) ** g IN (general_linear_topology real_ring
     euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then
     kap else &0) %
                 (f:real^2^2->complex)(matrix_inv g ** (ring_mat2 (r * cos th)
                   (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g)`)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[CR_ORBELL_DET_VECTOR4] THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`; `kap:real`]
    CR_ORBELL_HALF_NEG) THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`; `kap:real`]
    CR_ORBELL_HALF_POS) THEN
  ASM_REWRITE_TAC[ELLIPTIC_PRODUCT_REAL4_IMAGE;
                  ELLIPTIC_PRODUCT_NEG_REAL4_IMAGE] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `negligible(({y:real^4 | &0 < y$1 * y$4 - y$2 * y$3 /\ ~(y$3 = &0 /\ &0 <
     y$1)} UNION {y:real^4 | y$1 * y$4 - y$2 * y$3 < &0 /\ ~(y$3 = &0 /\ &0 <
     y$1)}) DIFF {x:real^4 | ~(x$1 * x$4 - x$2 * x$3 = &0)} UNION {x:real^4 |
     ~(x$1 * x$4 - x$2 * x$3 = &0)} DIFF ({y:real^4 | &0 < y$1 * y$4 - y$2 *
     y$3 /\ ~(y$3 = &0 /\ &0 < y$1)} UNION {y:real^4 | y$1 * y$4 - y$2 * y$3 <
     &0 /\ ~(y$3 = &0 /\ &0 < y$1)}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{y:real^4 | y$3 = &0}` THEN
    REWRITE_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM] THEN
    GEN_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^4. inv((x$1 * x$4 - x$2 * x$3) pow 2) % ((if (vector[vector[x$1;
     x$2]; vector[x$3; x$4]]:real^2^2) IN {g:real^2^2 | invertible g /\ g$1$1
     pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow
     2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th)
     (--(r * sin th)) (r * cos th):real^2^2) ** g IN (general_linear_topology
     real_ring euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec
     0)})} then kap else &0) % (f:real^2^2->complex)(matrix_inv
     (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) ** (ring_mat2 (r *
     cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) **
     (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2))))
     absolutely_integrable_on {x:real^4 | ~(x$1 * x$4 - x$2 * x$3 = &0)} /\
    integral {x:real^4 | ~(x$1 * x$4 - x$2 * x$3 = &0)} (\x:real^4. inv((x$1 *
      x$4 - x$2 * x$3) pow 2) % ((if (vector[vector[x$1; x$2]; vector[x$3;
      x$4]]:real^2^2) IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow
      2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2)
      /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
      (r * cos th):real^2^2) ** g IN (general_linear_topology real_ring
      euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then
      kap else &0) % (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2];
      vector[x$3; x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r
      * sin th)) (r * cos th):real^2^2) ** (vector[vector[x$1; x$2];
      vector[x$3; x$4]]:real^2^2)))) = integral {y:real^4 | &0 < y$1 * y$4 -
      y$2 * y$3 /\ ~(y$3 = &0 /\ &0 < y$1)} (\x:real^4. inv((x$1 * x$4 - x$2 *
      x$3) pow 2) % ((if (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
      IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2
      /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g
      ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
      th):real^2^2) ** g IN (general_linear_topology real_ring euclideanreal
      closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
      (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2]; vector[x$3;
      x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
      (r * cos th):real^2^2) ** (vector[vector[x$1; x$2]; vector[x$3;
      x$4]]:real^2^2)))) + integral {y:real^4 | y$1 * y$4 - y$2 * y$3 < &0 /\
      ~(y$3 = &0 /\ &0 < y$1)} (\x:real^4. inv((x$1 * x$4 - x$2 * x$3) pow 2) %
      ((if (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) IN {g:real^2^2
      | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2
      <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r
      * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) ** g IN
      (general_linear_topology real_ring euclideanreal closure_of {x |
      ~((f:real^2^2->complex) x = vec 0)})} then kap else &0) %
      (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2]; vector[x$3;
      x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
      (r * cos th):real^2^2) ** (vector[vector[x$1; x$2]; vector[x$3;
      x$4]]:real^2^2))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_SPIKE_SET) THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_UNION THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `integral ({y:real^4 | &0 < y$1 * y$4 - y$2 * y$3 /\ ~(y$3 =
        &0 /\ &0 < y$1)} UNION {y:real^4 | y$1 * y$4 - y$2 * y$3 < &0 /\ ~(y$3
        = &0 /\ &0 < y$1)}) (\x:real^4. inv((x$1 * x$4 - x$2 * x$3) pow 2) %
        ((if (vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2) IN
        {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1 pow 2 <= det g pow 2
        /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow 2) /\ matrix_inv g
        ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
        th):real^2^2) ** g IN (general_linear_topology real_ring euclideanreal
        closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then kap else &0)
        % (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2];
        vector[x$3; x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th)
        (--(r * sin th)) (r * cos th):real^2^2) ** (vector[vector[x$1; x$2];
        vector[x$3; x$4]]:real^2^2))))` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC INTEGRAL_UNION THEN
        ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
        MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY]
         `(s:real^4->bool) = {} ==> negligible s`) THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        GEN_TAC THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lebesgue_measurable {x:real^4 | ~(x$1 * x$4 - x$2 * x$3 = &0)}`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    MATCH_MP_TAC OPEN_NONZERO_CONTINUOUS_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{x:real^4 | ~(x$1 * x$4 - x$2 * x$3 = &0)}`; `(\x:real^4.
    inv((x$1 * x$4 - x$2 * x$3) pow 2) % ((if (vector[vector[x$1; x$2];
    vector[x$3; x$4]]:real^2^2) IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 +
    g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1
    pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin
    th)) (r * cos th):real^2^2) ** g IN (general_linear_topology real_ring
    euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then
    kap else &0) % (f:real^2^2->complex)(matrix_inv (vector[vector[x$1; x$2];
    vector[x$3; x$4]]:real^2^2) ** (ring_mat2 (r * cos th) (r * sin th) (--(r *
    sin th)) (r * cos th):real^2^2) ** (vector[vector[x$1; x$2]; vector[x$3;
    x$4]]:real^2^2))))`] MEASURE_INTEGRAL_RESTRICT_LEBESGUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `--th:real`]
    CR_ORBELL_SLICE_INTEGRABLE) THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`]
    CR_ORBELL_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(\z:real^2. if &0 < z$1 then inv(z$1 pow 2) %
    (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
    (ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th))) (r *
    cos(--th)):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0)
    (&1)):real^2^2) else vec 0)`; `kap:real`; `(:real^2)`] INTEGRAL_CMUL) THEN
  MP_TAC(ISPECL [`(\z:real^2. if &0 < z$1 then inv(z$1 pow 2) %
    (f:real^2^2->complex) (ring_mat2 ((z:real^2)$1) (z$2) (&0) (&1) **
    (ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
    th):real^2^2) ** matrix_inv(ring_mat2 (z$1) (z$2) (&0) (&1)):real^2^2) else
    vec 0)`; `kap:real`; `(:real^2)`] INTEGRAL_CMUL) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`]
    CR_ORBELL_ELLIPTIC_TRANSFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_MUL; CX_POW] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(s = Cx(&0))
    ==> (cc:complex) * ((t2 * p) * (k * i1) + (t2 * p) * (k * i2)) =
        (t2 * p * cc * k) * ((Cx(&4) * s pow 2) * (i1 + i2)) /
        (Cx(&4) * s pow 2)`) THEN
  ASM_REWRITE_TAC[CX_INJ]);;

(* The theorem, for the element r rot th written with ring_mat2.             *)
let CR_ORBELL_CORE = prove
 (`!(f:real^2^2->complex) mu.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       (f:real^2^2->complex) /\ compact_in (general_linear_topology real_ring
       euclideanreal) (general_linear_topology real_ring euclideanreal
       closure_of {x | ~((f:real^2^2->complex) x = vec 0)}) /\ haar_measure
       (general_linear_group real_ring) (general_linear_topology real_ring
       euclideanreal) mu
     ==> !r th nu v.
           &0 < r /\ ~(sin th = &0) /\
           haar_measure (subgroup_generated (general_linear_group real_ring)
             (group_centralizer (general_linear_group real_ring) {(ring_mat2 (r
             * cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2)}))
                        (subtopology (general_linear_topology real_ring
                          euclideanreal) (group_centralizer
                          (general_linear_group real_ring) {(ring_mat2 (r * cos
                          th) (r * sin th) (--(r * sin th)) (r * cos
                          th):real^2^2)})) nu /\
           is_orbital_integral_on (general_linear_group real_ring)
             (general_linear_topology real_ring euclideanreal) (ring_mat2 (r *
             cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) mu nu
             f v
           ==> v = Cx(measure_value mu cbd_real_box_r /
                      measure_value nu {t:real^2^2 | t IN group_centralizer
                        (general_linear_group real_ring) {(ring_mat2 (r * cos
                        th) (r * sin th) (--(r * sin th)) (r * cos
                        th):real^2^2)} /\ det t IN real_interval[&1,exp(&2)]})
                        *
                   elliptic_transform f r th / Cx(&4 * sin th pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ORBELL_ELL_INVERTIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (mu:(real^2^2)measure_space) =
     group_carrier(general_linear_group real_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (general_linear_group real_ring)
     (general_linear_topology real_ring euclideanreal)
     (mu:(real^2^2)measure_space)` THEN
    SIMP_TAC[haar_measure; radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(SPEC `mu:(real^2^2)measure_space`
    (INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_INTEGRAL_EQ_LEBESGUE_DENSITY)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dens"))) THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `r:real`; `th:real`;
                 `nu:(real^2^2)measure_space`] CR_ORBELL_SECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r *
    cos th):real^2^2)`; `mu:(real^2^2)measure_space`;
                 `nu:(real^2^2)measure_space`; `f:real^2^2->complex`]
    ORBITAL_INTEGRAL_ON_EXISTS_UNIQUE_CONTINUOUS_REAL_REGULAR_SEMISIMPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM];
      SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; RING_MATRIX_TRACE_MAT2;
               REAL_RING_CLAUSES; IN_UNIV; REAL_RING_SUB; REAL_RING_POW;
               REAL_RING_OF_NUM; RING_MATRIX_DET_REAL_RING; DET_2;
               RING_MAT2_COMPONENT] THEN
      MP_TAC(SPEC `r:real` REAL_LT_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(sin th = &0)` THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:complex`
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "uniq"))) THEN
  REMOVE_THEN "uniq" (fun th ->
    MP_TAC(SPEC `v:complex` th) THEN
    MP_TAC(SPEC
     `measure_integral mu
       (\x:real^2^2. (if x IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1
         pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1
         pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th) (--(r *
         sin th)) (r * cos th):real^2^2) ** g IN (general_linear_topology
         real_ring euclideanreal closure_of {x | ~((f:real^2^2->complex) x =
         vec 0)})} then inv(measure_value nu {t:real^2^2 | t IN
         group_centralizer (general_linear_group real_ring) {(ring_mat2 (r *
         cos th) (r * sin th) (--(r * sin th)) (r * cos th):real^2^2)} /\ det t
         IN real_interval[&1,exp(&2)]}) else &0) %
                     (f:real^2^2->complex)
                       (group_mul (general_linear_group real_ring) (group_inv
                         (general_linear_group real_ring) x)
                          (group_mul (general_linear_group real_ring)
                            (ring_mat2 (r * cos th) (r * sin th) (--(r * sin
                            th)) (r * cos th):real^2^2) x)))` th)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[is_orbital_integral_on] THEN
    EXISTS_TAC `\x:real^2^2. if x IN {g:real^2^2 | invertible g /\ g$1$1 pow 2
      + g$2$1 pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 +
      g$2$1 pow 2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th)
      (--(r * sin th)) (r * cos th):real^2^2) ** g IN (general_linear_topology
      real_ring euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec
      0)})} then inv(measure_value nu {t:real^2^2 | t IN group_centralizer
      (general_linear_group real_ring) {(ring_mat2 (r * cos th) (r * sin th)
      (--(r * sin th)) (r * cos th):real^2^2)} /\ det t IN
      real_interval[&1,exp(&2)]}) else &0` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`mu:(real^2^2)measure_space`;
    `\x:real^2^2. (if x IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1
      pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow
      2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin
      th)) (r * cos th):real^2^2) ** g IN (general_linear_topology real_ring
      euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then
      inv(measure_value nu {t:real^2^2 | t IN group_centralizer
      (general_linear_group real_ring) {(ring_mat2 (r * cos th) (r * sin th)
      (--(r * sin th)) (r * cos th):real^2^2)} /\ det t IN
      real_interval[&1,exp(&2)]}) else &0) %
                  (f:real^2^2->complex)
                    (group_mul (general_linear_group real_ring) (group_inv
                      (general_linear_group real_ring) x)
                       (group_mul (general_linear_group real_ring) (ring_mat2
                         (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
                         th):real^2^2) x))`;
    `\g:real^2^2. (if g IN {g:real^2^2 | invertible g /\ g$1$1 pow 2 + g$2$1
      pow 2 <= det g pow 2 /\ det g pow 2 <= exp(&2) * (g$1$1 pow 2 + g$2$1 pow
      2) /\ matrix_inv g ** (ring_mat2 (r * cos th) (r * sin th) (--(r * sin
      th)) (r * cos th):real^2^2) ** g IN (general_linear_topology real_ring
      euclideanreal closure_of {x | ~((f:real^2^2->complex) x = vec 0)})} then
      inv(measure_value nu {t:real^2^2 | t IN group_centralizer
      (general_linear_group real_ring) {(ring_mat2 (r * cos th) (r * sin th)
      (--(r * sin th)) (r * cos th):real^2^2)} /\ det t IN
      real_interval[&1,exp(&2)]}) else &0) %
                  (f:real^2^2->complex)(matrix_inv g ** (ring_mat2 (r * cos th)
                    (r * sin th) (--(r * sin th)) (r * cos th):real^2^2) **
                    g)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `mu:(real^2^2)measure_space`;
                 `r:real`; `th:real`; `inv(measure_value nu {t:real^2^2 | t IN
                   group_centralizer (general_linear_group real_ring)
                   {(ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r *
                   cos th):real^2^2)} /\ det t IN real_interval[&1,exp(&2)]})`;
                   `c:real`]
    CR_ORBELL_VALUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`mu:(real^2^2)measure_space`; `c:real`]
    CR_ORBELL_BOX_R_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC]);;

(* The main theorem (the element r rot th written with vector, as in the     *)
(* centralizer theorems of archcentrhaar.ml).                                *)
let GL2_REAL_ORBITAL_INTEGRAL_ELLIPTIC_HALF = prove
 (`!(f:real^2^2->complex) mu.
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of {x | ~(f x =
       vec 0)}) /\
     haar_measure (general_linear_group real_ring) (general_linear_topology
       real_ring euclideanreal) mu
     ==> !r th nu v.
           &0 < r /\ ~(sin th = &0) /\
           haar_measure
            (subgroup_generated (general_linear_group real_ring)
              (group_centralizer (general_linear_group real_ring)
              {(vector[vector[r * cos th; r * sin th]; vector[--(r * sin th); r
              * cos th]]:real^2^2)}))
            (subtopology (general_linear_topology real_ring euclideanreal)
              (group_centralizer (general_linear_group real_ring)
              {(vector[vector[r * cos th; r * sin th]; vector[--(r * sin th); r
              * cos th]]:real^2^2)})) nu /\
           is_orbital_integral_on (general_linear_group real_ring)
             (general_linear_topology real_ring euclideanreal) (vector[vector[r
             * cos th; r * sin th]; vector[--(r * sin th); r * cos
             th]]:real^2^2) mu nu f v
           ==> v = Cx(measure_value mu cbd_real_box_r /
                      measure_value nu
                       {t:real^2^2 | t IN group_centralizer
                         (general_linear_group real_ring) {(vector[vector[r *
                         cos th; r * sin th]; vector[--(r * sin th); r * cos
                         th]]:real^2^2)} /\
                                     det t IN real_interval[&1,exp(&2)]}) *
                   elliptic_transform f r th / Cx(&4 * sin th pow 2)`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[RING_MAT2_REAL_VECTOR] CR_ORBELL_CORE));;

(* ------------------------------------------------------------------------- *)
(* I. The bridge from the class smooth_compact_gl2r of archgl2.ml to the     *)
(* class of the orbital integral theorems.                                   *)
(* ------------------------------------------------------------------------- *)

let CR_SMOOTH_COMPACT_GL2R_CONTINUOUS_MAP = prove
 (`!(f:real^2^2->complex).
     smooth_compact_gl2r f
     ==> continuous_map (general_linear_topology real_ring
       euclideanreal,euclidean) f /\
         compact_in (general_linear_topology real_ring euclideanreal)
           (general_linear_topology real_ring euclideanreal closure_of {x | ~(f
           x = vec 0)})`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `d4 = \m:real^2^2. vector[m$1$1; m$1$2; m$2$1; m$2$2]:real^4` THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
     (d4:real^2^2->real^4)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d4" THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
                VECTOR_4] THEN
    REWRITE_TAC[CONTINUOUS_MAP_GL2_REAL_ENTRIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:real^2^2.
      ring_mat2 ((d4 m:real^4)$1) ((d4 m)$2) ((d4 m)$3) ((d4 m)$4) = m`
  ASSUME_TAC THENL
   [EXPAND_TAC "d4" THEN REWRITE_TAC[VECTOR_4; GSYM RING_MAT2_EXPAND];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `f:real^2^2->complex` SMOOTH_COMPACT_GL2R_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[smooth_on] THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; higher_partial] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `(\x:real^4. (f:real^2^2->complex)
         (ring_mat2 (x$1) (x$2) (x$3) (x$4))) o
      (d4:real^2^2->real^4)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[o_THM];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^4)topology` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [smooth_compact_gl2r]) THEN
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^4->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology real_ring euclideanreal)
      (IMAGE (\x:real^4. vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
             k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclidean (k:real^4->bool)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
                      COMPACT_IN_EUCLIDEAN];
      MP_TAC(ISPECL
       [`subtopology euclidean (k:real^4->bool)`; `\x:real^4. x`]
       CONTINUOUS_MAP_REAL4_INTO_GL2) THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `IMAGE (\x:real^4. vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
          k` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; COMPLEX_VEC_0] THEN
    X_GEN_TAC `m:real^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC `(d4:real^2^2->real^4) m` THEN
    REWRITE_TAC[GSYM RING_MAT2_REAL_VECTOR] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_GL2_REAL]]);;

the_interface := cbd_real_orbell_saved_interface;;
