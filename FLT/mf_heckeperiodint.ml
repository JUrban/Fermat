(* ======================================================================= *)
(* Ring homomorphisms out of the Hecke algebra are fixed by the T_l, the   *)
(* periods of a weight 2 cusp form on Gamma0(N) as differences of any      *)
(* primitive, and the integrality of the prime coefficients of a           *)
(* normalized eigenform.                                                   *)
(* ======================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

needs "FLT/mf_periods.ml";;
needs "FLT/mf_heckealgeigen.ml";;
needs "ANT/integral.ml";;
needs "Multivariate/complex_ring.ml";;

(* ----------------------------------------------------------------------- *)
(* Ring homomorphisms from gamma0_hecke_algebra N S agree when they agree  *)
(* on every T_l (l prime, not dividing N, not in S), if every prime        *)
(* divisor of N is in S (so no U_q is a generator).                        *)
(* ----------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_RING_HOMOMORPHISM_EXT = prove
 (`!N S (r:B ring) th1 th2.
     ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN S) /\
     ring_homomorphism(gamma0_hecke_algebra N S,r) th1 /\
     ring_homomorphism(gamma0_hecke_algebra N S,r) th2 /\
     (!l. prime l /\ ~(l divides N) /\ ~(l IN S)
          ==> th1(heckerest N (hecke l 2)) = th2(heckerest N (hecke l 2)))
     ==> !x. x IN ring_carrier(gamma0_hecke_algebra N S) ==> th1 x = th2 x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. gamma0_hecke_algebra_ops N S s
        ==> (th1:((complex->complex)->complex->complex)->B) (heckerest N s) =
            th2 (heckerest N s)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC(derive_strong_induction
      (gamma0_hecke_algebra_ops_RULES,gamma0_hecke_algebra_ops_INDUCT)) THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `heckerest N (\f. f) = ring_1(gamma0_hecke_algebra N S)`
       SUBST1_TAC THENL
       [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES];
        ASM_MESON_TAC[RING_HOMOMORPHISM_1]];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `heckerest N (\f z. s1 f z - s2 f z) =
        ring_sub (gamma0_hecke_algebra N S) (heckerest N s1) (heckerest N s2)`
       SUBST1_TAC THENL
       [REWRITE_TAC[GSYM HECKEREST_SUB; ring_sub; GAMMA0_HECKE_ALGEBRA_CLAUSES;
                    complex_sub];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `heckerest N s1 IN ring_carrier(gamma0_hecke_algebra N S) /\
        heckerest N s2 IN ring_carrier(gamma0_hecke_algebra N S)`
       STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
        ASM_MESON_TAC[];
        ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]];
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `heckerest N (\f. s1 (s2 f)) =
        ring_mul (gamma0_hecke_algebra N S) (heckerest N s1) (heckerest N s2)`
       SUBST1_TAC THENL
       [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC HECKEREST_COMPOSE THEN
        ASM_MESON_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `heckerest N s1 IN ring_carrier(gamma0_hecke_algebra N S) /\
        heckerest N s2 IN ring_carrier(gamma0_hecke_algebra N S)`
       STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
        ASM_MESON_TAC[];
        ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]]];
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

(* ----------------------------------------------------------------------- *)
(* The prime coefficients of a normalized eigenform are algebraic          *)
(* integers: each is the image of a Hecke operator, which satisfies a      *)
(* monic integer relation, under the eigen ring homomorphism.              *)
(* ----------------------------------------------------------------------- *)

let prime_coeffs_integral = new_definition
 `prime_coeffs_integral g <=>
    !l. prime l
        ==> integral_element (integer_ring,complex_ring)
              (ring_of_int complex_ring) (qcoefficient (&1) g l)`;;

let PRIME_COEFFS_INTEGRAL_NORMALIZED_EIGENFORM =
  let lrel = prove
 (`!r:A ring x.
        x IN ring_carrier r /\
        (?n c. ring_pow r x (SUC n) =
               ring_sum r (0..n)
                 (\k. ring_mul r (ring_of_int r (c k)) (ring_pow r x k)))
        ==> integral_element (integer_ring,r) (ring_of_int r) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_TAC `c:num->int`))) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`SUC n`; `\i. --((c:num->int) i)`] THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  SUBGOAL_THEN `{i | i < SUC n} = 0..n` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_NEG] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_OF_INT; RING_POW] THEN
  ASM_SIMP_TAC[RING_SUM_NEG; FINITE_NUMSEG; RING_MUL; RING_OF_INT;
      RING_POW] THEN
  ASM_SIMP_TAC[RING_ADD_RNEG; RING_SUM]) in
  prove
 (`!N g. ~(N = 0) /\ gamma0_normalized_eigenform N 2 g
        ==> prime_coeffs_integral g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[prime_coeffs_integral] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `{}:num->bool`; `g:complex->complex`]
    GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ev:((complex->complex)->complex->complex)->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?t. t IN ring_carrier(gamma0_hecke_algebra N {}) /\
        qcoefficient (&1) (g:complex->complex) l = ev t`
   (X_CHOOSE_THEN `t:(complex->complex)->complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THENL
   [ASM_CASES_TAC `(l:num) divides N` THENL
     [EXISTS_TAC `heckerest N (uop l 2)` THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_U; NOT_IN_EMPTY];
      EXISTS_TAC `heckerest N (hecke l 2)` THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_T; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_ring = complex_ring` SUBST1_TAC THENL
   [REWRITE_TAC[complex_ring; complex_ring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int complex_ring =
    (ev:((complex->complex)->complex->complex)->complex) o
    ring_of_int (gamma0_hecke_algebra N {})`
   SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        th]);
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `gamma0_hecke_algebra N {}` THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  MATCH_MP_TAC lrel THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INTEGRAL THEN
  ASM_REWRITE_TAC[]);;
