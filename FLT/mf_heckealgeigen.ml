(* ========================================================================= *)
(* Normalized eigenforms of weight 2 on Gamma0(N) and the points of the      *)
(* Hecke algebra gamma0_hecke_algebra N S.                                   *)
(*   gamma0_normalized_eigenform N k f: f is a cusp form of weight k on      *)
(*   Gamma0(N) with a(1) = 1 whose coefficients satisfy the Hecke relations  *)
(*   heckerel (chi_0 N) k of the trivial character.                          *)
(*   GAMMA0_NORMALIZED_EIGENFORM_IFF: if a(1) = 1, then f is a normalized    *)
(*   eigenform iff T_n f = a(n) f for (n,N) = 1 and U_p f = a(p) f for       *)
(*   p | N.                                                                  *)
(*   GAMMA0_EIGENFORM_NORMALIZE: a nonzero eigenform of the T_p and U_p (p   *)
(*   prime) has a(1) /= 0, and f / a(1) is a normalized eigenform.           *)
(*   GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM: a normalized eigenform gives *)
(*   a ring homomorphism from gamma0_hecke_algebra N S to C with             *)
(*   T_l |-> a(l) and U_q |-> a(q).                                          *)
(*   GAMMA0_HECKE_ALGEBRA_NORMALIZED_DELIGNE_SERRE, _LIFT: the Deligne-Serre *)
(*   lemmas of mf_heckealgred.ml with normalized eigenforms.                 *)
(*   GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_EIGENFORM: every maximal ideal m is  *)
(*   the kernel of x |-> psi(eigenvalue of x on f) for a normalized          *)
(*   eigenform f and a homomorphism psi from the ring of its eigenvalues to  *)
(*   the residue field.                                                      *)
(*   GAMMA0_HECKE_ALGEBRA_PRIME_IDEAL_EIGENFORM: for a prime ideal p of      *)
(*   gamma0_hecke_algebra N S, N <> 0, there is a normalized eigenform f     *)
(*   with t f = 0 ==> t IN p for all t in the algebra (by the normalized     *)
(*   Deligne-Serre lift into the quotient ring by p).                        *)
(*   GAMMA0_HECKE_ALGEBRA_PRIME_IDEAL_EIGENFORM_IN: the same with f in a     *)
(*   space W of cusp forms of weight 2 on Gamma0(N) stable under the T_l     *)
(*   and U_q (l, q prime) when every t that kills W lies in p (by            *)
(*   GAMMA0_HECKE_FAMILY_DELIGNE_SERRE_STEP in W, then a common eigenform    *)
(*   of the prime T_l and U_q in the eigenspace, normalized).                *)
(*   NORMNEW_EIGENFORM_PRIME_QCOEFF_EQ: a normalized eigenform f of weight   *)
(*   2 on Gamma0(M), M <> 0, whose prime q-coefficients a(l) for l not       *)
(*   dividing M and not in a finite S are those of a normalized newform      *)
(*   g of level M, equals g on the upper half plane (strong multiplicity     *)
(*   one with NORMNEW_PRIME_QCOEFF_LEVEL_EQ of mf_heckealgebra.ml).          *)
(*   GAMMA0_PRIME_HECKE_EIGEN_NORMALIZE: a cusp form g of weight 2 on        *)
(*   Gamma0(N), N <> 0, not zero on the upper half plane, with               *)
(*   T_l g = a(l) g for all primes l not dividing N and not in a set S,      *)
(*   gives a normalized eigenform h with q-coefficients a_l(h) = a(l) at     *)
(*   those primes (through the Hecke ring of the operators prime to N, S).   *)
(*   GAMMA0_NORMALIZED_EIGENFORM_QCOEFF_EQ_COPRIME_DIVIDES: normalized       *)
(*   eigenforms h, g of weight 2 and levels A, B dividing L, L | N <> 0,     *)
(*   with equal prime q-coefficients away from N have a_n(h) = a_n(g) for    *)
(*   all n coprime to L (through their newforms, NEWFORM_OF_EIGEN).          *)
(*                                                                           *)
(* Proofs. heckew (chi_0 N) n is T_n for (n,N) = 1 and U_n for n | N. An     *)
(* eigenform of the heckew chi p for all primes p is an eigenform of every   *)
(* heckew chi n (HECKEW_CHAR_PRIME_POWER, HECKEW_CHAR_MUL_COPRIME), so       *)
(* EIGENFORM_IFF_HECKEREL of mf_eulerconv.ml applies once a(1) /= 0, which   *)
(* follows from a(n) = c_n a(1) (HECKEW_EIGEN_QCOEFF_CHAR). A common         *)
(* eigenform of a Hecke family lies in the space of forms with its           *)
(* eigenvalues; heckeops N commutes with the family and preserves that       *)
(* space, and a common eigenform of heckeops N in it normalizes to a         *)
(* normalized eigenform with the same eigenvalues.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 34 theorems of this file are kept.  *)

needs "FLT/mf_heckealgred.ml";;
let mf_heckealgeigen_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators of the trivial character modulo N: heckew (chi_0 N) n *)
(* is T_n for (n,N) = 1 and U_n for n | N. A cusp form with character that   *)
(* is an eigenform of the operators at the primes is an eigenform of all of  *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let HECKEW_CHI_0_COPRIME = prove
 (`!N n k f z.
        coprime(n,N) ==> heckew (chi_0 N) n k f z = hecke n k f z`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `heckew (\a. Cx(&1)) n k f z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKEW_WT_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[chi_0] THEN
    SUBGOAL_THEN `coprime(a,N)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `coprime(n,N)` THEN UNDISCH_TAC `a divides n` THEN
    CONV_TAC NUMBER_RULE;
    REWRITE_TAC[HECKEW_ONE]]);;

let HECKEW_CHI_0_DIVIDES = prove
 (`!N n k f z.
        ~(n = 0) /\ n divides N
        ==> heckew (chi_0 N) n k f z = uop n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew; uop] THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (upmats n)
         (\M. chi_0 N (num_of_int(M$1$1)) * modular_slash (&k) M f z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[UPMATS_SUBSET_HNF; IN_HECKE_MATRICES; IN_UPMATS] THEN
    X_GEN_TAC `M:mat2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; chi_0] THEN
    SUBGOAL_THEN `~(a = 1)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `1 * d:num = n` THEN REWRITE_TAC[MULT_CLAUSES] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~coprime(a,N)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
    DISCH_TAC THEN UNDISCH_TAC `~(a = 1)` THEN
    REWRITE_TAC[GSYM DIVIDES_ONE] THEN
    UNDISCH_TAC `coprime(a,N)` THEN UNDISCH_TAC `a * d:num = n` THEN
    UNDISCH_TAC `(n:num) divides N` THEN CONV_TAC NUMBER_RULE;
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_UPMATS] THEN
    X_GEN_TAC `M:mat2` THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; chi_0; COPRIME_1;
                COMPLEX_MUL_LID]]);;

let HECKEW_CHAR_EIGEN_PRIMES = prove
 (`!N k chi f.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        cusp_form_char k N chi f /\
        (!p. prime p
             ==> ?c. !z. z IN upper_halfplane ==> heckew chi p k f z = c * f z)
        ==> !n. ~(n = 0)
                ==> ?c. !z. z IN upper_halfplane
                    ==> heckew chi n k f z = c * f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qexp1 f /\ modular_form_char k N chi f /\ (chi:num->complex) 1 = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_CUSP_CHAR; CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR;
                  DIRICHLET_CHARACTER_EQ_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> heckew chi 1 k f z = f z` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_UHP_EQ THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[QEXP1_HECKEW; ARITH_EQ; HECKEWCOEFF_ONE_FUN; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p
        ==> !r.
            (?c. !z. z IN upper_halfplane
             ==> heckew chi (p EXP r) k f z = c * f z) /\
                (?c. !z. z IN upper_halfplane
                         ==> heckew chi (p EXP (r + 1)) k f z = c * f z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `prime`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `cp:complex`) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1] THEN CONJ_TAC THENL
       [EXISTS_TAC `Cx(&1)` THEN ASM_SIMP_TAC[COMPLEX_MUL_LID];
        EXISTS_TAC `cp:complex` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    POP_ASSUM(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c0:complex`)
                              (X_CHOOSE_TAC `c1:complex`)) THEN
    REWRITE_TAC[ADD1] THEN CONJ_TAC THENL
     [EXISTS_TAC `c1:complex` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC
     `c1 * cp - (chi:num->complex) p * Cx(&p) pow (k - 1) * c0` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`; `f:complex->complex`;
                  `p:num`; `r + 1`; `z:complex`] HECKEW_CHAR_PRIME_POWER) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1 /\ (r + 1) - 1 = r`] THEN
    SUBGOAL_THEN
     `heckew chi p k (heckew chi (p EXP (r + 1)) k f) z = c1 * cp * f z`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `heckew chi p k (\w. c1 * f w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKEW_UHP_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKEW_CMUL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 < n
        ==> ?c. !z. z IN upper_halfplane ==> heckew chi n k f z = c * f z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INDUCT_COPRIME THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
         (X_CHOOSE_TAC `cm:complex`) (X_CHOOSE_TAC `cn:complex`))))) THEN
      EXISTS_TAC `cn * cm:complex` THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(m = 0) /\ ~(n = 0)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`;
                    `f:complex->complex`; `m:num`; `n:num`; `z:complex`]
        HECKEW_CHAR_MUL_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS `heckew chi m k (\w. cn * f w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKEW_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[HECKEW_CMUL; COMPLEX_MUL_ASSOC];
      MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN DISCH_TAC THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [EXISTS_TAC `Cx(&1)` THEN ASM_SIMP_TAC[COMPLEX_MUL_LID];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Normalized eigenforms on Gamma0(N): a cusp form with a(1) = 1 whose       *)
(* coefficients satisfy the Hecke relations of the trivial character.        *)
(* They are the eigenforms of the T_n and U_p with a(1) = 1, and every       *)
(* nonzero eigenform of the T_p and U_p is a multiple of one.                *)
(* ------------------------------------------------------------------------- *)

let gamma0_normalized_eigenform = new_definition
 `gamma0_normalized_eigenform N k (f:complex->complex) <=>
    cusp_form k (congruence_subgroup_0 N) f /\
        qcoefficient (&1) f 1 = Cx(&1) /\
    heckerel (chi_0 N) k (qcoefficient (&1) f)`;;

let QEXP1_QCOEFF_NONZERO = prove
 (`!f n. qexp1 f /\ ~(qcoefficient (&1) f n = Cx(&0))
         ==> ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(qcoefficient (&1) f n = Cx(&0))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `qcoefficient (&1) f = qcoefficient (&1) (\z. Cx(&0) * f z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1; COMPLEX_MUL_LZERO]]);;

let GAMMA0_NORMALIZED_EIGENFORM_QEXP1 = prove
 (`!N k f. gamma0_normalized_eigenform N k f ==> qexp1 f`,
  REWRITE_TAC[gamma0_normalized_eigenform] THEN
  MESON_TAC[QEXP1_GAMMA0; CUSP_FORM_IMP_MODULAR_FORM]);;

let GAMMA0_NORMALIZED_EIGENFORM_NONZERO = prove
 (`!N k f. gamma0_normalized_eigenform N k f
           ==> ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC QEXP1_QCOEFF_NONZERO THEN
  EXISTS_TAC `1` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_QEXP1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[gamma0_normalized_eigenform]) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

let GAMMA0_NORMALIZED_EIGENFORM_HECKEW = prove
 (`!N k f.
        ~(N = 0) /\ 1 <= k /\ gamma0_normalized_eigenform N k f
        ==> !n z. ~(n = 0) /\ z IN upper_halfplane
                  ==> heckew (chi_0 N) n k f z = qcoefficient (&1) f n * f z`,
  REWRITE_TAC[gamma0_normalized_eigenform] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC HECKEREL_EIGEN THEN EXISTS_TAC `N:num` THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; GSYM CUSP_FORM_GAMMA0_CHI_0]);;

let GAMMA0_NORMALIZED_EIGENFORM_HECKE = prove
 (`!N k f n z.
        ~(N = 0) /\ 1 <= k /\ gamma0_normalized_eigenform N k f /\
        ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
        ==> hecke n k f z = qcoefficient (&1) f n * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `f:complex->complex`;
                `z:complex`] HECKEW_CHI_0_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`]
    GAMMA0_NORMALIZED_EIGENFORM_HECKEW) THEN
  ASM_SIMP_TAC[]);;

let GAMMA0_NORMALIZED_EIGENFORM_UOP = prove
 (`!N k f p z.
        ~(N = 0) /\ 1 <= k /\ gamma0_normalized_eigenform N k f /\
        ~(p = 0) /\ p divides N /\ z IN upper_halfplane
        ==> uop p k f z = qcoefficient (&1) f p * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `k:num`; `f:complex->complex`;
                `z:complex`] HECKEW_CHI_0_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`]
    GAMMA0_NORMALIZED_EIGENFORM_HECKEW) THEN
  ASM_SIMP_TAC[]);;

let GAMMA0_EIGENFORM_NORMALIZE = prove
 (`!N k f.
        ~(N = 0) /\ 1 <= k /\ cusp_form k (congruence_subgroup_0 N) f /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!p. prime p /\ ~(p divides N)
             ==> ?c. !z. z IN upper_halfplane ==> hecke p k f z = c * f z) /\
        (!p. prime p /\ p divides N
             ==> ?c. !z. z IN upper_halfplane ==> uop p k f z = c * f z)
        ==> ~(qcoefficient (&1) f 1 = Cx(&0)) /\
            gamma0_normalized_eigenform N k
              (\z. inv(qcoefficient (&1) f 1) * f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "T") (LABEL_TAC "U")))))) THEN
  SUBGOAL_THEN `cusp_form_char k N (chi_0 N) f` ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_FORM_GAMMA0_CHI_0]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_GAMMA0; CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  ASSUME_TAC(INST [`N:num`,`d:num`] DIRICHLET_CHARACTER_CHI_0) THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> ?c. !z. z IN upper_halfplane
            ==> heckew (chi_0 N) n k f z = c * f z`
  (LABEL_TAC "W") THENL
   [MATCH_MP_TAC HECKEW_CHAR_EIGEN_PRIMES THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ASM_CASES_TAC `p divides N` THENL
     [REMOVE_THEN "U" (MP_TAC o SPEC `p:num`) THEN
      ASM_SIMP_TAC[HECKEW_CHI_0_DIVIDES];
      REMOVE_THEN "T" (MP_TAC o SPEC `p:num`) THEN
      ASM_SIMP_TAC[HECKEW_CHI_0_COPRIME; PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(qcoefficient (&1) f 1 = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(!z. z IN upper_halfplane ==> f z = Cx(&0))` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC QCOEFF_ZERO_QEXP1 THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
     [ASM_MESON_TAC[CUSP_FORM_CHAR_QCOEFF_0]; ALL_TAC] THEN
    REMOVE_THEN "W" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `chi_0 N`; `f:complex->complex`;
                  `n:num`; `c:complex`] HECKEW_EIGEN_QCOEFF_CHAR) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[gamma0_normalized_eigenform] THEN
  ABBREV_TAC `a = qcoefficient (&1) f 1` THEN
  SUBGOAL_THEN `qcoefficient (&1) (\z. inv a * f z) =
      (\n. inv a * qcoefficient (&1) f n)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1]; ALL_TAC] THEN
  ASM_SIMP_TAC[CUSP_FORM_CMUL; COMPLEX_MUL_LINV] THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `chi_0 N`;
                 `\z:complex. inv(a:complex) * (f:complex->complex) z`]
    EIGENFORM_IFF_HECKEREL) THEN
  ASM_SIMP_TAC[GSYM CUSP_FORM_GAMMA0_CHI_0; CUSP_FORM_CMUL; QCOEFF_CMUL_QEXP1;
               COMPLEX_MUL_LINV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REMOVE_THEN "W" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN EXISTS_TAC `c:complex` THEN
  ASM_SIMP_TAC[HECKEW_CMUL] THEN REPEAT STRIP_TAC THEN
  CONV_TAC COMPLEX_RING);;

let GAMMA0_NORMALIZED_EIGENFORM_IFF = prove
 (`!N k f.
        ~(N = 0) /\ 1 <= k
        ==> (gamma0_normalized_eigenform N k f <=>
             cusp_form k (congruence_subgroup_0 N) f /\
                 qcoefficient (&1) f 1 = Cx(&1) /\
             (!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
                    ==> hecke n k f z = qcoefficient (&1) f n * f z) /\
             (!p z. ~(p = 0) /\ p divides N /\ z IN upper_halfplane
                    ==> uop p k f z = qcoefficient (&1) f p * f z))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKE;
      MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_UOP] THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`]
      GAMMA0_EIGENFORM_NORMALIZE) THEN
    ASM_REWRITE_TAC[COMPLEX_INV_1; COMPLEX_MUL_LID; ETA_AX; CX_INJ;
                    REAL_OF_NUM_EQ; ARITH_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_QCOEFF_NONZERO THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_MESON_TAC[QEXP1_GAMMA0; CUSP_FORM_IMP_MODULAR_FORM];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) f p` THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) f p` THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[PRIME_0]]]);;

let GAMMA0_NORMALIZED_EIGENFORM_HECKEOPS = prove
 (`!N f.
        ~(N = 0) /\ gamma0_normalized_eigenform N 2 f
        ==> !s. heckeops N s
                ==> ?c. !z. z IN upper_halfplane ==> s f z = c * f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKEOPS_EIGEN_GENERATORS THEN CONJ_TAC THENL
   [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
  REWRITE_TAC[heckegen] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `qcoefficient (&1) f n` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKE;
    EXISTS_TAC `qcoefficient (&1) f p` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_UOP] THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The eigenvalue map of a normalized eigenform is a ring homomorphism from  *)
(* the Hecke ring, from the ring of every Hecke family and from              *)
(* gamma0_hecke_algebra N S to C, sending T_l to a(l) and U_q to a(q).       *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_SUBRING_NORMALIZED_EIGENFORM = prove
 (`!N Q f.
        ~(N = 0) /\ gamma0_hecke_family N Q /\
        gamma0_normalized_eigenform N 2 f
        ==> ring_homomorphism (gamma0_hecke_subring N Q,complex_ring)
                              (\x. hecke_eigenvalue x f) /\
            (!x z. x IN ring_carrier (gamma0_hecke_subring N Q) /\
             z IN upper_halfplane
                   ==> x f z = hecke_eigenvalue x f * f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) f` ASSUME_TAC THENL
   [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (gamma0_hecke_subring N Q)
        ==> ?c. !z. z IN upper_halfplane ==> x f z = c * f z`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(complex->complex)->complex->complex` THEN
    ASM_SIMP_TAC[IN_GAMMA0_HECKE_SUBRING] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `heckeops N (s:(complex->complex)->complex->complex)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[gamma0_hecke_family]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `f:complex->complex`]
      GAMMA0_NORMALIZED_EIGENFORM_HECKEOPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `s:(complex->complex)->complex->complex`) THEN
    ASM_SIMP_TAC[HECKEREST_UHP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CHARACTER THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(complex->complex)->complex->complex`;
                         `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(complex->complex)->complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MP_TAC(SPECL [`x:(complex->complex)->complex->complex`;
                  `f:complex->complex`; `c:complex`] HECKE_EIGENVALUE) THEN
    ASM_SIMP_TAC[]]);;

let GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_HECKE = prove
 (`!N f n.
        ~(N = 0) /\ gamma0_normalized_eigenform N 2 f /\
        ~(n = 0) /\ coprime(n,N)
        ==> hecke_eigenvalue (heckerest N (hecke n 2)) f =
            qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_EIGENVALUE THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) f` ASSUME_TAC THENL
   [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKEREST_UHP] THEN
  MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKE THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[ARITH]);;

let GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_UOP = prove
 (`!N f p.
        ~(N = 0) /\ gamma0_normalized_eigenform N 2 f /\
        ~(p = 0) /\ p divides N
        ==> hecke_eigenvalue (heckerest N (uop p 2)) f =
            qcoefficient (&1) f p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_EIGENVALUE THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) f` ASSUME_TAC THENL
   [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKEREST_UHP] THEN
  MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_UOP THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[ARITH]);;

let GAMMA0_HECKE_RING_NORMALIZED_EIGENFORM = prove
 (`!N f.
        ~(N = 0) /\ gamma0_normalized_eigenform N 2 f
        ==> ring_homomorphism (gamma0_hecke_ring N,complex_ring)
                              (\x. hecke_eigenvalue x f) /\
            (!x z. x IN ring_carrier (gamma0_hecke_ring N) /\
             z IN upper_halfplane
                   ==> x f z = hecke_eigenvalue x f * f z) /\
            (!n. ~(n = 0) /\ coprime(n,N)
                 ==> hecke_eigenvalue (heckerest N (hecke n 2)) f =
                     qcoefficient (&1) f n) /\
            (!p. ~(p = 0) /\ p divides N
                 ==> hecke_eigenvalue (heckerest N (uop p 2)) f =
                     qcoefficient (&1) f p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_HECKE;
               GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_UOP] THEN
  REWRITE_TAC[GSYM GAMMA0_HECKE_SUBRING_HECKEOPS] THEN
  MATCH_MP_TAC GAMMA0_HECKE_SUBRING_NORMALIZED_EIGENFORM THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_FAMILY_HECKEOPS]);;

let GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM = prove
 (`!N S f.
        ~(N = 0) /\ gamma0_normalized_eigenform N 2 f
        ==> ?phi. ring_homomorphism
                    (gamma0_hecke_algebra N S,complex_ring) phi /\
                  (!x z. x IN ring_carrier (gamma0_hecke_algebra N S) /\
                         z IN upper_halfplane
                         ==> x f z = phi x * f z) /\
                  (!l. prime l /\ ~(l divides N) /\ ~(l IN S)
                       ==> phi (heckerest N (hecke l 2)) =
                           qcoefficient (&1) f l) /\
                  (!q. prime q /\ q divides N /\ ~(q IN S)
                       ==> phi (heckerest N (uop q 2)) =
                           qcoefficient (&1) f q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\x:(complex->complex)->complex->complex.
                hecke_eigenvalue x f` THEN
  MP_TAC(SPECL [`N:num`; `gamma0_hecke_algebra_ops N S`;
                `f:complex->complex`]
    GAMMA0_HECKE_SUBRING_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_FAMILY;
                  GSYM gamma0_hecke_algebra] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_HECKE THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_UOP THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_0]]);;

(* ------------------------------------------------------------------------- *)
(* Points: a nonzero common eigenform of a Hecke family has the eigenvalues  *)
(* of a normalized eigenform, so the Deligne-Serre lemmas hold with          *)
(* normalized eigenforms, and every maximal ideal of gamma0_hecke_algebra N  *)
(* S is the kernel of the reduction of the eigenvalues of a normalized       *)
(* eigenform.                                                                *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_SUBRING_EIGENFORM_NORMALIZE = prove
 (`!N Q f0.
        ~(N = 0) /\ gamma0_hecke_family N Q /\
            cusp_form 2 (congruence_subgroup_0 N) f0 /\
        ~(!z. z IN upper_halfplane ==> f0 z = Cx(&0)) /\
        (!x. x IN ring_carrier(gamma0_hecke_subring N Q)
             ==> ?c. !z. z IN upper_halfplane ==> x f0 z = c * f0 z)
        ==> ?f. gamma0_normalized_eigenform N 2 f /\
                !x. x IN ring_carrier(gamma0_hecke_subring N Q)
                    ==> hecke_eigenvalue x f = hecke_eigenvalue x f0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "X"))))) THEN
  SUBGOAL_THEN
   `!s z. Q s /\ z IN upper_halfplane
          ==> s f0 z = hecke_eigenvalue (heckerest N s) f0 * f0 z`
  (LABEL_TAC "E0") THENL
   [MAP_EVERY X_GEN_TAC [`s:(complex->complex)->complex->complex`;
                         `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                  `s:(complex->complex)->complex->complex`]
      HECKEREST_IN_GAMMA0_HECKE_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> USE_THEN "X" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MP_TAC(SPECL [`heckerest N s`; `f0:complex->complex`; `c:complex`]
      HECKE_EIGENVALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[HECKEREST_UHP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. Q s ==> heckeops N s` (LABEL_TAC "H") THENL
   [ASM_SMT_TAC[gamma0_hecke_family]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[fspace; IN_ELIM_THM]
    (SPECL [`N:num`; `2`] FSPACE_CUSP_GAMMA0)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "C0")
    (CONJUNCTS_THEN2 (LABEL_TAC "C1") (LABEL_TAC "C2"))) THEN
  MP_TAC(SPECL [`N:num`;
    `{g:complex->complex | cusp_form 2 (congruence_subgroup_0 N) g /\
        !s z. Q s /\ z IN upper_halfplane
              ==> s g z = hecke_eigenvalue (heckerest N s) f0 * g z}`]
    HECKEOPS_COMMON_EIGENFORM) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[fspace; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
        MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
          HECKEOPS_ZERO) THEN
        EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`;
                             `a:complex`; `b:complex`] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "C1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`s:(complex->complex)->complex->complex`;
                             `z:complex`] THEN STRIP_TAC THEN
        MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`]
          HECKEOPS_LINEAR) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
        CONV_TAC COMPLEX_RING;
        MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "C2" MATCH_MP_TAC THEN EXISTS_TAC `f:complex->complex` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`s:(complex->complex)->complex->complex`;
                             `z:complex`] THEN STRIP_TAC THEN
        MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`]
          HECKEOPS_UHP_EQ) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`g:complex->complex`; `f:complex->complex`;
                                   `z:complex`]) THEN
        ASM_SIMP_TAC[]];
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`t:(complex->complex)->complex->complex`;
                           `g:complex->complex`] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
          HECKEOPS_CUSP) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`s:(complex->complex)->complex->complex`;
                           `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `heckeops N (s:(complex->complex)->complex->complex)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`;
                    `t:(complex->complex)->complex->complex`]
        HECKEOPS_COMMUTE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`g:complex->complex`; `z:complex`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      TRANS_TAC EQ_TRANS
       `(t:(complex->complex)->complex->complex)
          (\w. hecke_eigenvalue (heckerest N s) f0 * g w) z` THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`N:num`; `t:(complex->complex)->complex->complex`]
          HECKEOPS_UHP_EQ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        MP_TAC(SPECL [`N:num`; `t:(complex->complex)->complex->complex`]
          HECKEOPS_CMUL) THEN
        ASM_SIMP_TAC[]];
      EXISTS_TAC `f0:complex->complex` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "E0" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `lam:((complex->complex)->complex->complex)->complex`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`N:num`; `2`; `g:complex->complex`]
    GAMMA0_EIGENFORM_NORMALIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN CONJ_TAC THEN X_GEN_TAC `p:num` THEN
    STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THENL
     [EXISTS_TAC
       `(lam:((complex->complex)->complex->complex)->complex) (hecke p 2)` THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HECKEOPS_HECKE; PRIME_COPRIME_EQ];
      EXISTS_TAC
       `(lam:((complex->complex)->complex->complex)->complex) (uop p 2)` THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HECKEOPS_UOP]];
    ALL_TAC] THEN
  ABBREV_TAC `a = qcoefficient (&1) g 1` THEN STRIP_TAC THEN
  EXISTS_TAC `\z. inv a * (g:complex->complex) z` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:(complex->complex)->complex->complex` THEN
  ASM_SIMP_TAC[IN_GAMMA0_HECKE_SUBRING] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC HECKE_EIGENVALUE THEN CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `heckeops N (s:(complex->complex)->complex->complex)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKEREST_UHP; CUSP_FORM_CMUL] THEN
  MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`]
    HECKEOPS_CMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN CONV_TAC COMPLEX_RING);;

let GAMMA0_HECKE_SUBRING_NORMALIZED_LIFT = prove
 (`!N Q K (rho:((complex->complex)->complex->complex)->B).
        ~(N = 0) /\ gamma0_hecke_family N Q /\ integral_domain K /\
        ring_homomorphism (gamma0_hecke_subring N Q,K) rho
        ==> ?f hom. gamma0_normalized_eigenform N 2 f /\
                    ring_homomorphism
                     (subring_generated complex_ring
                       (IMAGE (\x. hecke_eigenvalue x f)
                              (ring_carrier(gamma0_hecke_subring N Q))),K)
                     hom /\
                    !x. x IN ring_carrier(gamma0_hecke_subring N Q)
                        ==> hom(hecke_eigenvalue x f) = rho x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                 `K:B ring`;
                 `rho:((complex->complex)->complex->complex)->B`]
         GAMMA0_HECKE_SUBRING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `hom:complex->B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                `f0:complex->complex`]
         GAMMA0_HECKE_SUBRING_EIGENFORM_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `hom:complex->B`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (\x. hecke_eigenvalue x f)
          (ring_carrier(gamma0_hecke_subring N Q)) =
    IMAGE (\x. hecke_eigenvalue x f0)
          (ring_carrier(gamma0_hecke_subring N Q))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SIMP_TAC[]);;

let GAMMA0_HECKE_ALGEBRA_NORMALIZED_LIFT = prove
 (`!N S K (rho:((complex->complex)->complex->complex)->B).
        ~(N = 0) /\ integral_domain K /\
        ring_homomorphism (gamma0_hecke_algebra N S,K) rho
        ==> ?f hom. gamma0_normalized_eigenform N 2 f /\
                    ring_homomorphism
                     (subring_generated complex_ring
                       (IMAGE (\x. hecke_eigenvalue x f)
                              (ring_carrier(gamma0_hecke_algebra N S))),K)
                     hom /\
                    !x. x IN ring_carrier(gamma0_hecke_algebra N S)
                        ==> hom(hecke_eigenvalue x f) = rho x`,
  REWRITE_TAC[gamma0_hecke_algebra] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GAMMA0_HECKE_SUBRING_NORMALIZED_LIFT THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_FAMILY]);;

let GAMMA0_HECKE_ALGEBRA_PRIME_IDEAL_EIGENFORM = prove
 (`!N S p.
        ~(N = 0) /\ prime_ideal (gamma0_hecke_algebra N S) p
        ==> ?f. gamma0_normalized_eigenform N 2 f /\
                !t. t IN ring_carrier(gamma0_hecke_algebra N S) /\
                    (!z. z IN upper_halfplane ==> t f z = Cx(&0))
                    ==> t IN p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`N:num`; `S:num->bool`;
                 `quotient_ring (gamma0_hecke_algebra N S) p`;
                 `ring_coset (gamma0_hecke_algebra N S) p`]
    GAMMA0_HECKE_ALGEBRA_NORMALIZED_LIFT) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING; RING_HOMOMORPHISM_RING_COSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` (X_CHOOSE_THEN
   `hom:complex->(((complex->complex)->complex->complex)->bool)`
   STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:(complex->complex)->complex->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_eigenvalue t (f:complex->complex) = Cx(&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_EIGENVALUE THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
    ASM_MESON_TAC[GAMMA0_NORMALIZED_EIGENFORM_NONZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:(complex->complex)->complex->complex`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_SIMP_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES;
               QUOTIENT_RING_0] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_COSET_EQ_IDEAL]);;
the_interface := mf_heckealgeigen_saved_interface;;
