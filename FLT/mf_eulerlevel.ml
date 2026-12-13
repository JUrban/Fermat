(* ========================================================================= *)
(* Hecke's bound and the L-series at level N, and the Euler product of a     *)
(* normalized newform. Trivial character; a(n) is qcoefficient (&1) f n.     *)
(*                                                                           *)
(* Hecke's bound. For f in S_k(Gamma0(N)),                                   *)
(* |f|^2 y^k is bounded on the upper half-plane                              *)
(* (CUSP_FORM_PETERSSON_BOUNDED_GAMMA0), and a(n) is the integral of         *)
(* f(z) e^(-2 pi i n z) over [iy,1+iy] (QCOEFF_PATH_INTEGRAL). With y = 1/n  *)
(* this gives |a(n)|^2 <= C n^k (HECKE_BOUND_GAMMA0), so                     *)
(* L(f,s) = sum a(n) n^(-s) converges absolutely for Re s > k/2 + 1          *)
(* (LSERIES_ABSCONV_GAMMA0, LSERIES_SUMS_GAMMA0).                            *)
(*                                                                           *)
(* Multiplicativity. For a normalized newform, a(mn) = a(m) a(n) whenever    *)
(* (m,n) = 1 (NORMNEW_MULTIPLICATIVE). The proof is by induction on m: a     *)
(* prime q | N dividing m is split off by a(qm) = a(q) a(m)                  *)
(* (NORMNEW_QCOEFF_UOP), and otherwise (m,N) = 1 (NORMNEW_QCOEFF_MUL). For a *)
(* prime p not dividing N, T_p f = a(p) f and the coefficient formula for    *)
(* T_p (HECKECOEFF_PRIME_PRIMEPOW) give                                      *)
(* a(p^(r+1)) = a(p) a(p^r) - p^(k-1) a(p^(r-1)); for p | N,                 *)
(* a(p^(r+1)) = a(p) a(p^r). With chi0(p) equal to 0 for p | N and 1         *)
(* otherwise, both cases read                                                *)
(* a(p^(r+1)) = a(p) a(p^r) - chi0(p) p^(k-1) a(p^(r-1))                     *)
(* (NORMNEW_PRIME_POWER).                                                    *)
(*                                                                           *)
(* The Euler product. By EULER_PRODUCT_GEN and HECKE_LOCAL_FACTOR, for       *)
(* Re s > k/2 + 1 (NEWFORM_EULER_PRODUCT)                                    *)
(*   L(f,s) = prod_p (1 - a(p) p^(-s) + chi0(p) p^(k-1) p^(-2s))^(-1).       *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 7 theorems of this file are kept.    *)

needs "FLT/mf_newform_transport.ml";;
let mf_eulerlevel_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Multiplicativity of the coefficients of a normalized newform.             *)
(* ------------------------------------------------------------------------- *)

let NORMNEW_MULTIPLICATIVE = prove
 (`!N k f. 1 <= k /\ ~(N = 0) /\ normnew N k f
           ==> !m n. coprime(m,n)
                     ==> qcoefficient (&1) f (m * n) =
                         qcoefficient (&1) f m * qcoefficient (&1) f n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [UNDISCH_TAC `coprime(m,n)` THEN ASM_REWRITE_TAC[COPRIME_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `qcoefficient (&1) f 1 = Cx(&1)` SUBST1_TAC THENL
     [ASM_MESON_TAC[normnew]; ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  ASM_CASES_TAC `?q. prime q /\ q divides N /\ q divides m` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `q divides m` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(q = 0) /\ ~(q = 1)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `prime q` THEN
      ASM_REWRITE_TAC[PRIME_0; PRIME_1];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MULT_ASSOC] THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`; `q:num`]
      NORMNEW_QCOEFF_UOP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m1:num` o check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `~(q * m1 = 0)` THEN
      REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `1 * m1 < q * m1 ==> m1 < q * m1`) THEN
      REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `coprime(q * m1,n)` THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`; `m:num`; `n:num`]
    NORMNEW_QCOEFF_MUL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COPRIME_PRIME_EQ] THEN X_GEN_TAC `p:num` THEN
  UNDISCH_TAC `~(?q. prime q /\ q divides N /\ q divides m)` THEN
  MESON_TAC[]);;

let HECKECOEFF_PRIME_PRIMEPOW = prove
 (`!p r k c.
        prime p /\ 1 <= r
        ==> heckecoeff p k c (p EXP r) =
            c(p EXP (r + 1)) + Cx(&p) pow (k - 1) * c(p EXP (r - 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `prime p` THEN
    ASM_REWRITE_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[heckecoeff] THEN
  SUBGOAL_THEN `{a | a divides p /\ a divides p EXP r} = {1,p}`
    SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `a:num` THEN EQ_TAC THENL
     [UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN MESON_TAC[];
      SUBGOAL_THEN `p divides p EXP r` MP_TAC THENL
       [SUBGOAL_THEN `p EXP r = p * p EXP (r - 1)` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN
          ASM_ARITH_TAC;
          REWRITE_TAC[divides] THEN MESON_TAC[]];
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
  REWRITE_TAC[DIV_1; COMPLEX_POW_ONE; COMPLEX_MUL_LID; ARITH] THEN
  ASM_SIMP_TAC[DIV_REFL; MULT_CLAUSES] THEN
  SUBGOAL_THEN `p EXP r DIV p = p EXP (r - 1) /\ p * p EXP r = p EXP (r + 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `p EXP r = p * p EXP (r - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[DIV_MULT] THEN REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING]);;

let NORMNEW_PRIME_POWER = prove
 (`!N k f p r.
        1 <= k /\ ~(N = 0) /\ normnew N k f /\ prime p /\ 1 <= r
        ==> qcoefficient (&1) f (p EXP (r + 1)) =
            qcoefficient (&1) f p * qcoefficient (&1) f (p EXP r) -
            (if p divides N then Cx(&0) else Cx(&p) pow (k - 1)) *
            qcoefficient (&1) f (p EXP (r - 1))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    REWRITE_TAC[EXP_ADD; EXP_1] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    MATCH_MP_TAC NORMNEW_QCOEFF_UOP THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `k:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_0 N) f` ASSUME_TAC THENL
   [UNDISCH_TAC `normnew N k f` THEN SIMP_TAC[normnew; newform; IN_NEWSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ coprime(p,N)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `p:num`; `k:num`; `f:complex->complex`]
    HECKE_QCOEFF_GAMMA0) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (hecke p k f) =
       qcoefficient (&1) (\z. qcoefficient (&1) f p * f z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NORMNEW_HECKE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`k:num`; `N:num`; `qcoefficient (&1) f p`; `f:complex->complex`]
    QCOEFF_GAMMA0_CMUL) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN(MP_TAC o C AP_THM `p EXP r`) THEN
  ASM_SIMP_TAC[HECKECOEFF_PRIME_PRIMEPOW] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Euler product of a normalized newform.                                *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_eulerlevel_saved_interface;;
