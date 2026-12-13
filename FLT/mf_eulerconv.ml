(* ========================================================================= *)
(* Hecke eigenforms, after Hecke. Let f be in S_k(N,chi)                     *)
(* with q-coefficients a and a(1) = 1, and let heckerel chi k a be the       *)
(* conjunction of a(m n) = a(m) a(n) for coprime m and n, and                *)
(* a(p^(r+1)) = a(p) a(p^r) - chi(p) p^(k-1) a(p^(r-1)) for primes p and     *)
(* r >= 1. Then f is an eigenform of every heckew chi n k iff heckerel chi k *)
(* a holds. For p dividing N, chi(p) = 0 and heckew chi p k is U_p.          *)
(*                                                                           *)
(* Eigenforms and relations. With a(1) = 1 the eigenvalue of heckew chi n k  *)
(* is a(n) (HECKEW_EIGENVALUE), and the algebra relations of the Hecke       *)
(* operators read at q^1 give the relations (EIGEN_HECKEREL). Conversely the *)
(* coefficients of heckew chi p k f are a(p m) + chi(p) p^(k-1) a(m/p),      *)
(* which the relations turn into a(p) a(m) (HECKEREL_PRIME_EIGEN). Prime     *)
(* powers follow by induction and coprime products by INDUCT_COPRIME         *)
(* (HECKEREL_EIGEN, EIGENFORM_IFF_HECKEREL). This needs no newform theory.   *)
(* ========================================================================= *)

needs "FLT/mf_weil.ml";;
let mf_eulerconv_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Hecke eigenforms and the relations between their coefficients.            *)
(* ------------------------------------------------------------------------- *)

let heckerel = new_definition
 `heckerel (chi:num->complex) k (a:num->complex) <=>
    (!m n. coprime(m,n) ==> a(m * n) = a m * a n) /\
    (!p r. prime p /\ 1 <= r
           ==> a(p EXP (r + 1)) =
               a p * a(p EXP r) -
               chi p * Cx(&p) pow (k - 1) * a(p EXP (r - 1)))`;;

let QEXP1_UHP_EQ = prove
 (`!f g. qexp1 f /\ qexp1 g /\ qcoefficient (&1) f = qcoefficient (&1) g
         ==> !z. z IN upper_halfplane ==> f z = g z`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. qcoefficient (&1) g n * nome (&1) z pow n`; `from 0`] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let QEXP1_SCALAR_EQ = prove
 (`!f c1 c2.
        qexp1 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
        (!z. z IN upper_halfplane ==> c1 * f z = c2 * f z)
        ==> c1 = c2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) (\z. c1 * f z) =
      qcoefficient (&1) (\z. c2 * f z)`
  MP_TAC THENL
  [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[QEXP1_CMUL] THEN DISCH_THEN(MP_TAC o C AP_THM `1`) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID]);;

let HECKEW_EIGENVALUE = prove
 (`!wt n k f c.
        ~(n = 0) /\ 1 <= k /\ qexp1 f /\ wt 1 = Cx(&1) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!z. z IN upper_halfplane ==> heckew wt n k f z = c * f z)
        ==> c = qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`wt:num->complex`; `n:num`; `k:num`; `f:complex->complex`]
    QEXP1_HECKEW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `qcoefficient (&1) (heckew wt n k f) =
      qcoefficient (&1) (\z. c * f z)`
  SUBST1_TAC THENL
  [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[QEXP1_CMUL] THEN DISCH_THEN(MP_TAC o C AP_THM `1`) THEN
  ASM_REWRITE_TAC[HECKEWCOEFF_AT_1; COMPLEX_MUL_LID; COMPLEX_MUL_RID]);;

let EIGEN_HECKEREL = prove
 (`!N k chi f.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        modular_form_char k N chi f /\ qcoefficient (&1) f 1 = Cx(&1) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> heckew chi n k f z = qcoefficient (&1) f n * f z)
        ==> heckerel chi k (qcoefficient (&1) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_CHAR]; ALL_TAC] THEN
  REWRITE_TAC[heckerel] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `m = 0` THENL
     [UNDISCH_TAC `coprime(m,n)` THEN ASM_REWRITE_TAC[COPRIME_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THENL
     [UNDISCH_TAC `coprime(m,n)` THEN ASM_REWRITE_TAC[COPRIME_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC QEXP1_SCALAR_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `heckew chi m k (heckew chi n k f) z =
      qcoefficient (&1) f n * qcoefficient (&1) f m * f z`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `heckew chi m k (\w. qcoefficient (&1) f n * f w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKEW_UHP_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKEW_CMUL]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`; `f:complex->complex`;
                  `m:num`; `n:num`; `0`; `0`] HECKEW_CHAR_ALGEBRA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[MULT_EQ_0] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING `x + K * y = c * w ==> x = c * w - K * y`) THEN
  MATCH_MP_TAC QEXP1_SCALAR_EQ THEN EXISTS_TAC `f:complex->complex` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `heckew chi p k (heckew chi (p EXP r) k f) z =
    qcoefficient (&1) f (p EXP r) * qcoefficient (&1) f p * f z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `heckew chi p k (\w. qcoefficient (&1) f (p EXP r) * f w) z`
    THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKEW_UHP_EQ THEN ASM_SIMP_TAC[EXP_EQ_0];
      ASM_SIMP_TAC[HECKEW_CMUL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`; `f:complex->complex`;
                `0`; `0`; `p:num`; `r:num`] HECKEW_CHAR_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_SIMP_TAC[EXP_EQ_0] THEN CONV_TAC COMPLEX_RING);;

let HECKEREL_PRIME_EIGEN = prove
 (`!N k chi f p.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        cusp_form_char k N chi f /\ heckerel chi k (qcoefficient (&1) f) /\
            prime p
        ==> !z. z IN upper_halfplane
            ==> heckew chi p k f z = qcoefficient (&1) f p * f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 f /\ ~(p = 0) /\ (chi:num->complex) 1 = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_CUSP_CHAR; PRIME_0; DIRICHLET_CHARACTER_EQ_1];
    ALL_TAC] THEN
  MATCH_MP_TAC QEXP1_UHP_EQ THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[QEXP1_HECKEW; QEXP1_CMUL] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  ASM_SIMP_TAC[HECKEWCOEFF_PRIME] THEN
  ASM_CASES_TAC `m = 0` THENL
   [SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)` ASSUME_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_CHAR_QCOEFF_0 THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_0; DIV_0] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    ASSUME_TAC)) THEN
  ABBREV_TAC `e = index p m` THEN
  UNDISCH_TAC `heckerel chi k (qcoefficient (&1) f)` THEN
  REWRITE_TAC[heckerel] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!j. coprime(p EXP j,m1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_LEXP]; ALL_TAC] THEN
  ASM_CASES_TAC `e = 0` THENL
   [ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN
    SUBGOAL_THEN `~(p divides m1)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[COPRIME_PRIME_EQ; PRIME_COPRIME_EQ; DIVIDES_REFL;
                    COPRIME_SYM; PRIME_1];
      ASM_SIMP_TAC[COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides p EXP e * m1` (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC DIVIDES_RMUL THEN MATCH_MP_TAC DIVIDES_REXP THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p * p EXP e * m1 = p EXP (e + 1) * m1 /\
    (p EXP e * m1) DIV p = p EXP (e - 1) * m1`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[EXP_ADD; EXP_1] THEN ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      SUBGOAL_THEN `p EXP e = p * p EXP (e - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_1] THEN CONV_TAC COMPLEX_RING);;

let HECKEW_CHAR_MUL_COPRIME = prove
 (`!N chi k f m n z.
        ~(N = 0) /\ dirichlet_character N chi /\ 1 <= k /\
        modular_form_char k N chi f /\
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\ z IN upper_halfplane
        ==> heckew chi m k (heckew chi n k f) z = heckew chi (m * n) k f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`; `f:complex->complex`;
                `m:num`; `n:num`; `0`; `0`] HECKEW_CHAR_ALGEBRA) THEN
  ASM_SIMP_TAC[]);;

let HECKEW_CHAR_PRIME_POWER = prove
 (`!N chi k f p r z.
        ~(N = 0) /\ dirichlet_character N chi /\ 1 <= k /\
        modular_form_char k N chi f /\ prime p /\ 1 <= r /\
            z IN upper_halfplane
        ==> heckew chi p k (heckew chi (p EXP r) k f) z =
            heckew chi (p EXP (r + 1)) k f z +
            chi p * Cx(&p) pow (k - 1) * heckew chi (p EXP (r - 1)) k f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`; `f:complex->complex`;
                `0`; `0`; `p:num`; `r:num`] HECKEW_CHAR_ALGEBRA) THEN
  ASM_SIMP_TAC[]);;

let HECKEREL_EIGEN = prove
 (`!N k chi f.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        cusp_form_char k N chi f /\ qcoefficient (&1) f 1 = Cx(&1) /\
        heckerel chi k (qcoefficient (&1) f)
        ==> !n z. ~(n = 0) /\ z IN upper_halfplane
                  ==> heckew chi n k f z = qcoefficient (&1) f n * f z`,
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
        ==> !r. (!z. z IN upper_halfplane
                     ==> heckew chi (p EXP r) k f z =
                         qcoefficient (&1) f (p EXP r) * f z) /\
                (!z. z IN upper_halfplane
                     ==> heckew chi (p EXP (r + 1)) k f z =
                         qcoefficient (&1) f (p EXP (r + 1)) * f z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
         ==> heckew chi p k f z = qcoefficient (&1) f p * f z`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKEREL_PRIME_EIGEN THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    POP_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REWRITE_TAC[ADD1] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`; `f:complex->complex`;
                  `p:num`; `r + 1`; `z:complex`] HECKEW_CHAR_PRIME_POWER) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1 /\ (r + 1) - 1 = r`] THEN
    SUBGOAL_THEN
     `heckew chi p k (heckew chi (p EXP (r + 1)) k f) z =
      qcoefficient (&1) f (p EXP (r + 1)) * qcoefficient (&1) f p * f z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `heckew chi p k (\w. qcoefficient (&1) f (p EXP (r + 1)) * f w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKEW_UHP_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKEW_CMUL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `heckerel chi k (qcoefficient (&1) f)` THEN
    REWRITE_TAC[heckerel] THEN
    DISCH_THEN(MP_TAC o SPECL [`p:num`; `r + 1`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1 /\ (r + 1) - 1 = r`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 < n
        ==> !z. z IN upper_halfplane
            ==> heckew chi n k f z = qcoefficient (&1) f n * f z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INDUCT_COPRIME THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(m = 0) /\ ~(n = 0)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`N:num`; `chi:num->complex`; `k:num`;
                    `f:complex->complex`; `m:num`; `n:num`; `z:complex`]
        HECKEW_CHAR_MUL_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `heckew chi m k (\w. qcoefficient (&1) f n * f w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKEW_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[HECKEW_CMUL] THEN
      UNDISCH_TAC `heckerel chi k (qcoefficient (&1) f)` THEN
      REWRITE_TAC[heckerel] THEN
      DISCH_THEN(MP_TAC o SPECL [`m:num`; `n:num`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN DISCH_TAC THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LID];
    SUBGOAL_THEN `1 < n` (fun th -> ASM_SIMP_TAC[th]) THEN ASM_ARITH_TAC]);;

let EIGENFORM_IFF_HECKEREL = prove
 (`!N k chi f.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        cusp_form_char k N chi f /\ qcoefficient (&1) f 1 = Cx(&1)
        ==> ((!n. ~(n = 0)
                  ==> ?c. !z. z IN upper_halfplane
                      ==> heckew chi n k f z = c * f z) <=>
             heckerel chi k (qcoefficient (&1) f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `qexp1 f /\ modular_form_char k N chi f /\ (chi:num->complex) 1 = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_CUSP_CHAR; CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR;
                  DIRICHLET_CHARACTER_EQ_1];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC EIGEN_HECKEREL THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    SUBGOAL_THEN `c = qcoefficient (&1) f n` (SUBST_ALL_TAC o SYM) THENL
     [MATCH_MP_TAC HECKEW_EIGENVALUE THEN
      MAP_EVERY EXISTS_TAC [`chi:num->complex`; `k:num`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXISTS_TAC `qcoefficient (&1) f n` THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
      HECKEREL_EIGEN) THEN
    ASM_SIMP_TAC[]]);;

let PRIME_DIVISORS_FINITE = prove
 (`!n. ~(n = 0) ==> FINITE {p | prime p /\ p divides n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{d | d divides n}` THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  SET_TAC[]);;

the_interface := mf_eulerconv_saved_interface;;
