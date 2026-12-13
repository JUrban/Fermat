(* ========================================================================= *)
(* Langlands-Tunnell at 3, the Rankin-Selberg inequality: the theta series   *)
(* and the Eisenstein series cbd_rs_eis of a pair of Gaussian tensors on GL2 *)
(* of the adeles of a number field k (definitions: FLT/cbd_rs_defs.ml).      *)
(*                                                                           *)
(*   RS_TENSOR_ROW          the tensor as a product of two Gaussian factors  *)
(*   RS_PAIR_CHARACTER      xc1 * cnj xc2 * |.|^-2 is a Hecke character of   *)
(*                          modulus 0 for xc1, xc2 of modulus 1              *)
(*   RS_TENSOR_STABILIZER   the tensor of the cosets 0 + d O, 1 + d O is     *)
(*                          fixed by the maximal compact matrices that are   *)
(*                          1 modulo d                                       *)
(*   RS_THETA_SUMMABLE      the theta series converges                       *)
(*   RS_THETA_BOUND_LARGE   bound of the theta series by |t|^-r, r >= 1      *)
(*   RS_THETA_BOUND_SMALL   bound of the theta series through the Poisson    *)
(*                          formula                                          *)
(*   RS_EIS_INTEGRABLE      the integrand of the Eisenstein series is        *)
(*                          integrable over a fundamental domain of the      *)
(*                          principal ideles for x > 1                       *)
(*   RS_EIS_LEFT_INVARIANT, RS_EIS_CENTRE, RS_EIS_RIGHT_INVARIANT,           *)
(*   RS_EIS_CONTINUOUS, RS_EIS_DOMAIN_INDEPENDENT                            *)
(*                          the Eisenstein series is invariant under GL2(k)  *)
(*                          on the left, transforms by cnj(et u) under the   *)
(*                          centre, is invariant under the stabilizer of the *)
(*                          tensor on the right, continuous on GL2 of the    *)
(*                          adeles, and independent of the fundamental       *)
(*                          domain.                                          *)
(*                                                                           *)
(* Route.                                                                    *)
(*  1. Algebra of rows: the theta series at gx w is the lattice sum of the   *)
(*     tensor at the rows of gx multiplied by w; scalar matrices on either   *)
(*     side multiply the idele t; a matrix of GL2(k) on the left reindexes   *)
(*     the lattice (RSEA_THETA_RIGHT_MUL, _LSCALAR, _RSCALAR, _LEFT).        *)
(*  2. The stabilizer: the statement of FLT/cbd_rs_lattice.ml on the         *)
(*     maximal compact subgroup, evaluated at the pair (0, (0,1)),           *)
(*     identifies the                                                        *)
(*     cosets (RSEA_TENSOR_COMPACT, RSEA_TENSOR_STABILIZER).                 *)
(*  3. In Iwasawa coordinates gx = N(x0) diag(u1,u2) v the finite partial    *)
(*     sums of the norms split at a1 = 0 and are bounded by the two lattice  *)
(*     sum bounds of FLT/cbd_rs_lattice.ml, uniformly in v through the       *)
(*     finitely many pairs of cosets (RSEA_PAIR_PARTIAL,                     *)
(*     RSEA_THETA_PARTIAL); this gives                                       *)
(*     convergence and the bound for large |t|. For small |t| the Poisson    *)
(*     formula for a pair with the term at (0,0) split off, and the          *)
(*     dual sum bounded through the Fourier majorants (RSEA_PAIR_SMALL).     *)
(*  4. Continuity: for w in an explicit open neighbourhood of 1 in GL2 of    *)
(*     the adeles (finite parts of the entries of w and of its inverse       *)
(*     integral and preserving the cosets, infinite parts close to 1) the    *)
(*     tensor with c at a row times w differs from the tensor at the row by  *)
(*     at most e times the tensor with c / 2 (RSEA_NBHD), hence the same     *)
(*     for the theta series (RSEA_THETA_PERTURB). This gives continuity in   *)
(*     the idele t (scalar matrices) and, with the integrability of the      *)
(*     majorant, continuity of the integral in gx.                           *)
(*  5. Integrability for x > 1: the bound for large |t| with r = 2x + 1      *)
(*     where 1 < |t| and with r = 1 where |t| <= 1, against the two norm     *)
(*     integrals of FLT/idelefundomain.ml (RSEA_THETA_MAJORANT).             *)
(*  6. The centre and the independence of the domain: translation of the     *)
(*     variable of integration by an idele and the comparison of two         *)
(*     fundamental domains (FLT/fundomain_unfold.ml).                        *)
(*                                                                           *)
(* The file uses ADELIC_GAUSSIAN_LATTICE_SUM_IDELE_BOUND,                    *)
(* ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND,                          *)
(* ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_PAIR,                            *)
(* SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR,                             *)
(* ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT,                                   *)
(* ADELIC_GAUSSIAN_TENSOR_FOURIER_MAJORANT,                                  *)
(* ADELIC_GAUSSIAN_TENSOR_PAIR_MAXIMAL_COMPACT (FLT/cbd_rs_lattice.ml).      *)
(*                                                                           *)
(* Loading: the needs lines below, in this order (FLT/thetasum.ml            *)
(* first); the file pins the numeral priorities after them and restores the  *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 116 of 135 theorems of this file are kept.    *)


let cbd_rs_eisenstein_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/fundomain_unfold.ml";;
(* ADELIC_GAUSSIAN_LATTICE_SUM_IDELE_BOUND,                                  *)
(* ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND,                          *)
(* ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_PAIR,                            *)
(* SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR,                             *)
(* ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT,                                   *)
(* ADELIC_GAUSSIAN_TENSOR_FOURIER_MAJORANT,                                  *)
(* ADELIC_GAUSSIAN_TENSOR_PAIR_MAXIMAL_COMPACT.                              *)
type_invention_error := false;;
needs "FLT/cbd_rs_lattice.ml";;
type_invention_error := true;;

let cbd_rs_eisenstein_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Exponentials of nearby exponents: if |p' - p| <= dl * p with dl <= 1/4    *)
(* then |exp(-c p') - exp(-c p)| <= 4 dl exp(-(c/2) p).                      *)
(* ------------------------------------------------------------------------- *)

let REAL_EXP_NEG_DIFF_LE = prove
 (`!a b. a <= b ==> exp(--a) - exp(--b) <= (b - a) * exp(--a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp(--b) = exp(--a) * exp(--(b - a))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `x - x * e <= d * x <=> x * (&1 - e) <= x * d`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MP_TAC(SPEC `--(b - a):real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC);;

let REAL_MUL_EXP_NEG_LE_1 = prove
 (`!s. s * exp(--s) <= &1`,
  GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `exp(s) * exp(--s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPEC `s:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ADD_RINV; REAL_EXP_0; REAL_LE_REFL]]);;

let REAL_EXP_NEG_PERTURB_BOUND = prove
 (`!c p p' dl.
        &0 < c /\ &0 <= p /\ &0 <= dl /\ dl <= &1 / &4 /\
        abs(p' - p) <= dl * p
        ==> abs(exp(--c * p') - exp(--c * p)) <=
            &4 * dl * exp(--(c / &2) * p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_LNEG] THEN
  SUBGOAL_THEN
   `&0 <= c * p /\ abs(c * p' - c * p) <= c * dl * p /\
    &3 / &4 * c * p <= c * p'`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < c ==> abs c = c`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_ARITH `&3 / &4 * c * p = c * (&3 / &4 * p)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC(ISPECL [`dl:real`; `&1 / &4`; `p:real`] REAL_LE_RMUL) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c * p) * exp(--(&3 / &4 * c * p)) <= &4 * exp(--(c / &2 * p))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `exp(--(&3 / &4 * c * p)) =
      exp(--(c / &2 * p)) * exp(--(c * p / &4))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`exp(--(c / &2 * p))`;
                   `(c * p / &4) * exp(--(c * p / &4))`; `&1`]
      REAL_LE_LMUL) THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_MUL_EXP_NEG_LE_1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(c * dl * p) * exp(--(&3 / &4 * c * p))` THEN
  CONJ_TAC THENL
   [DISJ_CASES_TAC(REAL_ARITH `c * p' <= c * p \/ c * p <= c * p'`) THENL
     [MP_TAC(ISPECL [`c * p':real`; `c * p:real`] REAL_EXP_NEG_DIFF_LE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `exp(--(c * p)) <= exp(--(c * p'))` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `(c * p - c * p') * exp(--(c * p'))` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
      ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`c * p:real`; `c * p':real`] REAL_EXP_NEG_DIFF_LE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `exp(--(c * p')) <= exp(--(c * p))` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `(c * p' - c * p) * exp(--(c * p))` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
      ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL [`dl:real`; `(c * p) * exp(--(&3 / &4 * c * p))`;
                   `&4 * exp(--(c / &2 * p))`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A row vector (a,b) of complex numbers times a 2 x 2 matrix that is        *)
(* h-close to the identity: the sum of the squares of the norms changes by   *)
(* at most 8 h times itself; the same summed over a finite index set.        *)
(* ------------------------------------------------------------------------- *)

let REAL_SQUARE_PERTURB_BOUND = prove
 (`!x y w h n.
        &0 <= x /\ &0 <= y /\ &0 <= h /\ h <= &1 /\ &0 <= n /\
        w <= h * (x + y) /\ abs(n - x) <= w
        ==> abs(n pow 2 - x pow 2) <= h * (&5 * x pow 2 + &3 * y pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= w /\ h * (x + y) <= x + y` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `&1`; `x + y:real`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `w * (&2 * x + w)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `n pow 2 - x pow 2 = (n - x) * (n + x)`;
                REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(h * (x + y)) * (&2 * x + (x + y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `x - y:real` REAL_LE_SQUARE) THEN REAL_ARITH_TAC);;

let COMPLEX_NORM_ROW_LE = prove
 (`!(a:complex) b u v h.
        norm u <= h /\ norm v <= h
        ==> norm(a * u + b * v) <= h * (norm a + norm b)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `norm(a * u:complex) + norm(b * v:complex)` THEN
  REWRITE_TAC[NORM_TRIANGLE; COMPLEX_NORM_MUL] THEN
  MP_TAC(ISPECL [`norm(a:complex)`; `norm(u:complex)`; `h:real`]
    REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`norm(b:complex)`; `norm(v:complex)`; `h:real`]
    REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC);;

let COMPLEX_ROW_NORM_PERTURB = prove
 (`!(a:complex) b al be ga de h.
        &0 <= h /\ h <= &1 /\
        norm(al - Cx(&1)) <= h /\ norm be <= h /\
        norm ga <= h /\ norm(de - Cx(&1)) <= h
        ==> abs((norm(a * al + b * ga) pow 2 +
                 norm(a * be + b * de) pow 2) -
                (norm a pow 2 + norm b pow 2)) <=
            (&8 * h) * (norm a pow 2 + norm b pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:complex`; `b:complex`; `al - Cx(&1)`; `ga:complex`;
                 `h:real`] COMPLEX_NORM_ROW_LE) THEN
  MP_TAC(ISPECL [`a:complex`; `b:complex`; `be:complex`; `de - Cx(&1)`;
                 `h:real`] COMPLEX_NORM_ROW_LE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`norm(a:complex)`; `norm(b:complex)`;
                 `norm(a * (al - Cx(&1)) + b * ga)`; `h:real`;
                 `norm(a * al + b * ga)`] REAL_SQUARE_PERTURB_BOUND) THEN
  MP_TAC(ISPECL [`norm(b:complex)`; `norm(a:complex)`;
                 `norm(a * be + b * (de - Cx(&1)))`; `h:real`;
                 `norm(a * be + b * de)`] REAL_SQUARE_PERTURB_BOUND) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  SUBGOAL_THEN
   `a * al + b * ga = a + (a * (al - Cx(&1)) + b * ga) /\
    a * be + b * de = b + (a * be + b * (de - Cx(&1)))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [CONJ_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ANTS_TAC THENL
   [TRY CONJ_TAC THEN (ASM_REAL_ARITH_TAC ORELSE CONV_TAC NORM_ARITH);
    DISCH_TAC] THEN
  ANTS_TAC THENL
   [TRY CONJ_TAC THEN (ASM_REAL_ARITH_TAC ORELSE CONV_TAC NORM_ARITH);
    DISCH_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let SUM_ROW_NORM_PERTURB = prove
 (`!(s:B->bool) (x:B->complex) y al be ga de h.
        FINITE s /\ &0 <= h /\ h <= &1 /\
        (!e. e IN s
             ==> norm(al e - Cx(&1)) <= h /\ norm(be e) <= h /\
                 norm(ga e) <= h /\ norm(de e - Cx(&1)) <= h)
        ==> abs((sum s (\e. norm(x e * al e + y e * ga e) pow 2) +
                 sum s (\e. norm(x e * be e + y e * de e) pow 2)) -
                (sum s (\e. norm(x e) pow 2) +
                 sum s (\e. norm(y e) pow 2))) <=
            (&8 * h) * (sum s (\e. norm(x e) pow 2) +
                        sum s (\e. norm(y e) pow 2))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_ADD; GSYM SUM_SUB; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPLEX_ROW_NORM_PERTURB THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum over pairs of terms f a * h a b, bounded through the row     *)
(* a = z0 and the other rows: the sums of f off z0 are at most b1, the sums  *)
(* of h a over the second components are at most b2 for a not z0 and at most *)
(* b3 for a = z0.                                                            *)
(* ------------------------------------------------------------------------- *)

let SUM_PAIR_FIBRE_BOUND = prove
 (`!(s:B#C->bool) (f:B->real) (h:B->C->real) z0 b1 b2 b3.
        FINITE s /\ (!a. &0 <= f a) /\ &0 <= b2 /\
        (!t. FINITE t /\ t SUBSET IMAGE FST s /\ ~(z0 IN t)
             ==> sum t f <= b1) /\
        (!a t. a IN IMAGE FST s /\ ~(a = z0) /\ FINITE t /\
               t SUBSET IMAGE SND s
               ==> sum t (h a) <= b2) /\
        (!t. FINITE t /\ t SUBSET {b | (z0,b) IN s} ==> sum t (h z0) <= b3)
        ==> sum s (\(a,b). f a * h a b) <= f z0 * b3 + b1 * b2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "h1")
     (CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "h3")))))) THEN
  REWRITE_TAC[LAMBDA_PAIR] THEN
  SUBGOAL_THEN
   `s = {p:B#C | p IN s /\ FST p = z0} UNION
        {p | p IN s /\ ~(FST p = z0)}`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum {p:B#C | p IN s /\ FST p = z0}
          (\p. (f:B->real) z0 * (h:B->C->real) z0 (SND p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`SND:B#C->C`; `(h:B->C->real) z0`;
                   `{p:B#C | p IN s /\ FST p = z0}`] SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      MESON_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "h3" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
                FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST:B#C->B`;
    `\p:B#C. (f:B->real)(FST p) * (h:B->C->real) (FST p) (SND p)`;
    `{p:B#C | p IN s /\ ~(FST p = z0)}`] SUM_IMAGE_GEN) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE FST {p:B#C | p IN s /\ ~(FST p = z0)})
        (\a. (f:B->real) a * b2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `q:B#C` THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {p:B#C | (p IN s /\ ~(FST p = z0)) /\ FST p = FST(q:B#C)}
          (\p. (f:B->real)(FST q) * (h:B->C->real) (FST q) (SND p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`SND:B#C->C`; `(h:B->C->real) (FST(q:B#C))`;
      `{p:B#C | (p IN s /\ ~(FST p = z0)) /\ FST p = FST(q:B#C)}`]
     SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      MESON_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "h2" MATCH_MP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `s:B#C->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      SET_TAC[]];
    REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "h1" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many properties that are monotone in a real bound hold with one  *)
(* common bound.                                                             *)
(* ------------------------------------------------------------------------- *)

let FINITE_UNIFORM_REAL_BOUND = prove
 (`!(P:B->real->bool).
        (!x b b'. P x b /\ b <= b' ==> P x b')
        ==> !s. FINITE s
                ==> (!x. x IN s ==> ?b. P x b)
                    ==> ?b. &0 <= b /\ !x. x IN s ==> P x b`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `&0` THEN REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `t:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:real`) ASSUME_TAC) THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max b1 b2` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_MESON_TAC[REAL_ARITH `b1 <= max b1 b2 /\ b2 <= max b1 b2`]]);;

(* ------------------------------------------------------------------------- *)
(* The finite partial sums of a summable family of nonnegative real numbers  *)
(* (as complex numbers) are at most the norm of the sum.                     *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_POS_PARTIAL_NORM_LE = prove
 (`!(s:B->bool) (f:B->complex) t.
        family_summable s f /\
        (!x. x IN s ==> real(f x) /\ &0 <= Re(f x)) /\
        FINITE t /\ t SUBSET s
        ==> sum t (\x. norm(f x)) <= norm(family_sum s f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B->bool`; `f:B->complex`;
                 `family_sum s (f:B->complex)`] FAMILY_SUMS_RE) THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:B->bool`; `\x:B. lift(Re((f:B->complex) x))`;
                 `lift(Re(family_sum s (f:B->complex)))`; `t:B->bool`]
    FAMILY_SUMS_DROP_PARTIAL_LE) THEN
  ASM_SIMP_TAC[LIFT_DROP; DROP_VSUM; o_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `sum t (\x:B. norm((f:B->complex) x)) = sum t (\x. Re(f x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC REAL_NORM_POS THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC `family_sum s (f:B->complex)` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REAL_ARITH_TAC);;

(* A finite partial sum of norms that is dominated term by term by e times a *)
(* summable family of nonnegative real numbers is at most e times the norm   *)
(* of the sum of that family.                                                *)

let SUM_NORM_LE_FAMILY_SUM_DOMINATED = prove
 (`!(sidx:B->bool) (f:B->complex) (hf:B->complex) e s.
        FINITE s /\ s SUBSET sidx /\ &0 <= e /\
        family_summable sidx hf /\
        (!x. x IN sidx ==> real(hf x) /\ &0 <= Re(hf x)) /\
        (!x. x IN s ==> norm(f x) <= e * norm(hf x))
        ==> sum s (\x. norm(f x)) <= e * norm(family_sum sidx hf)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum s (\x:B. e * norm((hf:B->complex) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FAMILY_SUM_POS_PARTIAL_NORM_LE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Measurable and integrable functions: continuous functions on a space with *)
(* a Radon measure are measurable; a measurable function whose norm is       *)
(* dominated by an integrable real function is integrable, and the norm of   *)
(* its integral is at most the integral of the dominating function (the      *)
(* forms with values in real^N, and without the factor 2, of                 *)
(* MEASURE_INTEGRABLE_COMPLEX_DOMINATED and MEASURE_INTEGRAL_COMPLEX_NORM_LE *)
(* of FLT/cbd_rs_eisbound.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_RADON_CONTINUOUS_MAP = prove
 (`!(top:B topology) (m:B measure_space) (f:B->real^N).
        radon_measure top m /\ continuous_map (top,euclidean) f
        ==> measure_measurable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclidean:(real^N)topology` THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN]);;

let MEASURE_INTEGRABLE_NORM_DOMINATED = prove
 (`!(m:B measure_space) (f:B->real^N) (h:B->real).
        measure_measurable m f /\ measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(f x) <= h x)
        ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x. (f:B->real^N) x$i))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `measure_measurable m (f:B->real^N)` THEN
    REWRITE_TAC[MEASURE_MEASURABLE_REAL; MEASURE_MEASURABLE_COMPONENTWISE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x:B. abs((f:B->real^N) x$i)`;
                 `h:B->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    TRANS_TAC REAL_LE_TRANS `norm((f:B->real^N) x)` THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM]]);;

let MEASURE_INTEGRAL_NORM_LE_REAL_INTEGRAL = prove
 (`!(m:B measure_space) (f:B->real^N) (h:B->real).
        measure_integrable m f /\ measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(f x) <= h x)
        ==> norm(measure_integral m f) <= measure_real_integral m h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEASURE_INTEGRAL_NORM_LE) THEN
  TRANS_TAC REAL_LE_TRANS
   `measure_real_integral m (\x:B. norm((f:B->real^N) x))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over a left translate of a measurable set (the local lemma      *)
(* transint of IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0 in the *)
(* form with left_coset); FUNDAMENTAL_DOMAIN_INTEGRAL_EQ for a countable     *)
(* subgroup of a group acting by left translations (left invariant           *)
(* measure): an invariant measurable function has the same integral over two *)
(* fundamental domains; hence the integral of a translate of such a function *)
(* over a fundamental domain is the integral of the function (abelian        *)
(* group).                                                                   *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_COSET = prove
 (`!(G:B group) (m:B measure_space) a s (h:B->real^N).
        left_invariant_measure G m /\ a IN group_carrier G /\
        s IN measure_sets m
        ==> (measure_integrable (restrict_measure m (left_coset G a s)) h <=>
             measure_integrable (restrict_measure m s)
                                (\x. h(group_mul G a x))) /\
            measure_integral (restrict_measure m (left_coset G a s)) h =
            measure_integral (restrict_measure m s)
                             (\x. h(group_mul G a x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (a:B) s IN measure_sets m` ASSUME_TAC THENL
   [ASM_MESON_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> (group_mul G a x IN left_coset G a s <=> x IN s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x:B = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[GROUP_MUL_LCANCEL; SUBSET];
      DISCH_TAC THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:B->real.
      (measure_real_integrable (restrict_measure m (left_coset G a s)) k <=>
       measure_real_integrable (restrict_measure m s)
                               (\x. k(group_mul G a x))) /\
      measure_real_integral (restrict_measure m (left_coset G a s)) k =
      measure_real_integral (restrict_measure m s) (\x. k(group_mul G a x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:B group`; `m:B measure_space`; `a:B`;
      `\y:B. if y IN left_coset G a s then (k:B->real) y else &0`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (restrict_measure m (left_coset G a s))
                       (h:B->real^N) <=>
    measure_integrable (restrict_measure m s) (\x. h(group_mul G a x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `measure_integrable (restrict_measure m s)
                       (\x. (h:B->real^N)(group_mul G a x))`
  THENL
   [ASM_SIMP_TAC[measure_integral; CART_EQ; LAMBDA_BETA];
    ASM_REWRITE_TAC[measure_integral]]);;

let FUNDAMENTAL_DOMAIN_INTEGRAL_EQ_SUBGROUP = prove
 (`!(G:B group) (m:B measure_space) gam s t (f:B->real^N).
        left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m s /\
        fundamental_domain gam (group_mul G) m t /\
        measure_measurable m f /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> f(group_mul G z x) = f x)
        ==> (measure_integrable (restrict_measure m s) f <=>
             measure_integrable (restrict_measure m t) f) /\
            measure_integral (restrict_measure m s) f =
            measure_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN `gam SUBSET group_carrier(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN gam
        ==> pushforward_measure (group_mul G z) (group_carrier G) m =
            (m:B measure_space)`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (gam:B->bool)`; `group_mul G:B->B->B`;
    `m:B measure_space`; `s:B->bool`; `t:B->bool`;
    `f:B->real^N`] FUNDAMENTAL_DOMAIN_INTEGRAL_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_ACTION_SUBGROUP_TRANSLATION];
    REWRITE_TAC[]]);;

let FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATE = prove
 (`!(G:B group) (m:B measure_space) gam s a (f:B->real^N).
        abelian_group G /\ left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m s /\
        a IN group_carrier G /\ measure_measurable m f /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> f(group_mul G z x) = f x)
        ==> (measure_integrable (restrict_measure m s)
                                (\x. f(group_mul G a x)) <=>
             measure_integrable (restrict_measure m s) f) /\
            measure_integral (restrict_measure m s)
                             (\x. f(group_mul G a x)) =
            measure_integral (restrict_measure m s) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN `gam SUBSET group_carrier(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `gam:B->bool`; `m:B measure_space`;
                 `s:B->bool`; `a:B`] FUNDAMENTAL_DOMAIN_LEFT_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:B group`; `m:B measure_space`; `a:B`; `s:B->bool`; `f:B->real^N`]
   LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_INTEGRAL_EQ_SUBGROUP THEN
  MAP_EVERY EXISTS_TAC [`G:B group`; `gam:B->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuity into a Euclidean space by neighbourhoods, and for a function   *)
(* on a topological group by estimates of f(x * w) - f(x) for w in a         *)
(* neighbourhood of the identity. Open sets given by finitely many open      *)
(* conditions.                                                               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_EUCLIDEAN_NEIGHBOURHOOD = prove
 (`!(top:B topology) (f:B->real^N).
        (!x e. x IN topspace top /\ &0 < e
               ==> ?u. open_in top u /\ x IN u /\
                       !y. y IN u ==> norm(f y - f x) < e)
        ==> continuous_map (top,euclidean) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; dist] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `r:real`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[NORM_SUB]);;

let CONTINUOUS_MAP_GROUP_NEIGHBOURHOOD = prove
 (`!(G:B group) (top:B topology) (f:B->real^N).
        topological_group G top /\
        (!x e. x IN group_carrier G /\ &0 < e
               ==> ?u. open_in top u /\ group_id G IN u /\
                       !w. w IN u ==> norm(f(group_mul G x w) - f x) < e)
        ==> continuous_map (top,euclidean) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_NEIGHBOURHOOD THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `e:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `e:real`] o check
   (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `left_coset G (x:B) u` THEN
  MP_TAC(ISPECL [`G:B group`; `top:B topology`; `x:B`; `u:B->bool`]
    OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `group_id G:B` THEN ASM_SIMP_TAC[GROUP_MUL_RID]);;

let OPEN_IN_CONJ = prove
 (`!(top:B topology) P Q.
        open_in top {x | x IN topspace top /\ P x} /\
        open_in top {x | x IN topspace top /\ Q x}
        ==> open_in top {x | x IN topspace top /\ P x /\ Q x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:B | x IN topspace top /\ P x /\ Q x} =
    {x | x IN topspace top /\ P x} INTER {x | x IN topspace top /\ Q x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_SIMP_TAC[OPEN_IN_INTER]]);;

let OPEN_IN_FORALL_FINITE_GSPEC = prove
 (`!(top:B topology) (P:C->B->bool) s.
        FINITE s /\
        (!e. e IN s ==> open_in top {x | x IN topspace top /\ P e x})
        ==> open_in top {x | x IN topspace top /\ !e. e IN s ==> P e x}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{x:B | x IN s} = s`; OPEN_IN_TOPSPACE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `t:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN MATCH_MP_TAC OPEN_IN_CONJ THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Rows (y1,y2) over a commutative ring times a 2 x 2 matrix (wa wb; wc wd)  *)
(* with entries in a subring os: if the matrix maps the row (v1,v2) into the *)
(* product of the cosets v1 + d os and v2 + d os entry by entry, it maps     *)
(* this product of cosets into itself; with an inverse matrix of the same    *)
(* kind, a row is in the product exactly if its image is.                    *)
(* ------------------------------------------------------------------------- *)

let RING_COSET_ROW_FORWARD = prove
 (`!(r:B ring) os d v1 v2 wa wb wc wd y1 y2.
        os subring_of r /\ d IN ring_carrier r /\
        v1 IN ring_carrier r /\ v2 IN ring_carrier r /\
        wa IN os /\ wb IN os /\ wc IN os /\ wd IN os /\
        (?z. z IN os /\ ring_mul r v1 wa = ring_add r v1 (ring_mul r d z)) /\
        (?z. z IN os /\
             ring_mul r v1 wb = ring_add r (ring_0 r) (ring_mul r d z)) /\
        (?z. z IN os /\
             ring_mul r v2 wc = ring_add r (ring_0 r) (ring_mul r d z)) /\
        (?z. z IN os /\ ring_mul r v2 wd = ring_add r v2 (ring_mul r d z)) /\
        (?z. z IN os /\ y1 = ring_add r v1 (ring_mul r d z)) /\
        (?z. z IN os /\ y2 = ring_add r v2 (ring_mul r d z))
        ==> (?z. z IN os /\
                 ring_add r (ring_mul r y1 wa) (ring_mul r y2 wc) =
                 ring_add r v1 (ring_mul r d z)) /\
            (?z. z IN os /\
                 ring_add r (ring_mul r y1 wb) (ring_mul r y2 wd) =
                 ring_add r v2 (ring_mul r d z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 ths)) THEN
    MAP_EVERY (fun (n,th) ->
        X_CHOOSE_THEN (mk_var(n,`:B`)) STRIP_ASSUME_TAC th)
      (zip ["z11"; "z12"; "z21"; "z22"; "zy1"; "zy2"]
           (snd(chop_list 8 ths)))) THEN
  SUBGOAL_THEN `os SUBSET ring_carrier(r:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(wa:B) IN ring_carrier r /\ wb IN ring_carrier r /\
    wc IN ring_carrier r /\ wd IN ring_carrier r /\
    z11 IN ring_carrier r /\ z12 IN ring_carrier r /\
    z21 IN ring_carrier r /\ z22 IN ring_carrier r /\
    zy1 IN ring_carrier r /\ zy2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC
     `ring_add r (ring_add r z11 z21)
                 (ring_add r (ring_mul r zy1 wa) (ring_mul r zy2 wc)):B` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_add r (ring_add r (ring_mul r v1 wa) (ring_mul r v2 wc))
        (ring_mul r d
          (ring_add r (ring_mul r zy1 wa) (ring_mul r zy2 wc))):B` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
    EXISTS_TAC
     `ring_add r (ring_add r z12 z22)
                 (ring_add r (ring_mul r zy1 wb) (ring_mul r zy2 wd)):B` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_add r (ring_add r (ring_mul r v1 wb) (ring_mul r v2 wd))
        (ring_mul r d
          (ring_add r (ring_mul r zy1 wb) (ring_mul r zy2 wd))):B` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[]]);;

let RING_COSET_ROW_STABLE = prove
 (`!(r:B ring) os d v1 v2 wa wb wc wd ja jb jc jd.
        os subring_of r /\ d IN ring_carrier r /\
        v1 IN ring_carrier r /\ v2 IN ring_carrier r /\
        wa IN os /\ wb IN os /\ wc IN os /\ wd IN os /\
        ja IN os /\ jb IN os /\ jc IN os /\ jd IN os /\
        ((?z. z IN os /\ ring_mul r v1 wa = ring_add r v1 (ring_mul r d z)) /\
         (?z. z IN os /\
              ring_mul r v1 wb = ring_add r (ring_0 r) (ring_mul r d z)) /\
         (?z. z IN os /\
              ring_mul r v2 wc = ring_add r (ring_0 r) (ring_mul r d z)) /\
         (?z. z IN os /\
              ring_mul r v2 wd = ring_add r v2 (ring_mul r d z))) /\
        ((?z. z IN os /\ ring_mul r v1 ja = ring_add r v1 (ring_mul r d z)) /\
         (?z. z IN os /\
              ring_mul r v1 jb = ring_add r (ring_0 r) (ring_mul r d z)) /\
         (?z. z IN os /\
              ring_mul r v2 jc = ring_add r (ring_0 r) (ring_mul r d z)) /\
         (?z. z IN os /\
              ring_mul r v2 jd = ring_add r v2 (ring_mul r d z))) /\
        ring_add r (ring_mul r wa ja) (ring_mul r wb jc) = ring_1 r /\
        ring_add r (ring_mul r wa jb) (ring_mul r wb jd) = ring_0 r /\
        ring_add r (ring_mul r wc ja) (ring_mul r wd jc) = ring_0 r /\
        ring_add r (ring_mul r wc jb) (ring_mul r wd jd) = ring_1 r
        ==> !y1 y2.
              y1 IN ring_carrier r /\ y2 IN ring_carrier r
              ==> ((?z. z IN os /\
                        ring_add r (ring_mul r y1 wa) (ring_mul r y2 wc) =
                        ring_add r v1 (ring_mul r d z)) /\
                   (?z. z IN os /\
                        ring_add r (ring_mul r y1 wb) (ring_mul r y2 wd) =
                        ring_add r v2 (ring_mul r d z)) <=>
                   (?z. z IN os /\ y1 = ring_add r v1 (ring_mul r d z)) /\
                   (?z. z IN os /\ y2 = ring_add r v2 (ring_mul r d z)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let ms,rest = chop_list 12 ths in
    let fw,rest' = chop_list 4 rest in
    let fj,rels = chop_list 4 rest' in
    MAP_EVERY ASSUME_TAC ms THEN
    LABEL_TAC "fw" (end_itlist CONJ fw) THEN
    LABEL_TAC "fj" (end_itlist CONJ fj) THEN
    MAP_EVERY ASSUME_TAC rels) THEN
  SUBGOAL_THEN `os SUBSET ring_carrier(r:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(wa:B) IN ring_carrier r /\ wb IN ring_carrier r /\
    wc IN ring_carrier r /\ wd IN ring_carrier r /\
    ja IN ring_carrier r /\ jb IN ring_carrier r /\
    jc IN ring_carrier r /\ jd IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:B ring`; `os:B->bool`; `d:B`; `v1:B`; `v2:B`;
      `ja:B`; `jb:B`; `jc:B`; `jd:B`;
      `ring_add r (ring_mul r y1 wa) (ring_mul r y2 wc):B`;
      `ring_add r (ring_mul r y1 wb) (ring_mul r y2 wd):B`]
     RING_COSET_ROW_FORWARD) THEN
    ANTS_TAC THENL
     [USE_THEN "fj" (fun th -> ASM_REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
      MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add r
        (ring_mul r (ring_add r (ring_mul r y1 wa) (ring_mul r y2 wc)) ja)
        (ring_mul r (ring_add r (ring_mul r y1 wb) (ring_mul r y2 wd)) jc) =
      (y1:B) /\
      ring_add r
        (ring_mul r (ring_add r (ring_mul r y1 wa) (ring_mul r y2 wc)) jb)
        (ring_mul r (ring_add r (ring_mul r y1 wb) (ring_mul r y2 wd)) jd) =
      y2`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL [ALL_TAC; REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add r (ring_mul r wa ja) (ring_mul r wb jc) = ring_1 r /\
        ring_add r (ring_mul r wc ja) (ring_mul r wd jc) = ring_0 r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r y1 wa) (ring_mul r y2 wc))
                         ja)
             (ring_mul r (ring_add r (ring_mul r y1 wb) (ring_mul r y2 wd))
                         jc) = (y1:B)`);
      MP_TAC(RING_RULE
       `ring_add r (ring_mul r wa jb) (ring_mul r wb jd) = ring_0 r /\
        ring_add r (ring_mul r wc jb) (ring_mul r wd jd) = ring_1 r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r y1 wa) (ring_mul r y2 wc))
                         jb)
             (ring_mul r (ring_add r (ring_mul r y1 wb) (ring_mul r y2 wd))
                         jd) = (y2:B)`)] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC RING_COSET_ROW_FORWARD THEN
    USE_THEN "fw" (fun th -> ASM_REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* An invertible 2 x 2 matrix over a commutative ring, acting on rows from   *)
(* the right, permutes the pairs that are not (0,0).                         *)
(* ------------------------------------------------------------------------- *)

let RING_ROW_BIJECTION = prove
 (`!(r:B ring) qa qb qc qd ja jb jc jd.
        qa IN ring_carrier r /\ qb IN ring_carrier r /\
        qc IN ring_carrier r /\ qd IN ring_carrier r /\
        ja IN ring_carrier r /\ jb IN ring_carrier r /\
        jc IN ring_carrier r /\ jd IN ring_carrier r /\
        ring_add r (ring_mul r qa ja) (ring_mul r qb jc) = ring_1 r /\
        ring_add r (ring_mul r qa jb) (ring_mul r qb jd) = ring_0 r /\
        ring_add r (ring_mul r qc ja) (ring_mul r qd jc) = ring_0 r /\
        ring_add r (ring_mul r qc jb) (ring_mul r qd jd) = ring_1 r /\
        ring_add r (ring_mul r ja qa) (ring_mul r jb qc) = ring_1 r /\
        ring_add r (ring_mul r ja qb) (ring_mul r jb qd) = ring_0 r /\
        ring_add r (ring_mul r jc qa) (ring_mul r jd qc) = ring_0 r /\
        ring_add r (ring_mul r jc qb) (ring_mul r jd qd) = ring_1 r
        ==> (!x. x IN (ring_carrier r CROSS ring_carrier r) DELETE
                      (ring_0 r,ring_0 r)
                 ==> (\x. ring_add r (ring_mul r (FST x) qa)
                                     (ring_mul r (SND x) qc),
                          ring_add r (ring_mul r (FST x) qb)
                                     (ring_mul r (SND x) qd)) x IN
                     (ring_carrier r CROSS ring_carrier r) DELETE
                     (ring_0 r,ring_0 r)) /\
            (!y. y IN (ring_carrier r CROSS ring_carrier r) DELETE
                      (ring_0 r,ring_0 r)
                 ==> ?!x. x IN (ring_carrier r CROSS ring_carrier r) DELETE
                               (ring_0 r,ring_0 r) /\
                          (\x. ring_add r (ring_mul r (FST x) qa)
                                          (ring_mul r (SND x) qc),
                               ring_add r (ring_mul r (FST x) qb)
                                          (ring_mul r (SND x) qd)) x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a1 a2:B.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r a1 qa) (ring_mul r a2 qc))
                         ja)
             (ring_mul r (ring_add r (ring_mul r a1 qb) (ring_mul r a2 qd))
                         jc) = a1 /\
            ring_add r
             (ring_mul r (ring_add r (ring_mul r a1 qa) (ring_mul r a2 qc))
                         jb)
             (ring_mul r (ring_add r (ring_mul r a1 qb) (ring_mul r a2 qd))
                         jd) = a2`
  (LABEL_TAC "pq") THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add r (ring_mul r qa ja) (ring_mul r qb jc) = ring_1 r /\
        ring_add r (ring_mul r qc ja) (ring_mul r qd jc) = ring_0 r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r a1 qa) (ring_mul r a2 qc))
                         ja)
             (ring_mul r (ring_add r (ring_mul r a1 qb) (ring_mul r a2 qd))
                         jc) = (a1:B)`);
      MP_TAC(RING_RULE
       `ring_add r (ring_mul r qa jb) (ring_mul r qb jd) = ring_0 r /\
        ring_add r (ring_mul r qc jb) (ring_mul r qd jd) = ring_1 r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r a1 qa) (ring_mul r a2 qc))
                         jb)
             (ring_mul r (ring_add r (ring_mul r a1 qb) (ring_mul r a2 qd))
                         jd) = (a2:B)`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b1 b2:B.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r b1 ja) (ring_mul r b2 jc))
                         qa)
             (ring_mul r (ring_add r (ring_mul r b1 jb) (ring_mul r b2 jd))
                         qc) = b1 /\
            ring_add r
             (ring_mul r (ring_add r (ring_mul r b1 ja) (ring_mul r b2 jc))
                         qb)
             (ring_mul r (ring_add r (ring_mul r b1 jb) (ring_mul r b2 jd))
                         qd) = b2`
  (LABEL_TAC "qp") THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add r (ring_mul r ja qa) (ring_mul r jb qc) = ring_1 r /\
        ring_add r (ring_mul r jc qa) (ring_mul r jd qc) = ring_0 r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r b1 ja) (ring_mul r b2 jc))
                         qa)
             (ring_mul r (ring_add r (ring_mul r b1 jb) (ring_mul r b2 jd))
                         qc) = (b1:B)`);
      MP_TAC(RING_RULE
       `ring_add r (ring_mul r ja qb) (ring_mul r jb qd) = ring_0 r /\
        ring_add r (ring_mul r jc qb) (ring_mul r jd qd) = ring_1 r
        ==> ring_add r
             (ring_mul r (ring_add r (ring_mul r b1 ja) (ring_mul r b2 jc))
                         qb)
             (ring_mul r (ring_add r (ring_mul r b1 jb) (ring_mul r b2 jd))
                         qd) = (b2:B)`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_CROSS; PAIR_EQ; FST; SND] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a1:B`; `a2:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN STRIP_TAC THEN
    USE_THEN "pq" (MP_TAC o SPECL [`a1:B`; `a2:B`]) THEN
    REMOVE_THEN "pq" (K ALL_TAC) THEN REMOVE_THEN "qp" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b1:B`; `b2:B`] THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC
     `(ring_add r (ring_mul r b1 ja) (ring_mul r b2 jc),
       ring_add r (ring_mul r b1 jb) (ring_mul r b2 jd)):B#B` THEN
    REWRITE_TAC[IN_DELETE; IN_CROSS; PAIR_EQ; FST; SND] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN STRIP_TAC THEN
    USE_THEN "qp" (MP_TAC o SPECL [`b1:B`; `b2:B`]) THEN
    REMOVE_THEN "pq" (K ALL_TAC) THEN REMOVE_THEN "qp" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_CROSS; PAIR_EQ; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`a1:B`; `a2:B`; `c1:B`; `c2:B`] THEN STRIP_TAC THEN
    USE_THEN "pq" (MP_TAC o SPECL [`a1:B`; `a2:B`]) THEN
    USE_THEN "pq" (MP_TAC o SPECL [`c1:B`; `c2:B`]) THEN
    REMOVE_THEN "pq" (K ALL_TAC) THEN REMOVE_THEN "qp" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two cosets b + d os and a + d os of a subring os are equal when a is in   *)
(* the first.                                                                *)
(* ------------------------------------------------------------------------- *)

let RING_SCALED_COSET_EQ = prove
 (`!(r:B ring) os d a b z0.
        os subring_of r /\ d IN ring_carrier r /\ b IN ring_carrier r /\
        z0 IN os /\ a = ring_add r b (ring_mul r d z0)
        ==> !y. (?z. z IN os /\ y = ring_add r b (ring_mul r d z)) <=>
                (?z. z IN os /\ y = ring_add r a (ring_mul r d z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `os SUBSET ring_carrier(r:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(z0:B) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  (SUBGOAL_THEN `(z:B) IN ring_carrier r` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC])
  THENL
   [EXISTS_TAC `ring_sub r z z0:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_add r z0 z:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Scalar matrices in GL2 of a ring: the inverse, and continuity of          *)
(* x |-> [h x 0; 0 h x] into the topology of GL2.                            *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_INV_MAT2_SCALAR = prove
 (`!(r:B ring) s.
        ring_unit r s
        ==> ring_matrix_inv r (ring_mat2 s (ring_0 r) (ring_0 r) s) =
            ring_mat2 (ring_inv r s) (ring_0 r) (ring_0 r) (ring_inv r s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_inv r (s:B) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_MUL; RING_INV;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0;
               RING_INV_MUL] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID]);;

let CONTINUOUS_MAP_GL2_SCALAR = prove
 (`!(r:B ring) (top:B topology) (top':C topology) (h:C->B).
        topspace top = ring_carrier r /\
        (!x. x IN topspace top' ==> ring_unit r (h x)) /\
        continuous_map (top',top) h /\
        continuous_map (top',top) (\x. ring_inv r (h x))
        ==> continuous_map (top',general_linear_topology r top)
              (\x. ring_mat2 (h x) (ring_0 r) (ring_0 r) (h x):B^2^2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. continuous_map (top',top)
           (\x:C. (ring_matrix_inv r
                    (ring_mat2 (h x) (ring_0 r) (ring_0 r) (h x):B^2^2))
                  $i$j) <=>
          continuous_map (top',top)
           (\x. (ring_mat2 (ring_inv r (h x)) (ring_0 r) (ring_0 r)
                           (ring_inv r (h x)):B^2^2)$i$j)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_SCALAR];
    ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0; ETA_AX]);;

(* ========================================================================= *)
(* PART 2. THE THETA SERIES AND THE EISENSTEIN SERIES.                       *)
(* ========================================================================= *)

new_type_abbrev("rsea_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rsea_fadele",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* Membership in the carrier of a ring for an expression built with the ring *)
(* operations (the tactic of FLT/cbd_rs_eisbound.ml).                        *)

let RSEA_CARRIER_TAC =
  REPEAT(FIRST [MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_ADD;
                MATCH_MP_TAC RING_NEG; MATCH_MP_TAC RING_SUB; CONJ_TAC]) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_INV; RING_UNIT_IN_CARRIER;
               APSB_ADELE_MAP_CARRIER];;

(* ------------------------------------------------------------------------- *)
(* Algebra of rows and of the Iwasawa coordinates. RSEA_BOREL_MAT,           *)
(* RSEA_IWASAWA_ROWS, RSEA_ADELE_MAP_0, RSEA_IDELE_NORM_INV and              *)
(* RSEA_GL2_ENTRIES are the lemmas RSEB_.. of FLT/cbd_rs_eisbound.ml         *)
(* (that file is loaded after this one and assumes its statements).          *)
(* ------------------------------------------------------------------------- *)

let RSEA_ADELE_ADD_COMPONENTS = prove
 (`!(k:A ring) (x:rsea_adele) u.
     (!e. e IN complex_embeddings k
          ==> FST(ring_add (adele_ring k) x u) e = FST x e + FST u e) /\
     SND(ring_add (adele_ring k) x u) =
     ring_add (finite_adele_ring (ring_of_integers k)) (SND x) (SND u)`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; INFINITE_ADELE_RING] THEN
  SIMP_TAC[RESTRICTION]);;

let RSEA_BOREL_MAT = prove
 (`!(r:B ring) x0 u1 u2.
        x0 IN ring_carrier r /\ u1 IN ring_carrier r /\ u2 IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
              (ring_mat2 u1 (ring_0 r) (ring_0 r) u2) =
            ring_mat2 u1 (ring_mul r x0 u2) (ring_0 r) u2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_1; RING_0] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let RSEA_IWASAWA_ROWS = prove
 (`!(r:B ring) t a1 a2 x0 u1 u2 va vb vc vd.
        t IN ring_carrier r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        x0 IN ring_carrier r /\ u1 IN ring_carrier r /\
        u2 IN ring_carrier r /\ va IN ring_carrier r /\
        vb IN ring_carrier r /\ vc IN ring_carrier r /\ vd IN ring_carrier r
        ==> ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$1$1))
               (ring_mul r a2
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$2$1))) =
            ring_add r
             (ring_mul r (ring_mul r a1 (ring_mul r t u1)) va)
             (ring_mul r
               (ring_mul r (ring_add r (ring_mul r a1 x0) a2)
                           (ring_mul r t u2)) vc) /\
            ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$1$2))
               (ring_mul r a2
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$2$2))) =
            ring_add r
             (ring_mul r (ring_mul r a1 (ring_mul r t u1)) vb)
             (ring_mul r
               (ring_mul r (ring_add r (ring_mul r a1 x0) a2)
                           (ring_mul r t u2)) vd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RSEA_BOREL_MAT; RING_MATRIX_MUL_MAT2; RING_MUL; RING_0; RING_1;
               RING_MAT2_COMPONENT] THEN
  CONJ_TAC THEN RING_TAC);;

let RSEA_ADELE_MAP_0 = prove
 (`!k:A ring. number_field k
              ==> adele_map k (ring_0 k) = ring_0(adele_ring k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_ADELE_MAP]);;

let RSEA_GL2_ENTRIES = prove
 (`!(r:B ring) (m:B^2^2).
        m IN group_carrier(general_linear_group r)
        ==> m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
            m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  SIMP_TAC[]);;

(* The row (a1,a2) times a product of two matrices, scaled by t: with the    *)
(* second factor acting on the row of the first (RSEA_ROW_MUL), with the     *)
(* first factor acting on the pair (a1,a2) (RSEA_ROW_LMUL), and for a scalar *)
(* matrix on either side.                                                    *)

let RSEA_ROW_MUL = prove
 (`!(r:B ring) t a1 a2 ga gb gc gd va vb vc vd.
        t IN ring_carrier r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        ga IN ring_carrier r /\ gb IN ring_carrier r /\
        gc IN ring_carrier r /\ gd IN ring_carrier r /\
        va IN ring_carrier r /\ vb IN ring_carrier r /\
        vc IN ring_carrier r /\ vd IN ring_carrier r
        ==> ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                                     (ring_mat2 va vb vc vd))$1$1))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                                     (ring_mat2 va vb vc vd))$2$1))) =
            ring_add r
             (ring_mul r
               (ring_mul r t
                 (ring_add r (ring_mul r a1 ga) (ring_mul r a2 gc))) va)
             (ring_mul r
               (ring_mul r t
                 (ring_add r (ring_mul r a1 gb) (ring_mul r a2 gd))) vc) /\
            ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                                     (ring_mat2 va vb vc vd))$1$2))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                                     (ring_mat2 va vb vc vd))$2$2))) =
            ring_add r
             (ring_mul r
               (ring_mul r t
                 (ring_add r (ring_mul r a1 ga) (ring_mul r a2 gc))) vb)
             (ring_mul r
               (ring_mul r t
                 (ring_add r (ring_mul r a1 gb) (ring_mul r a2 gd))) vd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  CONJ_TAC THEN RING_TAC);;

let RSEA_ROW_LMUL = prove
 (`!(r:B ring) t a1 a2 qa qb qc qd ga gb gc gd.
        t IN ring_carrier r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        qa IN ring_carrier r /\ qb IN ring_carrier r /\
        qc IN ring_carrier r /\ qd IN ring_carrier r /\
        ga IN ring_carrier r /\ gb IN ring_carrier r /\
        gc IN ring_carrier r /\ gd IN ring_carrier r
        ==> ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 qa qb qc qd)
                                     (ring_mat2 ga gb gc gd))$1$1))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 qa qb qc qd)
                                     (ring_mat2 ga gb gc gd))$2$1))) =
            ring_mul r t
             (ring_add r
               (ring_mul r
                 (ring_add r (ring_mul r a1 qa) (ring_mul r a2 qc)) ga)
               (ring_mul r
                 (ring_add r (ring_mul r a1 qb) (ring_mul r a2 qd)) gc)) /\
            ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 qa qb qc qd)
                                     (ring_mat2 ga gb gc gd))$1$2))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 qa qb qc qd)
                                     (ring_mat2 ga gb gc gd))$2$2))) =
            ring_mul r t
             (ring_add r
               (ring_mul r
                 (ring_add r (ring_mul r a1 qa) (ring_mul r a2 qc)) gb)
               (ring_mul r
                 (ring_add r (ring_mul r a1 qb) (ring_mul r a2 qd)) gd))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  CONJ_TAC THEN RING_TAC);;

let RSEA_ROW_LSCALAR = prove
 (`!(r:B ring) t u a1 a2 ga gb gc gd.
        t IN ring_carrier r /\ u IN ring_carrier r /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        ga IN ring_carrier r /\ gb IN ring_carrier r /\
        gc IN ring_carrier r /\ gd IN ring_carrier r
        ==> ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 u (ring_0 r) (ring_0 r) u)
                                     (ring_mat2 ga gb gc gd))$1$1))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 u (ring_0 r) (ring_0 r) u)
                                     (ring_mat2 ga gb gc gd))$2$1))) =
            ring_mul r (ring_mul r u t)
             (ring_add r (ring_mul r a1 ga) (ring_mul r a2 gc)) /\
            ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 u (ring_0 r) (ring_0 r) u)
                                     (ring_mat2 ga gb gc gd))$1$2))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 u (ring_0 r) (ring_0 r) u)
                                     (ring_mat2 ga gb gc gd))$2$2))) =
            ring_mul r (ring_mul r u t)
             (ring_add r (ring_mul r a1 gb) (ring_mul r a2 gd))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT; RING_0] THEN
  CONJ_TAC THEN RING_TAC);;

let RSEA_ROW_RSCALAR = prove
 (`!(r:B ring) t s a1 a2 ga gb gc gd.
        t IN ring_carrier r /\ s IN ring_carrier r /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        ga IN ring_carrier r /\ gb IN ring_carrier r /\
        gc IN ring_carrier r /\ gd IN ring_carrier r
        ==> ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                     (ring_mat2 s (ring_0 r) (ring_0 r) s))$1$1))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                     (ring_mat2 s (ring_0 r) (ring_0 r) s))$2$1))) =
            ring_mul r (ring_mul r t s)
             (ring_add r (ring_mul r a1 ga) (ring_mul r a2 gc)) /\
            ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                     (ring_mat2 s (ring_0 r) (ring_0 r) s))$1$2))
               (ring_mul r a2
                 ((ring_matrix_mul r (ring_mat2 ga gb gc gd)
                     (ring_mat2 s (ring_0 r) (ring_0 r) s))$2$2))) =
            ring_mul r (ring_mul r t s)
             (ring_add r (ring_mul r a1 gb) (ring_mul r a2 gd))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT; RING_0] THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pair of Gaussian tensors cbd_rs_tensor k c d v1 v2: its value at a    *)
(* pair, with one exponential and one indicator (RSEA_TENSOR_FORM), its      *)
(* norm, and the statement of FLT/cbd_rs_lattice.ml on the maximal           *)
(* compact subgroup read with cbd_rs_tensor.                                 *)
(* ------------------------------------------------------------------------- *)

let RSEA_INDICATOR_MUL = prove
 (`!a b q1 q2.
        (Cx a * (if q1 then Cx(&1) else Cx(&0))) *
        (Cx b * (if q2 then Cx(&1) else Cx(&0))) =
        (Cx a * Cx b) * (if q1 /\ q2 then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q1:bool` THEN ASM_CASES_TAC `q2:bool` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let RSEA_TENSOR_FORM = prove
 (`!(k:A ring) c d v1 v2 (x:rsea_adele) (y:rsea_adele).
     cbd_rs_tensor k c d v1 v2 (x,y) =
     Cx(exp(--c * (sum (complex_embeddings k) (\e. norm(FST x e) pow 2) +
                   sum (complex_embeddings k) (\e. norm(FST y e) pow 2)))) *
     (if (?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND x =
              ring_add (finite_adele_ring(ring_of_integers k)) v1
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)) /\
         (?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND y =
              ring_add (finite_adele_ring(ring_of_integers k)) v2
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z))
      then Cx(&1) else Cx(&0))`,
  REWRITE_TAC[cbd_rs_tensor; REAL_ADD_LDISTRIB; REAL_EXP_ADD; CX_MUL;
              RSEA_INDICATOR_MUL]);;

let RSEA_TENSOR_NORM = prove
 (`!(k:A ring) c d v1 v2 (x:rsea_adele) (y:rsea_adele).
     norm(cbd_rs_tensor k c d v1 v2 (x,y)) =
     (exp(--c * sum (complex_embeddings k) (\e. norm(FST x e) pow 2)) *
      (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND x =
              ring_add (finite_adele_ring(ring_of_integers k)) v1
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
       then &1 else &0)) *
     (exp(--c * sum (complex_embeddings k) (\e. norm(FST y e) pow 2)) *
      (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND y =
              ring_add (finite_adele_ring(ring_of_integers k)) v2
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
       then &1 else &0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_rs_tensor; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              REAL_ABS_EXP] THEN
  REPEAT(COND_CASES_TAC THEN
         ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]));;

let RSEA_TENSOR_REAL_POS = prove
 (`!(k:A ring) c d v1 v2 (p:rsea_adele#rsea_adele).
     real(cbd_rs_tensor k c d v1 v2 p) /\
     &0 <= Re(cbd_rs_tensor k c d v1 v2 p)`,
  REWRITE_TAC[FORALL_PAIR_THM; RSEA_TENSOR_FORM] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; REAL_CX; RE_CX;
              REAL_EXP_POS_LE; REAL_LE_REFL]);;

let RSEA_TENSOR_COMPACT = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k))
        ==> ?s. FINITE s /\
                !kp. kp IN adelic_maximal_compact k
                     ==> ?(p1:rsea_fadele) (p2:rsea_fadele).
                           (p1,p2) IN s /\
                           p1 IN ring_carrier
                                  (finite_adele_ring(ring_of_integers k)) /\
                           p2 IN ring_carrier
                                  (finite_adele_ring(ring_of_integers k)) /\
                           !x y. x IN ring_carrier(adele_ring k) /\
                                 y IN ring_carrier(adele_ring k)
                                 ==> cbd_rs_tensor k c d v1 v2
                                      (ring_add (adele_ring k)
                                         (ring_mul (adele_ring k) x (kp$1$1))
                                         (ring_mul (adele_ring k) y (kp$2$1)),
                                       ring_add (adele_ring k)
                                         (ring_mul (adele_ring k) x (kp$1$2))
                                         (ring_mul (adele_ring k) y
                                                   (kp$2$2))) =
                                     cbd_rs_tensor k c d p1 p2 (x,y)`,
  REWRITE_TAC[cbd_rs_tensor; FST; SND] THEN
  ACCEPT_TAC ADELIC_GAUSSIAN_TENSOR_PAIR_MAXIMAL_COMPACT);;

(* ------------------------------------------------------------------------- *)
(* RS_TENSOR_STABILIZER: the tensor with the cosets 0 + d O^ and 1 + d O^ is *)
(* fixed by the elements of the maximal compact subgroup whose second row is *)
(* (0,1) modulo d. By the statement on the maximal compact subgroup the      *)
(* translate is a pair of Gaussian tensors with cosets p1 + d O^, p2 + d O^; *)
(* evaluating at the pair (0,(0,1)) shows that these are the cosets of 0 and *)
(* 1.                                                                        *)
(* ------------------------------------------------------------------------- *)

let RSEA_SPECIAL_POINT = prove
 (`!(k:A ring) (a:rsea_adele) (b:rsea_adele).
        number_field k /\ a IN ring_carrier(adele_ring k) /\
        b IN ring_carrier(adele_ring k)
        ==> (ring_0(infinite_adele_ring k),
             ring_1(finite_adele_ring(ring_of_integers k))) IN
            ring_carrier(adele_ring k) /\
            sum (complex_embeddings k)
                (\e. norm(FST(ring_add (adele_ring k)
                               (ring_mul (adele_ring k)
                                  (ring_0(adele_ring k)) a)
                               (ring_mul (adele_ring k)
                                  (ring_0(infinite_adele_ring k),
                                   ring_1(finite_adele_ring
                                           (ring_of_integers k))) b)) e)
                     pow 2) = &0 /\
            SND(ring_add (adele_ring k)
                  (ring_mul (adele_ring k) (ring_0(adele_ring k)) a)
                  (ring_mul (adele_ring k)
                     (ring_0(infinite_adele_ring k),
                      ring_1(finite_adele_ring(ring_of_integers k))) b)) =
            SND b`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
               RING_ADD_LZERO] THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let RSEA_INDICATOR_NONZERO = prove
 (`!a b q. Cx(exp a) * Cx(&1) = Cx b * (if q then Cx(&1) else Cx(&0)) ==> q`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q:bool` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID; CX_INJ; REAL_EXP_NZ]);;

let RSEA_TENSOR_COSET_EQ = prove
 (`!(k:A ring) c d (p1:rsea_fadele) (p2:rsea_fadele) a1 a2.
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        p1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        p2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        (?z. z IN integral_finite_adeles(ring_of_integers k) /\
             a1 = ring_add (finite_adele_ring(ring_of_integers k)) p1
                    (ring_mul (finite_adele_ring(ring_of_integers k)) d z)) /\
        (?z. z IN integral_finite_adeles(ring_of_integers k) /\
             a2 = ring_add (finite_adele_ring(ring_of_integers k)) p2
                    (ring_mul (finite_adele_ring(ring_of_integers k)) d z))
        ==> !q. cbd_rs_tensor k c d p1 p2 q = cbd_rs_tensor k c d a1 a2 q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z1:rsea_fadele`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `z2:rsea_fadele`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `integral_finite_adeles(ring_of_integers (k:A ring))`;
    `d:rsea_fadele`;
    `ring_add (finite_adele_ring(ring_of_integers (k:A ring))) p1
       (ring_mul (finite_adele_ring(ring_of_integers k)) d z1)`;
    `p1:rsea_fadele`; `z1:rsea_fadele`] RING_SCALED_COSET_EQ) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `integral_finite_adeles(ring_of_integers (k:A ring))`;
    `d:rsea_fadele`;
    `ring_add (finite_adele_ring(ring_of_integers (k:A ring))) p2
       (ring_mul (finite_adele_ring(ring_of_integers k)) d z2)`;
    `p2:rsea_fadele`; `z2:rsea_fadele`] RING_SCALED_COSET_EQ) THEN
  ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; RING_UNIT_IN_CARRIER] THEN
  REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; RSEA_TENSOR_FORM]);;

let RSEA_KMAX_GL = prove
 (`!(k:A ring) (v:rsea_adele^2^2).
        v IN adelic_maximal_compact k
        ==> v IN group_carrier(general_linear_group(adele_ring k))`,
  REWRITE_TAC[adelic_maximal_compact; adelic_level_zero; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let RSEA_TENSOR_STABILIZER = prove
 (`!(k:A ring) c d (p:rsea_adele#rsea_adele) (v:rsea_adele^2^2).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        d IN integral_finite_adeles(ring_of_integers k) /\
        FST p IN ring_carrier(adele_ring k) /\
        SND p IN ring_carrier(adele_ring k) /\
        v IN adelic_maximal_compact k /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                       SND(v$i$j) =
                       ring_add (finite_adele_ring(ring_of_integers k))
                         (if i = j
                          then ring_1(finite_adele_ring(ring_of_integers k))
                          else ring_0(finite_adele_ring(ring_of_integers k)))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                                   d z))
        ==> cbd_rs_tensor k c d
              (ring_0(finite_adele_ring(ring_of_integers k)))
              (ring_1(finite_adele_ring(ring_of_integers k)))
              (ring_add (adele_ring k)
                 (ring_mul (adele_ring k) (FST p) (v$1$1))
                 (ring_mul (adele_ring k) (SND p) (v$2$1)),
               ring_add (adele_ring k)
                 (ring_mul (adele_ring k) (FST p) (v$1$2))
                 (ring_mul (adele_ring k) (SND p) (v$2$2))) =
            cbd_rs_tensor k c d
              (ring_0(finite_adele_ring(ring_of_integers k)))
              (ring_1(finite_adele_ring(ring_of_integers k))) p`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC[FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`x:rsea_adele`; `y:rsea_adele`; `v:rsea_adele^2^2`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`2`; `1`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `2`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSEA_KMAX_GL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL2_ENTRIES) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rsea_fadele`;
    `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`;
    `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`]
   RSEA_TENSOR_COMPACT) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `tl:rsea_fadele#rsea_fadele->bool`
   (MP_TAC o SPEC `v:rsea_adele^2^2` o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:rsea_fadele` (X_CHOOSE_THEN `p2:rsea_fadele`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
        MP_TAC(SPECL
         [`ring_0(adele_ring (k:A ring))`;
          `(ring_0(infinite_adele_ring (k:A ring)),
            ring_1(finite_adele_ring(ring_of_integers k))):rsea_adele`]
         th) THEN
        MP_TAC(SPECL [`x:rsea_adele`; `y:rsea_adele`] th))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "idxy") THEN
  DISCH_THEN(LABEL_TAC "id0") THEN
  SUBGOAL_THEN
   `SND(ring_0(adele_ring (k:A ring))) =
    ring_0(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL [REWRITE_TAC[adele_ring; PROD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. cbd_rs_tensor (k:A ring) c d p1 p2 q =
        cbd_rs_tensor k c d
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k))) q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSEA_TENSOR_COSET_EQ THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "id0" MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(v:rsea_adele^2^2)$1$1`;
                   `(v:rsea_adele^2^2)$2$1`] RSEA_SPECIAL_POINT) THEN
    MP_TAC(ISPECL [`k:A ring`; `(v:rsea_adele^2^2)$1$2`;
                   `(v:rsea_adele^2^2)$2$2`] RSEA_SPECIAL_POINT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_0; RSEA_TENSOR_FORM] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP RSEA_INDICATOR_NONZERO);
    ALL_TAC] THEN
  REMOVE_THEN "idxy" MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hecke characters in unfolded form, principal ideles, and                  *)
(* RS_PAIR_CHARACTER: for two Hecke characters of modulus 1 the character    *)
(* xc1 * cnj xc2 * |.|^-2 is a Hecke character of modulus 0.                 *)
(* ------------------------------------------------------------------------- *)

let RSEA_HECKE_CHARACTER = prove
 (`!(k:A ring) (xc:rsea_adele->complex).
        hecke_character k xc <=>
        (!x. ring_unit (adele_ring k) x ==> ~(xc x = Cx(&0))) /\
        (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
               ==> xc(ring_mul (adele_ring k) x y) = xc x * xc y) /\
        (!x. x IN principal_ideles k ==> xc x = Cx(&1)) /\
        continuous_map (idele_topology k,euclidean) xc`,
  REWRITE_TAC[hecke_character; GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC]);;

let RSEA_PRINCIPAL_IDELE = prove
 (`!(k:A ring) (z:rsea_adele).
        number_field k /\ z IN principal_ideles k
        ==> ring_unit (adele_ring k) z /\ idele_norm k z = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    UNDISCH_TAC `(z:rsea_adele) IN principal_ideles (k:A ring)` THEN
    SPEC_TAC(`z:rsea_adele`,`z:rsea_adele`) THEN
    REWRITE_TAC[principal_ideles; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]]);;

let RSEA_CONTINUOUS_MAP_IDELE_NORM_RPOW = prove
 (`!(k:A ring) y.
        number_field k
        ==> continuous_map (idele_topology k,euclidean)
                           (\u. Cx(idele_norm k u rpow y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
  MP_TAC(ISPECL [`k:A ring`; `\s:real. s rpow y`]
    CONTINUOUS_MAP_IDELE_NORM_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL]);;

let RSEA_PAIR_CHARACTER = prove
 (`!(k:A ring) xc1 xc2.
        number_field k /\
        hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
        hecke_character k xc2 /\ has_modulus k xc2 (&1)
        ==> hecke_character k
              (\u:rsea_adele.
                  xc1 u * cnj(xc2 u) * Cx(idele_norm k u rpow (-- &2))) /\
            has_modulus k
              (\u:rsea_adele.
                  xc1 u * cnj(xc2 u) * Cx(idele_norm k u rpow (-- &2)))
              (&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RSEA_HECKE_CHARACTER; has_modulus] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:rsea_adele` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; CNJ_EQ_0; CX_INJ; REAL_LT_IMP_NZ;
                 RPOW_POS_LT; IDELE_NORM_POS];
    MAP_EVERY X_GEN_TAC [`x:rsea_adele`; `y:rsea_adele`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IDELE_NORM_MUL; RPOW_MUL; CNJ_MUL; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `x:rsea_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:rsea_adele`] RSEA_PRINCIPAL_IDELE) THEN
    ASM_SIMP_TAC[RPOW_ONE; CNJ_CX; COMPLEX_MUL_LID];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[RSEA_CONTINUOUS_MAP_IDELE_NORM_RPOW]];
    X_GEN_TAC `z:rsea_adele` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[RPOW_POW; REAL_POW_1; RPOW_NEG; real_pow] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:rsea_adele`] IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`idele_norm (k:A ring) (z:rsea_adele)`,`n:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_INV; REAL_ABS_POW;
                 REAL_ARITH `&0 < n ==> abs n = n`] THEN
    UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* General linear groups: the inverse, its entries for 2 x 2 matrices, the   *)
(* idele norm of the determinant of a product, the maximal compact subgroup. *)
(* ------------------------------------------------------------------------- *)

let RSEA_GL_INV = prove
 (`!(r:B ring) (m:B^N^N).
        m IN group_carrier(general_linear_group r)
        ==> ring_matrix_inv r m IN group_carrier(general_linear_group r) /\
            ring_matrix_mul r m (ring_matrix_inv r m) = ring_matrix_1 r /\
            ring_matrix_mul r (ring_matrix_inv r m) m = ring_matrix_1 r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (r:B ring):(B^N^N)group`; `m:B^N^N`]
    GROUP_INV) THEN
  MP_TAC(ISPECL [`general_linear_group (r:B ring):(B^N^N)group`; `m:B^N^N`]
    GROUP_MUL_RINV) THEN
  MP_TAC(ISPECL [`general_linear_group (r:B ring):(B^N^N)group`; `m:B^N^N`]
    GROUP_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC(tl(CONJUNCTS GENERAL_LINEAR_GROUP)) THEN
  SIMP_TAC[]);;

let RSEA_MAT2_INVERSE_RELATIONS = prove
 (`!(r:B ring) qa qb qc qd ja jb jc jd.
        qa IN ring_carrier r /\ qb IN ring_carrier r /\
        qc IN ring_carrier r /\ qd IN ring_carrier r /\
        ja IN ring_carrier r /\ jb IN ring_carrier r /\
        jc IN ring_carrier r /\ jd IN ring_carrier r /\
        ring_matrix_mul r (ring_mat2 qa qb qc qd) (ring_mat2 ja jb jc jd) =
        ring_matrix_1 r /\
        ring_matrix_mul r (ring_mat2 ja jb jc jd) (ring_mat2 qa qb qc qd) =
        ring_matrix_1 r
        ==> ring_add r (ring_mul r qa ja) (ring_mul r qb jc) = ring_1 r /\
            ring_add r (ring_mul r qa jb) (ring_mul r qb jd) = ring_0 r /\
            ring_add r (ring_mul r qc ja) (ring_mul r qd jc) = ring_0 r /\
            ring_add r (ring_mul r qc jb) (ring_mul r qd jd) = ring_1 r /\
            ring_add r (ring_mul r ja qa) (ring_mul r jb qc) = ring_1 r /\
            ring_add r (ring_mul r ja qb) (ring_mul r jb qd) = ring_0 r /\
            ring_add r (ring_mul r jc qa) (ring_mul r jd qc) = ring_0 r /\
            ring_add r (ring_mul r jc qb) (ring_mul r jd qd) = ring_1 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
  SIMP_TAC[]);;

let RSEA_GL2_INVERSE_RELATIONS = prove
 (`!(r:B ring) (m:B^2^2).
        m IN group_carrier(general_linear_group r)
        ==> ((ring_matrix_inv r m)$1$1 IN ring_carrier r /\
             (ring_matrix_inv r m)$1$2 IN ring_carrier r /\
             (ring_matrix_inv r m)$2$1 IN ring_carrier r /\
             (ring_matrix_inv r m)$2$2 IN ring_carrier r) /\
            ring_add r (ring_mul r (m$1$1) ((ring_matrix_inv r m)$1$1))
                       (ring_mul r (m$1$2) ((ring_matrix_inv r m)$2$1)) =
            ring_1 r /\
            ring_add r (ring_mul r (m$1$1) ((ring_matrix_inv r m)$1$2))
                       (ring_mul r (m$1$2) ((ring_matrix_inv r m)$2$2)) =
            ring_0 r /\
            ring_add r (ring_mul r (m$2$1) ((ring_matrix_inv r m)$1$1))
                       (ring_mul r (m$2$2) ((ring_matrix_inv r m)$2$1)) =
            ring_0 r /\
            ring_add r (ring_mul r (m$2$1) ((ring_matrix_inv r m)$1$2))
                       (ring_mul r (m$2$2) ((ring_matrix_inv r m)$2$2)) =
            ring_1 r /\
            ring_add r (ring_mul r ((ring_matrix_inv r m)$1$1) (m$1$1))
                       (ring_mul r ((ring_matrix_inv r m)$1$2) (m$2$1)) =
            ring_1 r /\
            ring_add r (ring_mul r ((ring_matrix_inv r m)$1$1) (m$1$2))
                       (ring_mul r ((ring_matrix_inv r m)$1$2) (m$2$2)) =
            ring_0 r /\
            ring_add r (ring_mul r ((ring_matrix_inv r m)$2$1) (m$1$1))
                       (ring_mul r ((ring_matrix_inv r m)$2$2) (m$2$1)) =
            ring_0 r /\
            ring_add r (ring_mul r ((ring_matrix_inv r m)$2$1) (m$1$2))
                       (ring_mul r ((ring_matrix_inv r m)$2$2) (m$2$2)) =
            ring_1 r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL_INV) THEN
  MP_TAC(ISPECL [`r:B ring`; `m:B^2^2`] RSEA_GL2_ENTRIES) THEN
  MP_TAC(ISPECL [`r:B ring`; `ring_matrix_inv r (m:B^2^2)`]
    RSEA_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RSEA_MAT2_INVERSE_RELATIONS THEN
  ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND]);;

let RSEA_GL_DET = prove
 (`!(r:B ring) (m:B^N^N).
        m IN group_carrier(general_linear_group r)
        ==> ring_matrix r m /\ ring_unit r (ring_matrix_det r m)`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RSEA_IDELE_NORM_DET_MUL = prove
 (`!(k:A ring) (gx:rsea_adele^2^2) (h:rsea_adele^2^2).
        number_field k /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> idele_norm k
              (ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k) gx h)) =
            idele_norm k (ring_matrix_det (adele_ring k) gx) *
            idele_norm k (ring_matrix_det (adele_ring k) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `gx:rsea_adele^2^2`]
    RSEA_GL_DET) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `h:rsea_adele^2^2`]
    RSEA_GL_DET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The theta series cbd_rs_theta k ph t gx of any function ph on pairs of    *)
(* adeles: a second factor of gx acts on the rows (RSEA_THETA_RIGHT_MUL), a  *)
(* scalar matrix on either side multiplies t, a rational matrix on the left  *)
(* reindexes the sum, and a principal idele in t does not change it.         *)
(* ------------------------------------------------------------------------- *)

let RSEA_THETA_LSCALAR = prove
 (`!(k:A ring) (ph:rsea_adele#rsea_adele->complex) (t:rsea_adele) u
    (gx:rsea_adele^2^2).
        number_field k /\ t IN ring_carrier(adele_ring k) /\
        u IN ring_carrier(adele_ring k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_rs_theta k ph t
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 u (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) u) gx) =
            cbd_rs_theta k ph (ring_mul (adele_ring k) u t) gx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_rs_theta] THEN
  MATCH_MP_TAC FAMILY_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL2_ENTRIES) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `t:rsea_adele`; `u:rsea_adele`;
    `adele_map (k:A ring) a1`; `adele_map (k:A ring) a2`;
    `(gx:rsea_adele^2^2)$1$1`; `(gx:rsea_adele^2^2)$1$2`;
    `(gx:rsea_adele^2^2)$2$1`; `(gx:rsea_adele^2^2)$2$2`]
   RSEA_ROW_LSCALAR) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC);;

let RSEA_THETA_RSCALAR = prove
 (`!(k:A ring) (ph:rsea_adele#rsea_adele->complex) (t:rsea_adele) s
    (gx:rsea_adele^2^2).
        number_field k /\ t IN ring_carrier(adele_ring k) /\
        s IN ring_carrier(adele_ring k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_rs_theta k ph t
              (ring_matrix_mul (adele_ring k) gx
                 (ring_mat2 s (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) s)) =
            cbd_rs_theta k ph (ring_mul (adele_ring k) t s) gx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_rs_theta] THEN
  MATCH_MP_TAC FAMILY_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL2_ENTRIES) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `t:rsea_adele`; `s:rsea_adele`;
    `adele_map (k:A ring) a1`; `adele_map (k:A ring) a2`;
    `(gx:rsea_adele^2^2)$1$1`; `(gx:rsea_adele^2^2)$1$2`;
    `(gx:rsea_adele^2^2)$2$1`; `(gx:rsea_adele^2^2)$2$2`]
   RSEA_ROW_RSCALAR) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC);;

let RSEA_THETA_LEFT = prove
 (`!(k:A ring) (ph:rsea_adele#rsea_adele->complex) (t:rsea_adele)
    (q:A^2^2) (gx:rsea_adele^2^2).
        number_field k /\ t IN ring_carrier(adele_ring k) /\
        q IN group_carrier(general_linear_group k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_rs_theta k ph t
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_map (adele_map k) q) gx) =
            cbd_rs_theta k ph t gx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_rs_theta] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL2_ENTRIES o check
   (fun th -> free_in `q:A^2^2` (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL2_ENTRIES o check
   (fun th -> free_in `gx:rsea_adele^2^2` (concl th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`] RSEA_GL2_INVERSE_RELATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(q:A^2^2)$1$1`; `(q:A^2^2)$1$2`; `(q:A^2^2)$2$1`;
    `(q:A^2^2)$2$2`;
    `(ring_matrix_inv k (q:A^2^2))$1$1`; `(ring_matrix_inv k (q:A^2^2))$1$2`;
    `(ring_matrix_inv k (q:A^2^2))$2$1`; `(ring_matrix_inv k (q:A^2^2))$2$2`]
   RING_ROW_BIJECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier k /\ y IN ring_carrier k
           ==> adele_map (k:A ring) (ring_add k x y) =
               ring_add (adele_ring k) (adele_map k x) (adele_map k y)) /\
    (!x y. x IN ring_carrier k /\ y IN ring_carrier k
           ==> adele_map (k:A ring) (ring_mul k x y) =
               ring_mul (adele_ring k) (adele_map k x) (adele_map k y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_ADD; MATCH_MP_TAC RING_HOMOMORPHISM_MUL]
    THEN
    ASM_SIMP_TAC[ETA_AX; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     let ff = rand(rand w) and ss = rand(rator(rand w)) in
     MP_TAC(ISPECL
      [`\x:A#A. ring_add k (ring_mul k (FST x) ((q:A^2^2)$1$1))
                           (ring_mul k (SND x) (q$2$1)),
                ring_add k (ring_mul k (FST x) (q$1$2))
                           (ring_mul k (SND x) (q$2$2))`;
       ss; ff] FAMILY_SUM_BIJECTION)) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(ACCEPT_TAC o check (is_conj o concl)); ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FAMILY_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_CROSS; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `t:rsea_adele`; `adele_map (k:A ring) a1`;
    `adele_map (k:A ring) a2`;
    `adele_map (k:A ring) ((q:A^2^2)$1$1)`;
    `adele_map (k:A ring) ((q:A^2^2)$1$2)`;
    `adele_map (k:A ring) ((q:A^2^2)$2$1)`;
    `adele_map (k:A ring) ((q:A^2^2)$2$2)`;
    `(gx:rsea_adele^2^2)$1$1`; `(gx:rsea_adele^2^2)$1$2`;
    `(gx:rsea_adele^2^2)$2$1`; `(gx:rsea_adele^2^2)$2$2`]
   RSEA_ROW_LMUL) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

let RSEA_THETA_PRINCIPAL = prove
 (`!(k:A ring) (ph:rsea_adele#rsea_adele->complex) (z:rsea_adele)
    (t:rsea_adele) (gx:rsea_adele^2^2).
        number_field k /\ z IN principal_ideles k /\
        t IN ring_carrier(adele_ring k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_rs_theta k ph (ring_mul (adele_ring k) z t) gx =
            cbd_rs_theta k ph t gx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `la:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ph:rsea_adele#rsea_adele->complex`; `t:rsea_adele`;
    `ring_mat2 la (ring_0 k) (ring_0 k) la:A^2^2`; `gx:rsea_adele^2^2`]
   RSEA_THETA_LEFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0; RING_SUB_RZERO; RING_MUL;
                 RING_UNIT_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; RSEA_ADELE_MAP_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RSEA_THETA_LSCALAR THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Iwasawa coordinates on GL2 of the adeles (RSEB_IWASAWA_FORM of            *)
(* FLT/cbd_rs_eisbound.ml): gx = N(x0) diag(u1,u2) v with v in the           *)
(* maximal compact subgroup.                                                 *)
(* ------------------------------------------------------------------------- *)

let RSEA_IWASAWA_FORM = prove
 (`!(k:A ring) (gx:rsea_adele^2^2).
        number_field k /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ?x0 u1 u2 v.
              x0 IN ring_carrier(adele_ring k) /\
              ring_unit (adele_ring k) u1 /\ ring_unit (adele_ring k) u2 /\
              v IN adelic_maximal_compact k /\
              gx = ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k)
                        (ring_mat2 (ring_1(adele_ring k)) x0
                           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                        (ring_mat2 u1 (ring_0(adele_ring k))
                           (ring_0(adele_ring k)) u2))
                     v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:rsea_adele^2^2`] ADELE_GL2_IWASAWA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:rsea_adele^2^2`
   (X_CHOOSE_THEN `kc:rsea_adele^2^2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) ((b:rsea_adele^2^2)$1$1) /\
    b$1$2 IN ring_carrier(adele_ring k) /\
    ring_unit (adele_ring k) (b$2$2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(b:rsea_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (adele_ring (k:A ring)) ((b:rsea_adele^2^2)$1$2)
              (ring_inv (adele_ring k) (b$2$2))`;
    `(b:rsea_adele^2^2)$1$1`; `(b:rsea_adele^2^2)$2$2`;
    `kc:rsea_adele^2^2`] THEN
  SUBGOAL_THEN
   `(b:rsea_adele^2^2)$1$1 IN ring_carrier(adele_ring (k:A ring)) /\
    b$2$2 IN ring_carrier(adele_ring k) /\
    ring_inv (adele_ring k) (b$2$2) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RSEA_BOREL_MAT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The finite partial sums of the norms of a pair of Gaussian tensors over   *)
(* the pairs (a1,a2) of elements of k other than (0,0), at                   *)
(* (a1 w1, (a1 x0 + a2) w2): split into a1 = 0 and a1 not 0 and bounded by   *)
(* the two lattice sum bounds of FLT/cbd_rs_lattice.ml.                      *)
(* ------------------------------------------------------------------------- *)

let RSEA_COSET_MAJORANT = prove
 (`!(k:A ring) d (p0:rsea_fadele).
        number_field k /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
        ==> (!y. &0 <= (if ?z. z IN integral_finite_adeles
                                     (ring_of_integers k) /\
                               y = ring_add
                                    (finite_adele_ring(ring_of_integers k)) p0
                                    (ring_mul
                                      (finite_adele_ring(ring_of_integers k))
                                      d z)
                        then &1 else &0)) /\
            schwartz_bruhat (finite_adele_topology (ring_of_integers k))
              (\y. Cx(if ?z. z IN integral_finite_adeles
                                   (ring_of_integers k) /\
                             y = ring_add
                                  (finite_adele_ring(ring_of_integers k)) p0
                                  (ring_mul
                                    (finite_adele_ring(ring_of_integers k))
                                    d z)
                      then &1 else &0))`,
  REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[REAL_POS];
    MP_TAC(ISPECL [`k:A ring`; `d:rsea_fadele`; `p0:rsea_fadele`]
      SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[]]);;

let RSEA_GAUSS_IND_BOUNDS = prove
 (`!c s q. &0 < c /\ &0 <= s
           ==> &0 <= exp(--c * s) * (if q then &1 else &0) /\
               exp(--c * s) * (if q then &1 else &0) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `exp(--c * s) <= &1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_ARITH `--c * s <= &0 <=> &0 <= c * s`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_EXP_POS_LE; REAL_POS;
                  REAL_LE_REFL]);;

let RSEA_SUM_SQUARES_POS = prove
 (`!(s:B->bool) (f:B->complex). &0 <= sum s (\e. norm(f e) pow 2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
  REWRITE_TAC[REAL_LE_POW_2]);;

let RSEA_LARGE_ARITH = prove
 (`!f0 pa pw pc n1 n2 i2.
        &0 <= f0 /\ f0 <= &1 /\ &0 <= pa /\ &0 <= pw /\ &0 <= pc /\
        &0 <= n1 /\ &0 <= n2 /\ &0 <= i2
        ==> f0 * (pc * n2) + (pa * n1) * (pw * (&1 + i2)) <=
            (pc + pa * pw) * (n2 + n1 * (&1 + i2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= pc * n2 /\ &0 <= pc * (n1 * (&1 + i2)) /\ &0 <= (pa * pw) * n2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f0:real`; `&1`; `pc * n2:real`] REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The terms of the proof of RSEA_PAIR_PARTIAL: the indicators h1, h2 of the *)
(* cosets, the factor ff of the first tensor and the factor hh of the        *)
(* second one.                                                               *)

let rsea_h1_tm =
 `\y:rsea_fadele.
     if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
            y = ring_add (finite_adele_ring(ring_of_integers k))
                  (p1:rsea_fadele)
                  (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
     then &1 else &0`;;

let rsea_h2_tm = vsubst [`p2:rsea_fadele`,`p1:rsea_fadele`] rsea_h1_tm;;

let rsea_ff_tm =
 `\a1:A.
     exp(--c * sum (complex_embeddings (k:A ring))
                   (\e. norm(FST(ring_mul (adele_ring k) (adele_map k a1)
                                          (w1:rsea_adele)) e) pow 2)) *
     (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
             SND(ring_mul (adele_ring k) (adele_map k a1) w1) =
             ring_add (finite_adele_ring(ring_of_integers k))
               (p1:rsea_fadele)
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
      then &1 else &0)`;;

let rsea_hh_tm =
 `\(a1:A) (a2:A).
     exp(--c * sum (complex_embeddings (k:A ring))
                   (\e. norm(FST(ring_mul (adele_ring k)
                                  (ring_add (adele_ring k)
                                     (ring_mul (adele_ring k)
                                        (adele_map k a1) (x0:rsea_adele))
                                     (adele_map k a2))
                                  (w2:rsea_adele)) e) pow 2)) *
     (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
             SND(ring_mul (adele_ring k)
                   (ring_add (adele_ring k)
                      (ring_mul (adele_ring k) (adele_map k a1) x0)
                      (adele_map k a2)) w2) =
             ring_add (finite_adele_ring(ring_of_integers k))
               (p2:rsea_fadele)
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
      then &1 else &0)`;;

let RSEA_PAIR_PARTIAL = prove
 (`!(k:A ring) c d (p1:rsea_fadele) (p2:rsea_fadele) r.
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        p1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        p2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &1 <= r
        ==> ?b. &0 <= b /\
                !(x0:rsea_adele) (w1:rsea_adele) (w2:rsea_adele) s.
                  x0 IN ring_carrier(adele_ring k) /\
                  ring_unit (adele_ring k) w1 /\
                  ring_unit (adele_ring k) w2 /\
                  FINITE s /\
                  s SUBSET (ring_carrier k CROSS ring_carrier k) DELETE
                           (ring_0 k,ring_0 k)
                  ==> sum s (\(a1,a2).
                         norm(cbd_rs_tensor k c d p1 p2
                               (ring_mul (adele_ring k) (adele_map k a1) w1,
                                ring_mul (adele_ring k)
                                  (ring_add (adele_ring k)
                                     (ring_mul (adele_ring k)
                                        (adele_map k a1) x0)
                                     (adele_map k a2)) w2)))
                      <= b * (idele_norm k w2 rpow (--r) +
                              idele_norm k w1 rpow (--r) *
                              (&1 + inv(idele_norm k w2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:rsea_fadele`; `p1:rsea_fadele`]
    RSEA_COSET_MAJORANT) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:rsea_fadele`; `p2:rsea_fadele`]
    RSEA_COSET_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; rsea_h1_tm; `r:real`]
    ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ba:real` (LABEL_TAC "la")) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; rsea_h2_tm]
    ADELIC_GAUSSIAN_LATTICE_SUM_IDELE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:real` (LABEL_TAC "lb")) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; rsea_h2_tm; `r:real`]
    ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bc:real` (LABEL_TAC "lc")) THEN
  EXISTS_TAC `abs bc + abs ba * abs bw` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x0:rsea_adele`; `w1:rsea_adele`; `w2:rsea_adele`; `s:A#A->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(w1:rsea_adele) IN ring_carrier(adele_ring (k:A ring)) /\
    (w2:rsea_adele) IN ring_carrier(adele_ring k) /\
    &0 < idele_norm k w1 /\ &0 < idele_norm k w2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:A#A. p IN s
            ==> FST p IN ring_carrier k /\ SND p IN ring_carrier k /\
                ~(p = (ring_0 k,ring_0 k))`
  (LABEL_TAC "sf") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_DELETE; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RSEA_TENSOR_NORM] THEN
  MP_TAC(ISPECL
   [`s:A#A->bool`; rsea_ff_tm; rsea_hh_tm; `ring_0 (k:A ring)`;
    `abs ba * idele_norm (k:A ring) (w1:rsea_adele) rpow (--r)`;
    `abs bw * (&1 + inv(idele_norm (k:A ring) (w2:rsea_adele)))`;
    `abs bc * idele_norm (k:A ring) (w2:rsea_adele) rpow (--r)`]
   SUM_PAIR_FIBRE_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `ba * idele_norm (k:A ring) (w1:rsea_adele) rpow (--r)` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "la" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(t:A->bool) SUBSET IMAGE FST (s:A#A->bool)` THEN
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(a:A) IN ring_carrier k /\ (t:A->bool) SUBSET ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `(a:A) IN IMAGE FST (s:A#A->bool)` THEN
          REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
          UNDISCH_TAC `(t:A->bool) SUBSET IMAGE SND (s:A#A->bool)` THEN
          REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[]];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `bw * (&1 + inv(idele_norm (k:A ring) (w2:rsea_adele)))` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "lb" (MP_TAC o SPECL
         [`ring_mul (adele_ring (k:A ring)) (adele_map k (a:A))
                    (x0:rsea_adele)`;
          `w2:rsea_adele`; `t:A->bool`]) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a2:A` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_add (adele_ring (k:A ring)) (adele_map k (a2:A))
            (ring_mul (adele_ring k) (adele_map k (a:A)) (x0:rsea_adele)) =
          ring_add (adele_ring k)
            (ring_mul (adele_ring k) (adele_map k a) x0) (adele_map k a2)`
         (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC RING_ADD_SYM THEN
        ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER] THEN
        ASM_SMT_TAC[APSB_ADELE_MAP_CARRIER; SUBSET];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN
        REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(t:A->bool) SUBSET ring_carrier k /\ ~(ring_0 (k:A ring) IN t)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `(t:A->bool) SUBSET {b | (ring_0 (k:A ring),b) IN (s:A#A->bool)}` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_SMT_TAC[FST; SND; PAIR_EQ];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `bc * idele_norm (k:A ring) (w2:rsea_adele) rpow (--r)` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "lc" (MP_TAC o SPECL [`w2:rsea_adele`; `t:A->bool`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a2:A` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `(a2:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[RSEA_ADELE_MAP_0; RING_MUL_LZERO; RING_ADD_LZERO;
                     APSB_ADELE_MAP_CARRIER];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
  MATCH_MP_TAC RSEA_LARGE_ARITH THEN
  REWRITE_TAC[REAL_ABS_POS; REAL_LE_INV_EQ] THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC RSEA_GAUSS_IND_BOUNDS THEN
  ASM_REWRITE_TAC[RSEA_SUM_SQUARES_POS]);;

(* Nonnegativity of an expression built with sums, products and powers of    *)
(* idele norms.                                                              *)

let RSEA_NONNEG_TAC =
  REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL;
                CONJ_TAC]) THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_LE_INV_EQ; REAL_POS; REAL_ABS_POS;
               NORM_POS_LE; IDELE_NORM_POS; REAL_LT_IMP_LE; REAL_LE_MUL;
               RING_UNIT_MUL];;

(* The property of a pair q of cosets and a bound b in the proof of          *)
(* RSEA_THETA_PARTIAL (the conclusion of RSEA_PAIR_PARTIAL for q).           *)

let rsea_pb_tm =
 `\(q:rsea_fadele#rsea_fadele) (b:real).
     FST q IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
     SND q IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> &0 <= b /\
         !(x0:rsea_adele) (w1:rsea_adele) (w2:rsea_adele) s.
           x0 IN ring_carrier(adele_ring k) /\
           ring_unit (adele_ring k) w1 /\
           ring_unit (adele_ring k) w2 /\
           FINITE s /\
           s SUBSET (ring_carrier k CROSS ring_carrier k) DELETE
                    (ring_0 k,ring_0 k)
           ==> sum s (\(a1,a2).
                  norm(cbd_rs_tensor k c d (FST q) (SND q)
                        (ring_mul (adele_ring k) (adele_map k a1) w1,
                         ring_mul (adele_ring k)
                           (ring_add (adele_ring k)
                              (ring_mul (adele_ring k)
                                 (adele_map k a1) x0)
                              (adele_map k a2)) w2)))
               <= b * (idele_norm k w2 rpow (--r) +
                       idele_norm k w1 rpow (--r) *
                       (&1 + inv(idele_norm k w2)))`;;

(* The same for the theta series at N(x0) diag(u1,u2) v, uniformly in v in   *)
(* the maximal compact subgroup: the translates of the tensor by v are pairs *)
(* of Gaussian tensors with cosets from a finite list.                       *)

let RSEA_THETA_PARTIAL = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) r.
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &1 <= r
        ==> ?bd. &0 <= bd /\
                 !(t:rsea_adele) x0 u1 u2 (v:rsea_adele^2^2) s.
                   ring_unit (adele_ring k) t /\
                   x0 IN ring_carrier(adele_ring k) /\
                   ring_unit (adele_ring k) u1 /\
                   ring_unit (adele_ring k) u2 /\
                   v IN adelic_maximal_compact k /\
                   FINITE s /\
                   s SUBSET (ring_carrier k CROSS ring_carrier k) DELETE
                            (ring_0 k,ring_0 k)
                   ==> sum s (\(a1,a2).
                          norm(cbd_rs_tensor k c d v1 v2
                           (ring_mul (adele_ring k) t
                             (ring_add (adele_ring k)
                               (ring_mul (adele_ring k) (adele_map k a1)
                                 ((ring_matrix_mul (adele_ring k)
                                    (ring_matrix_mul (adele_ring k)
                                      (ring_mat2 (ring_1(adele_ring k)) x0
                                         (ring_0(adele_ring k))
                                         (ring_1(adele_ring k)))
                                      (ring_mat2 u1 (ring_0(adele_ring k))
                                         (ring_0(adele_ring k)) u2))
                                    v)$1$1))
                               (ring_mul (adele_ring k) (adele_map k a2)
                                 ((ring_matrix_mul (adele_ring k)
                                    (ring_matrix_mul (adele_ring k)
                                      (ring_mat2 (ring_1(adele_ring k)) x0
                                         (ring_0(adele_ring k))
                                         (ring_1(adele_ring k)))
                                      (ring_mat2 u1 (ring_0(adele_ring k))
                                         (ring_0(adele_ring k)) u2))
                                    v)$2$1))),
                            ring_mul (adele_ring k) t
                             (ring_add (adele_ring k)
                               (ring_mul (adele_ring k) (adele_map k a1)
                                 ((ring_matrix_mul (adele_ring k)
                                    (ring_matrix_mul (adele_ring k)
                                      (ring_mat2 (ring_1(adele_ring k)) x0
                                         (ring_0(adele_ring k))
                                         (ring_1(adele_ring k)))
                                      (ring_mat2 u1 (ring_0(adele_ring k))
                                         (ring_0(adele_ring k)) u2))
                                    v)$1$2))
                               (ring_mul (adele_ring k) (adele_map k a2)
                                 ((ring_matrix_mul (adele_ring k)
                                    (ring_matrix_mul (adele_ring k)
                                      (ring_mat2 (ring_1(adele_ring k)) x0
                                         (ring_0(adele_ring k))
                                         (ring_1(adele_ring k)))
                                      (ring_mat2 u1 (ring_0(adele_ring k))
                                         (ring_0(adele_ring k)) u2))
                                    v)$2$2))))))
                       <= bd * idele_norm k t rpow (--r) *
                          (idele_norm k u2 rpow (--r) +
                           idele_norm k u1 rpow (--r) *
                           (&1 + inv(idele_norm k t * idele_norm k u2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                 `v2:rsea_fadele`] RSEA_TENSOR_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tl:rsea_fadele#rsea_fadele->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cp"))) THEN
  MP_TAC(ISPEC rsea_pb_tm FINITE_UNIFORM_REAL_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`q:rsea_fadele#rsea_fadele`; `b:real`; `b':real`] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x0:rsea_adele`; `w1:rsea_adele`; `w2:rsea_adele`; `s:A#A->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    RSEA_NONNEG_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `tl:rsea_fadele#rsea_fadele->bool`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `q:rsea_fadele#rsea_fadele` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `FST(q:rsea_fadele#rsea_fadele) IN
      ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
      SND q IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `c:real`; `d:rsea_fadele`;
        `FST(q:rsea_fadele#rsea_fadele)`; `SND(q:rsea_fadele#rsea_fadele)`;
        `r:real`] RSEA_PAIR_PARTIAL) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
      EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ub"))) THEN
  EXISTS_TAC `bd:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`t:rsea_adele`; `x0:rsea_adele`; `u1:rsea_adele`; `u2:rsea_adele`;
    `v:rsea_adele^2^2`; `s:A#A->bool`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "cp" (MP_TAC o SPEC `v:rsea_adele^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:rsea_fadele` (X_CHOOSE_THEN `p2:rsea_fadele`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "id")))))) THEN
  REMOVE_THEN "ub" (MP_TAC o SPEC `(p1,p2):rsea_fadele#rsea_fadele`) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x0:rsea_adele`; `ring_mul (adele_ring (k:A ring)) t (u1:rsea_adele)`;
    `ring_mul (adele_ring (k:A ring)) t (u2:rsea_adele)`; `s:A#A->bool`]) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN
   `(t:rsea_adele) IN ring_carrier(adele_ring (k:A ring)) /\
    (u1:rsea_adele) IN ring_carrier(adele_ring k) /\
    (u2:rsea_adele) IN ring_carrier(adele_ring k) /\
    (v:rsea_adele^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RSEA_KMAX_GL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL2_ENTRIES) THEN
  SUBGOAL_THEN
   `!p:A#A. p IN s ==> FST p IN ring_carrier k /\ SND p IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_DELETE; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x = x' /\ y = y' ==> x <= y ==> x' <= y'`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(a1,a2):A#A`) THEN
    ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `t:rsea_adele`; `adele_map (k:A ring) a1`;
      `adele_map (k:A ring) a2`; `x0:rsea_adele`; `u1:rsea_adele`;
      `u2:rsea_adele`; `(v:rsea_adele^2^2)$1$1`; `(v:rsea_adele^2^2)$1$2`;
      `(v:rsea_adele^2^2)$2$1`; `(v:rsea_adele^2^2)$2$2`]
     RSEA_IWASAWA_ROWS) THEN
    ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER] THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REMOVE_THEN "id" MATCH_MP_TAC THEN
    RSEA_CARRIER_TAC;
    ASM_SIMP_TAC[IDELE_NORM_MUL; RPOW_MUL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* RS_THETA_SUMMABLE and RS_THETA_BOUND_LARGE.                               *)
(* ------------------------------------------------------------------------- *)

let RSEA_THETA_SUMMABLE = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) (t:rsea_adele)
    (gx:rsea_adele^2^2).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        ring_unit (adele_ring k) t /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> family_summable
              ((ring_carrier k CROSS ring_carrier k) DELETE
               (ring_0 k,ring_0 k))
              (\(a1,a2).
                 cbd_rs_tensor k c d v1 v2
                  (ring_mul (adele_ring k) t
                     (ring_add (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k a1) (gx$1$1))
                        (ring_mul (adele_ring k) (adele_map k a2) (gx$2$1))),
                   ring_mul (adele_ring k) t
                     (ring_add (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k a1) (gx$1$2))
                        (ring_mul (adele_ring k) (adele_map k a2)
                                  (gx$2$2)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:rsea_adele^2^2`] RSEA_IWASAWA_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:rsea_adele` (X_CHOOSE_THEN `u1:rsea_adele`
   (X_CHOOSE_THEN `u2:rsea_adele` (X_CHOOSE_THEN `v:rsea_adele^2^2`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                 `v2:rsea_fadele`; `&1`] RSEA_THETA_PARTIAL) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:rsea_adele`; `x0:rsea_adele`; `u1:rsea_adele`; `u2:rsea_adele`;
    `v:rsea_adele^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  EXISTS_TAC
   `bd * idele_norm (k:A ring) (t:rsea_adele) rpow (-- &1) *
    (idele_norm k (u2:rsea_adele) rpow (-- &1) +
     idele_norm k (u1:rsea_adele) rpow (-- &1) *
     (&1 + inv(idele_norm k t * idele_norm k u2)))` THEN
  X_GEN_TAC `s:A#A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A#A->bool`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LAMBDA_PAIR] THEN DISCH_THEN ACCEPT_TAC);;

let RSEA_THETA_BOUND_LARGE_POS = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) r.
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &1 <= r
        ==> ?bd. &0 <= bd /\
                 !(t:rsea_adele) x0 u1 u2 (v:rsea_adele^2^2).
                   ring_unit (adele_ring k) t /\
                   x0 IN ring_carrier(adele_ring k) /\
                   ring_unit (adele_ring k) u1 /\
                   ring_unit (adele_ring k) u2 /\
                   v IN adelic_maximal_compact k
                   ==> norm(cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t
                             (ring_matrix_mul (adele_ring k)
                               (ring_matrix_mul (adele_ring k)
                                 (ring_mat2 (ring_1(adele_ring k)) x0
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k)))
                                 (ring_mat2 u1 (ring_0(adele_ring k))
                                    (ring_0(adele_ring k)) u2))
                               v)) <=
                       bd * idele_norm k t rpow (--r) *
                       (idele_norm k u2 rpow (--r) +
                        idele_norm k u1 rpow (--r) *
                        (&1 + inv(idele_norm k t * idele_norm k u2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                 `v2:rsea_fadele`; `r:real`] RSEA_THETA_PARTIAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `bd:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pb")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`t:rsea_adele`; `x0:rsea_adele`; `u1:rsea_adele`; `u2:rsea_adele`;
    `v:rsea_adele^2^2`] THEN
  STRIP_TAC THEN REWRITE_TAC[cbd_rs_theta] THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
  X_GEN_TAC `s:A#A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "pb" (MP_TAC o SPECL
   [`t:rsea_adele`; `x0:rsea_adele`; `u1:rsea_adele`; `u2:rsea_adele`;
    `v:rsea_adele^2^2`; `s:A#A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LAMBDA_PAIR] THEN
  DISCH_THEN ACCEPT_TAC);;

let RSEA_THETA_BOUND_LARGE = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) r.
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &1 <= r
        ==> ?bd. !(t:rsea_adele) x0 u1 u2 (v:rsea_adele^2^2).
                   ring_unit (adele_ring k) t /\
                   x0 IN ring_carrier(adele_ring k) /\
                   ring_unit (adele_ring k) u1 /\
                   ring_unit (adele_ring k) u2 /\
                   v IN adelic_maximal_compact k
                   ==> norm(cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t
                             (ring_matrix_mul (adele_ring k)
                               (ring_matrix_mul (adele_ring k)
                                 (ring_mat2 (ring_1(adele_ring k)) x0
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k)))
                                 (ring_mat2 u1 (ring_0(adele_ring k))
                                    (ring_0(adele_ring k)) u2))
                               v)) <=
                       bd * idele_norm k t rpow (--r) *
                       (idele_norm k u2 rpow (--r) +
                        idele_norm k u1 rpow (--r) *
                        (&1 + inv(idele_norm k t * idele_norm k u2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                 `v2:rsea_fadele`; `r:real`] RSEA_THETA_BOUND_LARGE_POS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `bd:real` THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* The pair of Gaussian tensors under a small change of the pair: if the     *)
(* matrix (al be; ga de) of adeles is h-close to 1 at every embedding and    *)
(* does not change the indicator, then                                       *)
(*   |T_c((x,y) w) - T_c(x,y)| <= 32 h T_(c/2)(x,y).                         *)
(* ------------------------------------------------------------------------- *)

let RSEA_SUM_ROW_COMPONENTS = prove
 (`!(k:A ring) (x:rsea_adele) (y:rsea_adele) al ga.
        sum (complex_embeddings k)
            (\e. norm(FST(ring_add (adele_ring k)
                           (ring_mul (adele_ring k) x al)
                           (ring_mul (adele_ring k) y ga)) e) pow 2) =
        sum (complex_embeddings k)
            (\e. norm(FST x e * FST al e + FST y e * FST ga e) pow 2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  SIMP_TAC[RSEA_ADELE_ADD_COMPONENTS; THSM_ADELE_MUL_COMPONENTS]);;

let RSEA_TENSOR_PERTURB = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) h
    (x:rsea_adele) (y:rsea_adele) (al:rsea_adele) be ga de.
        number_field k /\ &0 < c /\ &0 <= h /\ h <= &1 / &32 /\
        (!e. e IN complex_embeddings k
             ==> norm(FST al e - Cx(&1)) <= h /\ norm(FST be e) <= h /\
                 norm(FST ga e) <= h /\ norm(FST de e - Cx(&1)) <= h) /\
        ((?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND(ring_add (adele_ring k) (ring_mul (adele_ring k) x al)
                                          (ring_mul (adele_ring k) y ga)) =
              ring_add (finite_adele_ring(ring_of_integers k)) v1
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)) /\
         (?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND(ring_add (adele_ring k) (ring_mul (adele_ring k) x be)
                                          (ring_mul (adele_ring k) y de)) =
              ring_add (finite_adele_ring(ring_of_integers k)) v2
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)) <=>
         (?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND x =
              ring_add (finite_adele_ring(ring_of_integers k)) v1
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)) /\
         (?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND y =
              ring_add (finite_adele_ring(ring_of_integers k)) v2
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)))
        ==> norm(cbd_rs_tensor k c d v1 v2
                  (ring_add (adele_ring k) (ring_mul (adele_ring k) x al)
                                           (ring_mul (adele_ring k) y ga),
                   ring_add (adele_ring k) (ring_mul (adele_ring k) x be)
                                           (ring_mul (adele_ring k) y de)) -
                 cbd_rs_tensor k c d v1 v2 (x,y)) <=
            (&32 * h) * norm(cbd_rs_tensor k (c / &2) d v1 v2 (x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RSEA_TENSOR_FORM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[RSEA_SUM_ROW_COMPONENTS] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COMPLEX_NORM_0;
                REAL_MUL_RZERO; REAL_LE_REFL]] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; GSYM CX_SUB; COMPLEX_NORM_CX;
              REAL_ABS_EXP] THEN
  W(fun (asl,w) ->
      let df = rand(lhand w) in
      let p' = rand(rand(lhand df)) and p = rand(rand(rand df)) in
      MP_TAC(SPECL [`c:real`; p; p'; `&8 * h`]
        REAL_EXP_NEG_PERTURB_BOUND)) THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[RSEA_SUM_SQUARES_POS];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SUM_ROW_NORM_PERTURB THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Open conditions on an adele that depends continuously on a parameter:     *)
(* its finite part is integral and v times it lies in a coset a0 + d O^; its *)
(* infinite part is close to a complex number at an embedding.               *)
(* ------------------------------------------------------------------------- *)

let RSEA_OPEN_COSET = prove
 (`!(k:A ring) d (a0:rsea_fadele).
        number_field k /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        a0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
        ==> open_in (finite_adele_topology (ring_of_integers k))
              {y | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                       y = ring_add (finite_adele_ring(ring_of_integers k))
                             a0
                             (ring_mul
                               (finite_adele_ring(ring_of_integers k))
                               d z)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:rsea_fadele`; `a0:rsea_fadele`]
    SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR) THEN
  ASM_REWRITE_TAC[schwartz_bruhat] THEN
  DISCH_THEN(MP_TAC o SPEC `{Cx(&1)}` o CONJUNCT1) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:rsea_fadele` THEN
  ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:rsea_fadele`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  ASM_MESON_TAC[INTEGRAL_FINITE_ADELES_SUBRING; SUBRING_OF_IMP_SUBSET;
                SUBSET]);;

let RSEA_OPEN_FC = prove
 (`!(k:A ring) d (v:rsea_fadele) (a0:rsea_fadele) (top:B topology)
    (f:B->rsea_fadele).
        number_field k /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        a0 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        continuous_map (top,finite_adele_topology (ring_of_integers k)) f
        ==> open_in top
              {x | x IN topspace top /\
                   f x IN integral_finite_adeles(ring_of_integers k) /\
                   ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                       ring_mul (finite_adele_ring(ring_of_integers k))
                                v (f x) =
                       ring_add (finite_adele_ring(ring_of_integers k)) a0
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                                   d z)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MATCH_MP_TAC OPEN_IN_CONJ THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:B->rsea_fadele`; `top:B topology`;
      `finite_adele_topology (ring_of_integers (k:A ring))`;
      `integral_finite_adeles(ring_of_integers (k:A ring))`]
     OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES];
    MP_TAC(ISPECL
     [`\x:B. ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                      (v:rsea_fadele) ((f:B->rsea_fadele) x)`;
      `top:B topology`;
      `finite_adele_topology (ring_of_integers (k:A ring))`;
      `{y | ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
              y = ring_add (finite_adele_ring(ring_of_integers k))
                    (a0:rsea_fadele)
                    (ring_mul (finite_adele_ring(ring_of_integers k))
                              d z)}`]
     OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[RSEA_OPEN_COSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; CONTINUOUS_MAP_CONST;
                 TOPSPACE_FINITE_ADELE_TOPOLOGY; ETA_AX]]);;

let RSEA_OPEN_NORM = prove
 (`!(top:B topology) (f:B->complex) c0 h.
        continuous_map (top,euclidean) f
        ==> open_in top {x | x IN topspace top /\ norm(f x - c0) < h}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->complex`; `top:B topology`;
                 `euclidean:complex topology`; `ball(c0:complex,h)`]
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL; IN_BALL; dist] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[NORM_SUB]);;

(* The finite part and the values at the embeddings of an adele that depends *)
(* continuously on a parameter; the entries of a matrix of GL2 of the adeles *)
(* and of its inverse.                                                       *)

let RSEA_CONTINUOUS_ADELE_PARTS = prove
 (`!(k:A ring) (top:B topology) (f:B->rsea_adele).
        number_field k /\ continuous_map (top,adele_topology k) f
        ==> continuous_map (top,finite_adele_topology (ring_of_integers k))
                           (\x. SND(f x)) /\
            (!e. e IN complex_embeddings k
                 ==> continuous_map (top,euclidean) (\x. FST(f x) e))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`top:B topology`; `adele_topology (k:A ring)`;
      `finite_adele_topology (ring_of_integers (k:A ring))`;
      `f:B->rsea_adele`; `SND:rsea_adele->rsea_fadele`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
    MP_TAC(ISPECL
     [`top:B topology`; `adele_topology (k:A ring)`;
      `euclidean:complex topology`; `f:B->rsea_adele`;
      `\x:rsea_adele. FST x (e:A->complex)`] CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`adele_topology (k:A ring)`; `infinite_adele_topology (k:A ring)`;
      `euclidean:complex topology`;
      `FST:rsea_adele->(A->complex)->complex`;
      `\z:(A->complex)->complex. z (e:A->complex)`]
     CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
      REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(ISPECL
       [`\em:A->complex. euclidean:complex topology`;
        `complex_embeddings (k:A ring)`; `e:A->complex`]
       CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

let RSEA_CONTINUOUS_GL_ENTRIES = prove
 (`!(k:A ring) i j.
        number_field k /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               adele_topology k)
              (\w:rsea_adele^2^2. w$i$j) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               adele_topology k)
              (\w:rsea_adele^2^2. (ring_matrix_inv (adele_ring k) w)$i$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2]);;

let RSEA_CONTINUOUS_GL_PARTS = prove
 (`!(k:A ring) i j.
        number_field k /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               finite_adele_topology (ring_of_integers k))
              (\w:rsea_adele^2^2. SND(w$i$j)) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               finite_adele_topology (ring_of_integers k))
              (\w:rsea_adele^2^2.
                  SND((ring_matrix_inv (adele_ring k) w)$i$j)) /\
            (!e. e IN complex_embeddings k
                 ==> continuous_map
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k),
                        euclidean)
                       (\w:rsea_adele^2^2. FST(w$i$j) e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `i:num`; `j:num`] RSEA_CONTINUOUS_GL_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(rsea_adele^2^2)topology`;
    `\w:rsea_adele^2^2. w$i$j`] RSEA_CONTINUOUS_ADELE_PARTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(rsea_adele^2^2)topology`;
    `\w:rsea_adele^2^2. (ring_matrix_inv (adele_ring (k:A ring)) w)$i$j`]
   RSEA_CONTINUOUS_ADELE_PARTS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let RSEA_ADELE_SND_CARRIER = prove
 (`!(k:A ring) (x:rsea_adele).
        x IN ring_carrier(adele_ring k)
        ==> SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS; SND] THEN
  SIMP_TAC[]);;

let RSEA_SND_RING_01 = prove
 (`!k:A ring.
        SND(ring_0(adele_ring k)) =
        ring_0(finite_adele_ring(ring_of_integers k)) /\
        SND(ring_1(adele_ring k)) =
        ring_1(finite_adele_ring(ring_of_integers k)) /\
        (!e. e IN complex_embeddings k
             ==> FST(ring_0(adele_ring k)) e = Cx(&0) /\
                 FST(ring_1(adele_ring k)) e = Cx(&1))`,
  REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING] THEN
  SIMP_TAC[RESTRICTION]);;

let RSEA_MATRIX_INV_1 = prove
 (`!r:B ring. ring_matrix_inv r (ring_matrix_1 r:B^N^N) = ring_matrix_1 r`,
  GEN_TAC THEN
  MP_TAC(ISPEC `general_linear_group (r:B ring):(B^N^N)group`
    GROUP_INV_ID) THEN
  REWRITE_TAC(tl(CONJUNCTS GENERAL_LINEAR_GROUP)));;

let RSEA_GL2_FINITE_RELATIONS = prove
 (`!(k:A ring) (w:rsea_adele^2^2).
        w IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_add (finite_adele_ring(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$1$1)) (SND((ring_matrix_inv (adele_ring k) w)$1$1)))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$1$2)) (SND((ring_matrix_inv (adele_ring k) w)$2$1))) =
            ring_1(finite_adele_ring(ring_of_integers k)) /\
            ring_add (finite_adele_ring(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$1$1)) (SND((ring_matrix_inv (adele_ring k) w)$1$2)))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$1$2)) (SND((ring_matrix_inv (adele_ring k) w)$2$2))) =
            ring_0(finite_adele_ring(ring_of_integers k)) /\
            ring_add (finite_adele_ring(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$2$1)) (SND((ring_matrix_inv (adele_ring k) w)$1$1)))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$2$2)) (SND((ring_matrix_inv (adele_ring k) w)$2$1))) =
            ring_0(finite_adele_ring(ring_of_integers k)) /\
            ring_add (finite_adele_ring(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$2$1)) (SND((ring_matrix_inv (adele_ring k) w)$1$2)))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                 (SND(w$2$2)) (SND((ring_matrix_inv (adele_ring k) w)$2$2))) =
            ring_1(finite_adele_ring(ring_of_integers k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `w:rsea_adele^2^2`]
    RSEA_GL2_INVERSE_RELATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(end_itlist CONJ
     (map (AP_TERM `SND:rsea_adele->rsea_fadele`)
          (fst(chop_list 4 (CONJUNCTS(CONJUNCT2 th))))))) THEN
  REWRITE_TAC[RSEA_ADELE_ADD_COMPONENTS; THSM_ADELE_MUL_COMPONENTS;
              RSEA_SND_RING_01]);;

(* ------------------------------------------------------------------------- *)
(* The neighbourhood of 1 in GL2 of the adeles. rsea_nb_tm is the condition  *)
(* on a matrix w (free variables k, d, v1, v2, h, w): for w and for its      *)
(* inverse, the finite parts of the entries are integral and map the row     *)
(* (v1,v2) into the product of the cosets v1 + d O^, v2 + d O^ entry by      *)
(* entry; the entries of w are h-close to those of 1 at every embedding.     *)
(* The statements of RSEA_NBHD_USE and RSEA_NBHD_OPEN are built from it.     *)
(* ------------------------------------------------------------------------- *)

let rsea_fc_tm =
 `(yq:rsea_fadele) IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
  ?z. z IN integral_finite_adeles(ring_of_integers k) /\
      ring_mul (finite_adele_ring(ring_of_integers k)) (vq:rsea_fadele) yq =
      ring_add (finite_adele_ring(ring_of_integers k)) (aq:rsea_fadele)
        (ring_mul (finite_adele_ring(ring_of_integers k)) d z)`;;

let rsea_nb_tm =
  let fc v a y =
    vsubst [v,`vq:rsea_fadele`; a,`aq:rsea_fadele`; y,`yq:rsea_fadele`]
           rsea_fc_tm in
  let v1 = `v1:rsea_fadele` and v2 = `v2:rsea_fadele`
  and z0 = `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))` in
  let fin4 m =
    let en t = vsubst [m,`mq:rsea_adele^2^2`] t in
    [fc v1 v1 (en `SND((mq:rsea_adele^2^2)$1$1)`);
     fc v1 z0 (en `SND((mq:rsea_adele^2^2)$1$2)`);
     fc v2 z0 (en `SND((mq:rsea_adele^2^2)$2$1)`);
     fc v2 v2 (en `SND((mq:rsea_adele^2^2)$2$2)`)] in
  list_mk_conj
   (fin4 `w:rsea_adele^2^2` @
    fin4 `ring_matrix_inv (adele_ring (k:A ring)) (w:rsea_adele^2^2)` @
    [`!e. e IN complex_embeddings (k:A ring)
          ==> norm(FST((w:rsea_adele^2^2)$1$1) e - Cx(&1)) < h /\
              norm(FST(w$1$2) e - Cx(&0)) < h /\
              norm(FST(w$2$1) e - Cx(&0)) < h /\
              norm(FST(w$2$2) e - Cx(&1)) < h`]);;

let rsea_nb_set =
  rand(concl(DEPTH_CONV BETA_CONV
   (vsubst [mk_abs(`w:rsea_adele^2^2`,rsea_nb_tm),
            `nbq:rsea_adele^2^2->bool`]
     `{w:rsea_adele^2^2 |
        w IN topspace(general_linear_topology (adele_ring (k:A ring))
                                              (adele_topology k)) /\
        (nbq:rsea_adele^2^2->bool) w}`)));;

let RSEA_NBHD_USE = prove
 (list_mk_forall
   ([`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
     `v2:rsea_fadele`; `h:real`; `w:rsea_adele^2^2`],
    mk_imp
     (mk_conj
       (`number_field (k:A ring) /\ &0 < c /\
         ring_unit (finite_adele_ring(ring_of_integers k)) (d:rsea_fadele) /\
         (v1:rsea_fadele) IN
         ring_carrier(finite_adele_ring(ring_of_integers k)) /\
         (v2:rsea_fadele) IN
         ring_carrier(finite_adele_ring(ring_of_integers k)) /\
         &0 <= h /\ h <= &1 / &32 /\
         (w:rsea_adele^2^2) IN
         group_carrier(general_linear_group(adele_ring k))`,
        rsea_nb_tm),
      `!(x:rsea_adele) (y:rsea_adele).
          x IN ring_carrier(adele_ring (k:A ring)) /\
          y IN ring_carrier(adele_ring k)
          ==> norm(cbd_rs_tensor k c d v1 v2
                    (ring_add (adele_ring k)
                       (ring_mul (adele_ring k) x ((w:rsea_adele^2^2)$1$1))
                       (ring_mul (adele_ring k) y (w$2$1)),
                     ring_add (adele_ring k)
                       (ring_mul (adele_ring k) x (w$1$2))
                       (ring_mul (adele_ring k) y (w$2$2))) -
                   cbd_rs_tensor k c d v1 v2 (x,y)) <=
              (&32 * h) * norm(cbd_rs_tensor k (c / &2) d v1 v2 (x,y))`)),
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEA_GL2_FINITE_RELATIONS) THEN
  MAP_EVERY X_GEN_TAC [`x:rsea_adele`; `y:rsea_adele`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RSEA_TENSOR_PERTURB THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:A->complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RSEA_ADELE_ADD_COMPONENTS; THSM_ADELE_MUL_COMPONENTS] THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `integral_finite_adeles(ring_of_integers (k:A ring))`;
    `d:rsea_fadele`; `v1:rsea_fadele`; `v2:rsea_fadele`;
    `SND((w:rsea_adele^2^2)$1$1)`; `SND((w:rsea_adele^2^2)$1$2)`;
    `SND((w:rsea_adele^2^2)$2$1)`; `SND((w:rsea_adele^2^2)$2$2)`;
    `SND((ring_matrix_inv (adele_ring (k:A ring)) (w:rsea_adele^2^2))$1$1)`;
    `SND((ring_matrix_inv (adele_ring (k:A ring)) (w:rsea_adele^2^2))$1$2)`;
    `SND((ring_matrix_inv (adele_ring (k:A ring)) (w:rsea_adele^2^2))$2$1)`;
    `SND((ring_matrix_inv (adele_ring (k:A ring)) (w:rsea_adele^2^2))$2$2)`]
   RING_COSET_ROW_STABLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; RING_UNIT_IN_CARRIER];
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RSEA_ADELE_SND_CARRIER]]);;

let RSEA_NBHD_OPEN = prove
 (list_mk_forall
   ([`k:A ring`; `d:rsea_fadele`; `v1:rsea_fadele`; `v2:rsea_fadele`;
     `h:real`],
    mk_imp
     (`number_field (k:A ring) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) (d:rsea_fadele) /\
       (v1:rsea_fadele) IN
       ring_carrier(finite_adele_ring(ring_of_integers k)) /\
       (v2:rsea_fadele) IN
       ring_carrier(finite_adele_ring(ring_of_integers k)) /\
       &0 < h`,
      vsubst [rsea_nb_set,`sq:rsea_adele^2^2->bool`]
       `open_in (general_linear_topology (adele_ring (k:A ring))
                                         (adele_topology k))
                (sq:rsea_adele^2^2->bool) /\
        ring_matrix_1 (adele_ring k) IN sq`)),
  let rec split n =
    if n = 0 then ALL_TAC else
    MATCH_MP_TAC OPEN_IN_CONJ THEN CONJ_TAC THENL [ALL_TAC; split (n - 1)] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (i,j) ->
      MP_TAC(SPECL [`k:A ring`; i; j] RSEA_CONTINUOUS_GL_PARTS))
    [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [split 8 THENL
     (replicate
       (MATCH_MP_TAC RSEA_OPEN_FC THEN ASM_REWRITE_TAC[RING_0]) 8 @
      [MATCH_MP_TAC OPEN_IN_FORALL_FINITE_GSPEC THEN
       ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
       X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
       REPEAT(MATCH_MP_TAC OPEN_IN_CONJ THEN CONJ_TAC) THEN
       MATCH_MP_TAC RSEA_OPEN_NORM THEN ASM_SIMP_TAC[]]);
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                IN_GENERAL_LINEAR_GROUP_1; RSEA_MATRIX_INV_1] THEN
    REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    SIMP_TAC[RSEA_SND_RING_01; COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(EXISTS_TAC
         `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`) THEN
    ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; IN_SUBRING_0; IN_SUBRING_1;
                 RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_0; RING_UNIT_IN_CARRIER]]);;

(* The neighbourhood, as an existence statement: for e > 0 an open set u of  *)
(* GL2 of the adeles containing 1 on which the tensor changes by at most e   *)
(* times the tensor with c / 2.                                              *)

let RSEA_NBHD = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) e.
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &0 < e
        ==> ?u. open_in (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) u /\
                ring_matrix_1 (adele_ring k) IN u /\
                !(w:rsea_adele^2^2) (x:rsea_adele) (y:rsea_adele).
                   w IN u /\ x IN ring_carrier(adele_ring k) /\
                   y IN ring_carrier(adele_ring k)
                   ==> w IN group_carrier
                             (general_linear_group(adele_ring k)) /\
                       norm(cbd_rs_tensor k c d v1 v2
                             (ring_add (adele_ring k)
                                (ring_mul (adele_ring k) x (w$1$1))
                                (ring_mul (adele_ring k) y (w$2$1)),
                              ring_add (adele_ring k)
                                (ring_mul (adele_ring k) x (w$1$2))
                                (ring_mul (adele_ring k) y (w$2$2))) -
                            cbd_rs_tensor k c d v1 v2 (x,y)) <=
                       e * norm(cbd_rs_tensor k (c / &2) d v1 v2 (x,y))`,
  let hh = `min (e / &32) (&1 / &32)` in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `d:rsea_fadele`; `v1:rsea_fadele`;
                `v2:rsea_fadele`; hh] RSEA_NBHD_OPEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  EXISTS_TAC (vsubst [hh,`h:real`] rsea_nb_set) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`w:rsea_adele^2^2`; `x:rsea_adele`; `y:rsea_adele`] THEN
  REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nb")) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   (vsubst [hh,`h:real`]
     `(&32 * h) *
      norm(cbd_rs_tensor (k:A ring) (c / &2) d v1 v2
            (x:rsea_adele,y:rsea_adele))`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                  `v2:rsea_fadele`; hh; `w:rsea_adele^2^2`]
      RSEA_NBHD_USE) THEN
    ANTS_TAC THENL
     [REMOVE_THEN "nb" (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    REAL_ARITH_TAC]);;

(* The theta series under right multiplication of gx by an element of the    *)
(* neighbourhood: the change is at most e times the theta series of the      *)
(* tensor with c / 2.                                                        *)

let RSEA_THETA_PERTURB = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) e.
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &0 < e
        ==> ?u. open_in (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) u /\
                ring_matrix_1 (adele_ring k) IN u /\
                !(w:rsea_adele^2^2) (t:rsea_adele) (gx:rsea_adele^2^2).
                   w IN u /\ ring_unit (adele_ring k) t /\
                   gx IN group_carrier(general_linear_group(adele_ring k))
                   ==> w IN group_carrier
                             (general_linear_group(adele_ring k)) /\
                       norm(cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t
                              (ring_matrix_mul (adele_ring k) gx w) -
                            cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx)
                       <= e * norm(cbd_rs_theta k
                                    (cbd_rs_tensor k (c / &2) d v1 v2) t gx)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                 `v2:rsea_fadele`; `e:real`] RSEA_NBHD) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:rsea_adele^2^2->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "nbp"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`w:rsea_adele^2^2`; `t:rsea_adele`; `gx:rsea_adele^2^2`] THEN
  STRIP_TAC THEN
  USE_THEN "nbp" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP th
    (CONJ (ASSUME `(w:rsea_adele^2^2) IN u`)
          (CONJ (ISPEC `adele_ring (k:A ring)` RING_0)
                (ISPEC `adele_ring (k:A ring)` RING_0)))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
    `v2:rsea_fadele`; `t:rsea_adele`;
    `ring_matrix_mul (adele_ring (k:A ring)) (gx:rsea_adele^2^2)
       (w:rsea_adele^2^2)`]
   RSEA_THETA_SUMMABLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
    `v2:rsea_fadele`; `t:rsea_adele`; `gx:rsea_adele^2^2`]
   RSEA_THETA_SUMMABLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c / &2`; `d:rsea_fadele`; `v1:rsea_fadele`;
    `v2:rsea_fadele`; `t:rsea_adele`; `gx:rsea_adele^2^2`]
   RSEA_THETA_SUMMABLE) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL; REAL_HALF] THEN
  REWRITE_TAC[cbd_rs_theta; LAMBDA_PAIR] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  W(fun (asl,w) ->
      let dt = rand(lhand w) in
      let g1 = rand(lhand dt) and f2 = rand(rand dt)
      and ix = rand(rator(rand dt)) in
      MP_TAC(ISPECL [ix; g1; f2] FAMILY_SUM_SUB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN X_GEN_TAC `s:A#A->bool` THEN
  STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_NORM_LE_FAMILY_SUM_DOMINATED THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RSEA_TENSOR_REAL_POS] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `(s:A#A->bool) SUBSET
    (ring_carrier k CROSS ring_carrier k) DELETE (ring_0 k,ring_0 k)` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `(a1,a2):A#A`) THEN
  ASM_REWRITE_TAC[IN_DELETE; IN_CROSS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `gx:rsea_adele^2^2`]
    RSEA_GL2_ENTRIES) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `w:rsea_adele^2^2`]
    RSEA_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `t:rsea_adele`; `adele_map (k:A ring) a1`;
    `adele_map (k:A ring) a2`;
    `(gx:rsea_adele^2^2)$1$1`; `(gx:rsea_adele^2^2)$1$2`;
    `(gx:rsea_adele^2^2)$2$1`; `(gx:rsea_adele^2^2)$2$2`;
    `(w:rsea_adele^2^2)$1$1`; `(w:rsea_adele^2^2)$1$2`;
    `(w:rsea_adele^2^2)$2$1`; `(w:rsea_adele^2^2)$2$2`]
   RSEA_ROW_MUL) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  USE_THEN "nbp" (fun th ->
    MATCH_MP_TAC(MATCH_MP (TAUT `(a ==> b /\ c) ==> (a ==> c)`)
                          (SPEC_ALL th))) THEN
  RSEA_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theta series of a pair of Gaussian tensors is continuous in the idele *)
(* t: scalar matrices depend continuously on the idele, a right factor       *)
(* [s 0; 0 s] of gx multiplies t by s (RSEA_THETA_RSCALAR), and the change   *)
(* under a right factor near 1 is small (RSEA_THETA_PERTURB).                *)
(* ------------------------------------------------------------------------- *)

let RSEA_CONTINUOUS_IDELE_SCALAR = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (idele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (\s:rsea_adele.
                ring_mat2 s (ring_0(adele_ring k)) (ring_0(adele_ring k)) s
                :rsea_adele^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
    `idele_topology (k:A ring)`; `\x:rsea_adele. x`]
   CONTINUOUS_MAP_GL2_SCALAR) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               CONTINUOUS_MAP_IDELE_INCLUSION; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring (k:A ring)) =
    (\x. x) o group_inv (unit_group(adele_ring k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
  SIMP_TAC[topological_group]);;

(* A quotient of e that stays below e after multiplication by m.             *)

let RSEA_EPS_LEMMA = prove
 (`!e m. &0 < e /\ &0 <= m
         ==> &0 < e / (m + &1) /\ e / (m + &1) * m < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e / (m + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `e / (m + &1) * (m + &1) = e`
   (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])
  THENL [MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let RSEA_THETA_CONTINUOUS = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) (gx:rsea_adele^2^2).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map (idele_topology k,euclidean)
              (\t. cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_NEIGHBOURHOOD THEN
  EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`t0:rsea_adele`; `e:real`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `mm = norm(cbd_rs_theta (k:A ring) (cbd_rs_tensor k (c / &2) d v1 v2)
                           t0 (gx:rsea_adele^2^2))` THEN
  SUBGOAL_THEN `&0 <= mm` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:real`; `mm:real`] RSEA_EPS_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
    `v2:rsea_fadele`; `e / (mm + &1)`] RSEA_THETA_PERTURB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:rsea_adele^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "pt")))) THEN
  EXISTS_TAC
   `{s:rsea_adele |
     s IN topspace(idele_topology (k:A ring)) /\
     ring_mat2 s (ring_0(adele_ring k)) (ring_0(adele_ring k)) s IN
     (u:rsea_adele^2^2->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(rsea_adele^2^2)topology` THEN
    ASM_SIMP_TAC[RSEA_CONTINUOUS_IDELE_SCALAR];
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY; RING_UNIT_1;
                 GSYM RING_MATRIX_1_MAT2];
    ALL_TAC] THEN
  X_GEN_TAC `w:rsea_adele` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_rs_tensor (k:A ring) c d v1 v2`; `t0:rsea_adele`;
    `w:rsea_adele`; `gx:rsea_adele^2^2`] RSEA_THETA_RSCALAR) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "pt" (MP_TAC o SPECL
   [`ring_mat2 w (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k)) w
     :rsea_adele^2^2`;
    `t0:rsea_adele`; `gx:rsea_adele^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `b < e ==> a <= b ==> a < e`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of functions of the idele norm over a fundamental domain of the *)
(* principal ideles: y / (1 + y^2) and y^a cut off at y <= 1. These four     *)
(* lemmas are those of FLT/cbd_rs_eisbound.ml (which cannot be loaded        *)
(* here: it assumes the statements of this file), under names of this file.  *)
(* ------------------------------------------------------------------------- *)

let RSEA_RPOW_CUTOFF_INTEGRAL = prove
 (`!a. &0 < a
       ==> ((\y. (if y <= &1 then y rpow a else &0) * inv y)
            has_real_integral inv a) {y | &0 < y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y:real. inv a * y rpow a`; `\y:real. y rpow (a - &1)`; `&0`; `&1`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`y:real`; `a:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o SPEC `inv a:real` o
        MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ONE; RPOW_ZERO; REAL_LT_IMP_NZ; REAL_MUL_RID;
               REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
  EXISTS_TAC
   `\y. if y IN real_interval[&0,&1] then y rpow (a - &1) else &0` THEN
  EXISTS_TAC `{&0}` THEN
  ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  X_GEN_TAC `y:real` THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
  DISCH_TAC THEN ASM_CASES_TAC `&0 < y` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1; real_div];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let RSEA_INTEGRABLE_MAJORANT = prove
 (`(\y. (y * inv(&1 + y pow 2)) * inv y) real_integrable_on {y | &0 < y}`,
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC `\y:real. inv(&1 + y pow 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
    EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; is_realinterval; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MESON_TAC[HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE;
                HAS_REAL_INTEGRAL_INTEGRABLE];
      REAL_ARITH_TAC]]);;

let RSEA_NORM_INTEGRALS = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom
        ==> ?vo. &0 < vo /\
                 measure_real_integrable (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 &0 <= measure_real_integral (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 (!a. &0 < a
                      ==> measure_real_integrable (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) /\
                          measure_real_integral (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) =
                          vo * inv a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `vo:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nif")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y. &0 < y ==> &0 <= y * inv(&1 + y pow 2)` ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [REMOVE_THEN "nif" (MP_TAC o SPEC `\y:real. y * inv(&1 + y pow 2)`) THEN
    ASM_REWRITE_TAC[RSEA_INTEGRABLE_MAJORANT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    REWRITE_TAC[RSEA_INTEGRABLE_MAJORANT; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    X_GEN_TAC `a:real` THEN DISCH_TAC THEN
    REMOVE_THEN "nif" (MP_TAC o SPEC
     `\y:real. if y <= &1 then y rpow a else &0`) THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC `a:real` RSEA_RPOW_CUTOFF_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `y:real` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_REFL];
        ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]]);;

let RSEA_INV_LE_MAJORANT = prove
 (`!y. &1 < y ==> inv y <= &2 * (y * inv(&1 + y pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < y /\ &0 < &1 + y pow 2 /\ &1 + y pow 2 <= &2 * y pow 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(ISPECL [`&1`; `y:real`; `&1`; `y:real`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv y = (&1 + y pow 2) * (inv y * inv(&1 + y pow 2)) /\
    &2 * (y * inv(&1 + y pow 2)) =
    (&2 * y pow 2) * (inv y * inv(&1 + y pow 2))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [UNDISCH_TAC `&0 < y` THEN UNDISCH_TAC `&0 < &1 + y pow 2` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Real inequalities for the two halves of the domain: y is the idele norm   *)
(* of the variable of integration, n the norm of the theta series, bounded   *)
(* as in RSEA_THETA_BOUND_LARGE_POS with r = 2 x + 1 (where 1 < y) and with  *)
(* r = 1 (where y <= 1), x the exponent.                                     *)
(* ------------------------------------------------------------------------- *)

let RSEA_LARGE_REAL = prove
 (`!x y n bd p1 p2 a2.
        &1 < y /\ &0 <= bd /\ &0 <= p1 /\ &0 <= p2 /\ &0 < a2 /\
        n <= bd * y rpow (--(&2 * x + &1)) *
             (p2 + p1 * (&1 + inv(y * a2)))
        ==> n * y rpow (&2 * x) <=
            (&2 * bd * (p2 + p1 * (&1 + inv a2))) *
            (y * inv(&1 + y pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(y * a2) <= inv a2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y rpow (--(&2 * x + &1)) * y rpow (&2 * x) = inv y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    REWRITE_TAC[REAL_ARITH `--(&2 * x + &1) + &2 * x = -- &1`] THEN
    REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= y rpow (--(&2 * x + &1)) /\ &0 <= y rpow (&2 * x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `q = y rpow (--(&2 * x + &1))` THEN
  SUBGOAL_THEN `n <= (bd * (p2 + p1 * (&1 + inv a2))) * q` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `bd * q * (p2 + p1 * (&1 + inv(y * a2)))` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `(a * b) * q = a * q * b`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bd * (p2 + p1 * (&1 + inv a2))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `c0 = bd * (p2 + p1 * (&1 + inv a2))` THEN
  TRANS_TAC REAL_LE_TRANS `(c0 * q) * y rpow (&2 * x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `c0 * i <= c0 * (&2 * m) ==> c0 * i <= &2 * c0 * m`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RSEA_INV_LE_MAJORANT]);;

let RSEA_SMALL_REAL = prove
 (`!x y n bd p1 p2 a2.
        &0 < y /\ y <= &1 /\ &0 <= bd /\ &0 <= p1 /\ &0 <= p2 /\ &0 < a2 /\
        n <= bd * y rpow (-- &1) * (p2 + p1 * (&1 + inv(y * a2)))
        ==> n * y rpow (&2 * x) <=
            (bd * (p2 + p1 * (&1 + inv a2))) * y rpow (&2 * x - &2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1; REAL_INV_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= inv y /\ &0 <= inv a2 /\ &0 <= y rpow (&2 * x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INV_1_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
                 RPOW_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y rpow (&2 * x - &2) = y rpow (&2 * x) * inv y * inv y`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; real_div; REAL_POW_2; REAL_INV_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `iy = inv y` THEN ABBREV_TAC `ia = inv a2` THEN
  ABBREV_TAC `wy = y rpow (&2 * x)` THEN
  SUBGOAL_THEN `n <= (bd * (p2 + p1 * (&1 + ia))) * iy * iy`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `bd * iy * (p2 + p1 * (&1 + iy * ia))` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `(a * b) * iy * iy = a * (iy * iy) * b`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (iy * (iy - &1)) * (p1 + p2)
      ==> iy * (p2 + p1 * (&1 + iy * ia)) <=
          (iy * iy) * (p2 + p1 * (&1 + ia))`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `((bd * (p2 + p1 * (&1 + ia))) * iy * iy) * wy` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The majorant of the theta series at gx as a function of the idele t: a    *)
(* combination of the two functions of the idele norm of                     *)
(* RSEA_NORM_INTEGRALS (exponent x > 1).                                     *)
(* ------------------------------------------------------------------------- *)

let RSEA_THETA_MAJORANT = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) x (gx:rsea_adele^2^2).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &1 < x /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ?c1 c2.
              &0 <= c1 /\ &0 <= c2 /\
              !t. ring_unit (adele_ring k) t
                  ==> norm(cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx) *
                      idele_norm k t rpow (&2 * x) <=
                      c1 * (idele_norm k t * inv(&1 + idele_norm k t pow 2)) +
                      c2 * (if idele_norm k t <= &1
                            then idele_norm k t rpow (&2 * x - &2) else &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:rsea_adele^2^2`] RSEA_IWASAWA_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:rsea_adele` (X_CHOOSE_THEN `u1:rsea_adele`
   (X_CHOOSE_THEN `u2:rsea_adele` (X_CHOOSE_THEN `v:rsea_adele^2^2`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                 `v2:rsea_fadele`; `&2 * x + &1`]
    RSEA_THETA_BOUND_LARGE_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bl:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lg"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
                 `v2:rsea_fadele`; `&1`] RSEA_THETA_BOUND_LARGE_POS) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sm"))) THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) (u2:rsea_adele)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &0 <= idele_norm (k:A ring) (u1:rsea_adele) rpow z /\
        &0 <= idele_norm k (u2:rsea_adele) rpow z`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[IDELE_NORM_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= &2 * bl *
          (idele_norm (k:A ring) (u2:rsea_adele) rpow (--(&2 * x + &1)) +
           idele_norm k (u1:rsea_adele) rpow (--(&2 * x + &1)) *
           (&1 + inv(idele_norm k u2))) /\
    &0 <= bs *
          (idele_norm (k:A ring) (u2:rsea_adele) rpow (-- &1) +
           idele_norm k (u1:rsea_adele) rpow (-- &1) *
           (&1 + inv(idele_norm k u2)))`
  STRIP_ASSUME_TAC THENL [RSEA_NONNEG_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`&2 * bl *
     (idele_norm (k:A ring) (u2:rsea_adele) rpow (--(&2 * x + &1)) +
      idele_norm k (u1:rsea_adele) rpow (--(&2 * x + &1)) *
      (&1 + inv(idele_norm k u2)))`;
    `bs *
     (idele_norm (k:A ring) (u2:rsea_adele) rpow (-- &1) +
      idele_norm k (u1:rsea_adele) rpow (-- &1) *
      (&1 + inv(idele_norm k u2)))`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsea_adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) (t:rsea_adele)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= idele_norm (k:A ring) (t:rsea_adele) *
          inv(&1 + idele_norm k t pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_CASES_TAC `idele_norm (k:A ring) (t:rsea_adele) <= &1` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ p <= b ==> p <= a + b`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RSEA_SMALL_REAL THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
    SUBGOAL_THEN `&1 < idele_norm (k:A ring) (t:rsea_adele)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RSEA_LARGE_REAL THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "lg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The domain of integration, continuity and measurability of the integrand  *)
(* of the Eisenstein series, and its norm.                                   *)
(* ------------------------------------------------------------------------- *)

let RSEA_DOMAIN_FACTS = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom
        ==> dom IN measure_sets mi /\
            radon_measure (idele_topology k) mi /\
            left_invariant_measure (unit_group(adele_ring k)) mi /\
            measure_carrier mi = {t | ring_unit (adele_ring k) t} /\
            measure_carrier(restrict_measure mi dom) = dom /\
            (!t. t IN dom ==> ring_unit (adele_ring k) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(dom:rsea_adele->bool) IN measure_sets mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure (idele_topology (k:A ring))
                  (mi:rsea_adele measure_space)`
  ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `left_invariant_measure (unit_group(adele_ring (k:A ring)))
                           (mi:rsea_adele measure_space)`
  ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mi:rsea_adele measure_space) =
    {t | ring_unit (adele_ring (k:A ring)) t}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  MP_TAC(ISPECL [`mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
    MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN ACCEPT_TAC);;

let RSEA_CONTINUOUS_REAL_IDELE_NORM_RPOW = prove
 (`!(k:A ring) y.
        number_field k
        ==> continuous_map (idele_topology k,euclideanreal)
                           (\u. idele_norm k u rpow y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\s:real. s rpow y`]
    CONTINUOUS_MAP_IDELE_NORM_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL]);;

let RSEA_INTEGRAND_CONTINUOUS = prove
 (`!(k:A ring) c d (v1:rsea_fadele) (v2:rsea_fadele) et y
    (gx:rsea_adele^2^2).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        hecke_character k et /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map (idele_topology k,euclidean)
              (\t. cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx * et t *
                   Cx(idele_norm k t rpow y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RSEA_HECKE_CHARACTER] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RSEA_THETA_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  ASM_SIMP_TAC[ETA_AX; RSEA_CONTINUOUS_MAP_IDELE_NORM_RPOW]);;

let RSEA_INTEGRAND_NORM = prove
 (`!(k:A ring) et (t:rsea_adele) y z.
        number_field k /\ has_modulus k et (&0) /\
        ring_unit (adele_ring k) t
        ==> norm(z * et t * Cx(idele_norm k t rpow y)) =
            norm z * idele_norm k t rpow y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_modulus; RPOW_0] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_MUL_LID] THEN
  AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL] THEN
  MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
  ASM_SIMP_TAC[IDELE_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* The norm of the theta series times |t|^(2x) is integrable over a          *)
(* fundamental domain of the principal ideles for x > 1, and                 *)
(* RS_EIS_INTEGRABLE.                                                        *)
(* ------------------------------------------------------------------------- *)

let RSEA_THETA_NORM_INTEGRABLE = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool)
    c d (v1:rsea_fadele) (v2:rsea_fadele) x (gx:rsea_adele^2^2).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom /\
        &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        &1 < x /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_real_integrable (restrict_measure mi dom)
              (\t. norm(cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx) *
                   idele_norm k t rpow (&2 * x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   RSEA_DOMAIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   RSEA_NORM_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vo:real`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPEC `&2 * x - &2`))))) THEN
  ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
    `v2:rsea_fadele`; `x:real`; `gx:rsea_adele^2^2`]
   RSEA_THETA_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "mj"))))) THEN
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure mi dom)
     (\t:rsea_adele.
        c1 * (idele_norm (k:A ring) t * inv(&1 + idele_norm k t pow 2)) +
        c2 * (if idele_norm k t <= &1
              then idele_norm k t rpow (&2 * x - &2) else &0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`restrict_measure (mi:rsea_adele measure_space) dom`;
      `\t:rsea_adele.
         idele_norm (k:A ring) t * inv(&1 + idele_norm k t pow 2)`;
      `c1:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    MP_TAC(ISPECL
     [`restrict_measure (mi:rsea_adele measure_space) dom`;
      `\t:rsea_adele.
         if idele_norm (k:A ring) t <= &1
         then idele_norm k t rpow (&2 * x - &2) else &0`;
      `c2:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`restrict_measure (mi:rsea_adele measure_space) dom`;
      `\t:rsea_adele.
         c1 * (idele_norm (k:A ring) t * inv(&1 + idele_norm k t pow 2))`;
      `\t:rsea_adele.
         c2 * (if idele_norm (k:A ring) t <= &1
               then idele_norm k t rpow (&2 * x - &2) else &0)`]
     MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure (mi:rsea_adele measure_space) dom`;
    `\t:rsea_adele.
       norm(cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2) t
                         (gx:rsea_adele^2^2)) *
       idele_norm k t rpow (&2 * x)`;
    `\t:rsea_adele.
       c1 * (idele_norm (k:A ring) t * inv(&1 + idele_norm k t pow 2)) +
       c2 * (if idele_norm k t <= &1
             then idele_norm k t rpow (&2 * x - &2) else &0)`]
   MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_IMP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_RADON_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
      MATCH_MP_TAC RSEA_THETA_CONTINUOUS THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RSEA_CONTINUOUS_REAL_IDELE_NORM_RPOW]];
    X_GEN_TAC `t:rsea_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:rsea_adele)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      ASM_SIMP_TAC[IDELE_NORM_POS];
      REMOVE_THEN "mj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let RSEA_EIS_INTEGRABLE = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool)
    c d (v1:rsea_fadele) (v2:rsea_fadele) et x (gx:rsea_adele^2^2).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom /\
        &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        hecke_character k et /\ has_modulus k et (&0) /\ &1 < x /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable (restrict_measure mi dom)
              (\t. cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx * et t *
                   Cx(idele_norm k t rpow (&2 * x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   RSEA_DOMAIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_NORM_DOMINATED THEN
  EXISTS_TAC
   `\t:rsea_adele.
       norm(cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2) t
                         (gx:rsea_adele^2^2)) *
       idele_norm k t rpow (&2 * x)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_IMP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_RADON_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RSEA_INTEGRAND_CONTINUOUS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSEA_THETA_NORM_INTEGRABLE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:rsea_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:rsea_adele)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RSEA_INTEGRAND_NORM; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series: invariance under GL2 of k on the left and under    *)
(* the stabilizer of the tensor in the maximal compact subgroup on the       *)
(* right, the action of the centre, and independence of the fundamental      *)
(* domain (RS_EIS_LEFT_INVARIANT, RS_EIS_RIGHT_INVARIANT, RS_EIS_CENTRE,     *)
(* RS_EIS_DOMAIN_INDEPENDENT).                                               *)
(* ------------------------------------------------------------------------- *)

let RSEA_INTEGRAL_EQ_ON = prove
 (`!(m:B measure_space) (f:B->real^N) h.
        (!x. x IN measure_carrier m ==> f x = h x)
        ==> measure_integral m f = measure_integral m h`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

(* The integrand of the Eisenstein series is invariant under principal       *)
(* ideles (any function ph on pairs of adeles).                              *)

let RSEA_INTEGRAND_INVARIANT = prove
 (`!(k:A ring) (ph:rsea_adele#rsea_adele->complex) et y (gx:rsea_adele^2^2)
    (z:rsea_adele) (t:rsea_adele).
        number_field k /\ hecke_character k et /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        z IN principal_ideles k /\ ring_unit (adele_ring k) t
        ==> cbd_rs_theta k ph (ring_mul (adele_ring k) z t) gx *
            et (ring_mul (adele_ring k) z t) *
            Cx(idele_norm k (ring_mul (adele_ring k) z t) rpow y) =
            cbd_rs_theta k ph t gx * et t * Cx(idele_norm k t rpow y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RSEA_HECKE_CHARACTER] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:rsea_adele`] RSEA_PRINCIPAL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RSEA_THETA_PRINCIPAL; RING_UNIT_IN_CARRIER; IDELE_NORM_MUL;
               REAL_MUL_LID; COMPLEX_MUL_LID]);;

let RSEA_EIS_LEFT_INVARIANT = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool)
    c d (v1:rsea_fadele) (v2:rsea_fadele) et x (q:A^2^2)
    (gx:rsea_adele^2^2).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom /\
        &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        hecke_character k et /\ has_modulus k et (&0) /\ &1 < x /\
        q IN group_carrier(general_linear_group k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2) et x
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_map (adele_map k) q) gx) =
            cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2) et x gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   RSEA_DOMAIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_rs_eis] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL; RSEA_IDELE_NORM_DET_MUL;
               IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RSEA_INTEGRAL_EQ_ON THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsea_adele` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RSEA_THETA_LEFT THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let RSEA_EIS_CENTRE = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool)
    c d (v1:rsea_fadele) (v2:rsea_fadele) et x u (gx:rsea_adele^2^2).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom /\
        &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        hecke_character k et /\ has_modulus k et (&0) /\ &1 < x /\
        ring_unit (adele_ring k) u /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2) et x
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 u (ring_0(adele_ring k))
                              (ring_0(adele_ring k)) u) gx) =
            cnj(et u) *
            cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2) et x gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   RSEA_DOMAIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:rsea_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) (u:rsea_adele)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `norm((et:rsea_adele->complex) u) = &1` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `u:rsea_adele` o
      GEN_REWRITE_RULE I [has_modulus]) THEN
    ASM_REWRITE_TAC[RPOW_0] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((et:rsea_adele->complex) u = Cx(&0)) /\ cnj(et u) = inv(et u)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ASM_REWRITE_TAC[COMPLEX_INV_CNJ; COMPLEX_POW_ONE; COMPLEX_DIV_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 u (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k)) u
    :rsea_adele^2^2 IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring)
     (ring_matrix_det (adele_ring k)
       (ring_mat2 u (ring_0(adele_ring k)) (ring_0(adele_ring k)) u
        :rsea_adele^2^2)) =
    idele_norm k u * idele_norm k u`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_MUL; IDELE_NORM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure mi dom)
     (\t:rsea_adele.
        cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2)
                     (ring_mul (adele_ring k) u t) (gx:rsea_adele^2^2) *
        et (ring_mul (adele_ring k) u t) *
        Cx(idele_norm k (ring_mul (adele_ring k) u t) rpow (&2 * x))) =
    measure_integral (restrict_measure mi dom)
     (\t. cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx * et t *
          Cx(idele_norm k t rpow (&2 * x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `mi:rsea_adele measure_space`;
      `principal_ideles (k:A ring)`; `dom:rsea_adele->bool`;
      `u:rsea_adele`;
      `\t:rsea_adele.
          cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2) t
                       (gx:rsea_adele^2^2) *
          et t * Cx(idele_norm k t rpow (&2 * x))`]
     FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATE) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP; COUNTABLE_PRINCIPAL_IDELES] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_RADON_CONTINUOUS_MAP THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RSEA_INTEGRAND_CONTINUOUS THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RSEA_INTEGRAND_INVARIANT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_rs_eis] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL;
               RSEA_IDELE_NORM_DET_MUL] THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure mi dom)
     (\t:rsea_adele.
        cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2) t
          (ring_matrix_mul (adele_ring k)
             (ring_mat2 u (ring_0(adele_ring k)) (ring_0(adele_ring k)) u)
             (gx:rsea_adele^2^2)) *
        et t * Cx(idele_norm k t rpow (&2 * x))) =
    measure_integral (restrict_measure mi dom)
     (\t. (inv(et u) * Cx(inv(idele_norm k u rpow (&2 * x)))) *
          cbd_rs_theta k (cbd_rs_tensor k c d v1 v2)
                       (ring_mul (adele_ring k) u t) gx *
          et (ring_mul (adele_ring k) u t) *
          Cx(idele_norm k (ring_mul (adele_ring k) u t) rpow (&2 * x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RSEA_INTEGRAL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:rsea_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:rsea_adele)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RSEA_HECKE_CHARACTER]) THEN
    ASM_SIMP_TAC[RSEA_THETA_LSCALAR; RING_UNIT_IN_CARRIER; IDELE_NORM_MUL;
                 RPOW_MUL; CX_MUL; CX_INV] THEN
    SUBGOAL_THEN
     `~(Cx(idele_norm (k:A ring) (u:rsea_adele) rpow (&2 * x)) = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~((et:rsea_adele->complex) u = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring) (u:rsea_adele) rpow (&2 * x) =
    idele_norm k u rpow x * idele_norm k u rpow x`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_MUL_2] THEN ASM_SIMP_TAC[RPOW_ADD]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_MUL; CX_MUL; CX_INV] THEN
  SUBGOAL_THEN `~(Cx(idele_norm (k:A ring) (u:rsea_adele) rpow x) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* RS_EIS_CONTINUOUS: the Eisenstein series is continuous on GL2 of the      *)
(* adeles. The factor |det gx|^x is continuous; for the integral, the change *)
(* of the integrand under a right factor w of gx near 1 is at most e times   *)
(* the integrand of the tensor with c / 2 at gx (RSEA_THETA_PERTURB), which  *)
(* is integrable (RSEA_THETA_NORM_INTEGRABLE).                               *)
(* ------------------------------------------------------------------------- *)

let RSEA_CONTINUOUS_DET_NORM_RPOW = prove
 (`!(k:A ring) y.
        number_field k
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (\gy:rsea_adele^2^2.
                Cx(idele_norm k (ring_matrix_det (adele_ring k) gy) rpow y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
  SUBGOAL_THEN
   `(\gy:rsea_adele^2^2.
       idele_norm (k:A ring) (ring_matrix_det (adele_ring k) gy) rpow y) =
    (\s. s rpow y) o
    (\gy. idele_norm k (ring_matrix_det (adele_ring k) gy))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology euclideanreal {s:real | &0 < s}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET; SUBSET; FORALL_IN_IMAGE;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_ELIM_THM] THEN
    X_GEN_TAC `gy:rsea_adele^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP RSEA_GL_DET) THEN SIMP_TAC[];
    REWRITE_TAC[GSYM REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL]]);;

let RSEA_EIS_INTEGRAL_CONTINUOUS = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool)
    c d (v1:rsea_fadele) (v2:rsea_fadele) et x.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom /\
        &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        hecke_character k et /\ has_modulus k et (&0) /\ &1 < x
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (\gx:rsea_adele^2^2.
                measure_integral (restrict_measure mi dom)
                  (\t. cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx *
                       et t * Cx(idele_norm k t rpow (&2 * x))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_NEIGHBOURHOOD THEN
  EXISTS_TAC
   `general_linear_group (adele_ring (k:A ring)):(rsea_adele^2^2)group` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring];
    ALL_TAC] THEN
  REWRITE_TAC(tl(CONJUNCTS GENERAL_LINEAR_GROUP)) THEN
  MAP_EVERY X_GEN_TAC [`gx:rsea_adele^2^2`; `e:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`]
   RSEA_DOMAIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`;
    `c / &2`; `d:rsea_fadele`; `v1:rsea_fadele`; `v2:rsea_fadele`;
    `x:real`; `gx:rsea_adele^2^2`] RSEA_THETA_NORM_INTEGRABLE) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_TAC THEN
  ABBREV_TAC
   `hm = measure_real_integral (restrict_measure mi dom)
          (\t:rsea_adele.
             norm(cbd_rs_theta (k:A ring) (cbd_rs_tensor k (c / &2) d v1 v2)
                               t (gx:rsea_adele^2^2)) *
             idele_norm k t rpow (&2 * x))` THEN
  SUBGOAL_THEN `&0 <= hm` ASSUME_TAC THENL
   [EXPAND_TAC "hm" THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsea_adele` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_SIMP_TAC[IDELE_NORM_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`e:real`; `hm:real`] RSEA_EPS_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`;
    `v2:rsea_fadele`; `e / (hm + &1)`] RSEA_THETA_PERTURB) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:rsea_adele^2^2->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "pt"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:rsea_adele^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(w:rsea_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [USE_THEN "pt" (MP_TAC o SPECL
     [`w:rsea_adele^2^2`; `ring_1(adele_ring (k:A ring))`;
      `gx:rsea_adele^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:rsea_adele^2^2)
      (w:rsea_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`;
    `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`; `v2:rsea_fadele`;
    `et:rsea_adele->complex`; `x:real`;
    `ring_matrix_mul (adele_ring (k:A ring)) (gx:rsea_adele^2^2)
       (w:rsea_adele^2^2)`]
   RSEA_EIS_INTEGRABLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsea_adele measure_space`; `dom:rsea_adele->bool`;
    `c:real`; `d:rsea_fadele`; `v1:rsea_fadele`; `v2:rsea_fadele`;
    `et:rsea_adele->complex`; `x:real`; `gx:rsea_adele^2^2`]
   RSEA_EIS_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (mi:rsea_adele measure_space) dom`;
    `\t:rsea_adele.
        cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2) t
          (ring_matrix_mul (adele_ring k) (gx:rsea_adele^2^2)
             (w:rsea_adele^2^2)) *
        et t * Cx(idele_norm k t rpow (&2 * x))`;
    `\t:rsea_adele.
        cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2) t
                     (gx:rsea_adele^2^2) *
        et t * Cx(idele_norm k t rpow (&2 * x))`]
   MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `e / (hm + &1) * hm` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`restrict_measure (mi:rsea_adele measure_space) dom`;
    `\t:rsea_adele.
       norm(cbd_rs_theta (k:A ring) (cbd_rs_tensor k (c / &2) d v1 v2)
                         t (gx:rsea_adele^2^2)) *
       idele_norm k t rpow (&2 * x)`;
    `e / (hm + &1)`] MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_NORM_LE_REAL_INTEGRAL THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsea_adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:rsea_adele)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING
   `a * b * c - a' * b * c = (a - a') * b * c:complex`] THEN
  ASM_SIMP_TAC[RSEA_INTEGRAND_NORM] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [USE_THEN "pt" (MP_TAC o SPECL
     [`w:rsea_adele^2^2`; `t:rsea_adele`; `gx:rsea_adele^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_SIMP_TAC[IDELE_NORM_POS]]);;

let RSEA_EIS_CONTINUOUS = prove
 (`!(k:A ring) (mi:rsea_adele measure_space) (dom:rsea_adele->bool)
    c d (v1:rsea_fadele) (v2:rsea_fadele) et x.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom /\
        &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        hecke_character k et /\ has_modulus k et (&0) /\ &1 < x
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2) et x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\gx:rsea_adele^2^2.
       Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) gx) rpow x) *
       measure_integral (restrict_measure mi dom)
         (\t. cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx *
              et t * Cx(idele_norm k t rpow (&2 * x)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; cbd_rs_eis] THEN
    SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RSEA_CONTINUOUS_DET_NORM_RPOW];
      MATCH_MP_TAC RSEA_EIS_INTEGRAL_CONTINUOUS THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* PART 3. THE TWELVE STATEMENTS.                                            *)
(* ========================================================================= *)

let RS_PAIR_CHARACTER = prove
 (`!(k:A ring) xc1 xc2.
   number_field k /\ hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
   hecke_character k xc2 /\ has_modulus k xc2 (&1)
   ==> hecke_character k
     (\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool).
     xc1 u * cnj(xc2 u) * Cx(idele_norm k u rpow (-- &2))) /\ has_modulus k
     (\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool).
     xc1 u * cnj(xc2 u) * Cx(idele_norm k u rpow (-- &2))) (&0)`,
  MATCH_ACCEPT_TAC RSEA_PAIR_CHARACTER);;

let RS_TENSOR_STABILIZER = prove
 (`!(k:A ring) c d
  (p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
  (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
   number_field k /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ d IN
     (integral_finite_adeles(ring_of_integers k)) /\
   FST p IN ring_carrier(adele_ring k) /\ SND p IN ring_carrier(adele_ring
     k) /\
   v IN adelic_maximal_compact k /\
   (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\
                  SND(v$i$j) = ring_add
                    (finite_adele_ring(ring_of_integers k)) (if i = j then
                    (ring_1(finite_adele_ring(ring_of_integers k))) else
                    (ring_0(finite_adele_ring(ring_of_integers k))))
                                 (ring_mul
                                   (finite_adele_ring(ring_of_integers k)) d
                                   z))
   ==> cbd_rs_tensor k c d (ring_0(finite_adele_ring(ring_of_integers k)))
     (ring_1(finite_adele_ring(ring_of_integers k))) (ring_add (adele_ring
     k) (ring_mul (adele_ring k) (FST(p)) ((v)$1$1)) (ring_mul (adele_ring
     k) (SND(p)) ((v)$2$1)),ring_add (adele_ring k) (ring_mul (adele_ring k)
     (FST(p)) ((v)$1$2)) (ring_mul (adele_ring k) (SND(p)) ((v)$2$2))) =
       cbd_rs_tensor k c d (ring_0(finite_adele_ring(ring_of_integers k)))
         (ring_1(finite_adele_ring(ring_of_integers k))) p`,
  MATCH_ACCEPT_TAC RSEA_TENSOR_STABILIZER);;

let RS_THETA_SUMMABLE = prove
 (`!(k:A ring) c d v1 v2 t
  (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
   number_field k /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ ring_unit (adele_ring k) t
     /\ gx IN group_carrier(general_linear_group(adele_ring k))
   ==> family_summable ((ring_carrier k CROSS ring_carrier k) DELETE
     (ring_0 k,ring_0 k))
         (\(a1,a2). cbd_rs_tensor k c d v1 v2
            ((ring_mul (adele_ring k) (t) ((ring_add (adele_ring k)
              ((ring_mul (adele_ring k) ((adele_map k (a1))) (gx$1$1)))
              ((ring_mul (adele_ring k) ((adele_map k (a2))) (gx$2$1)))))),
             (ring_mul (adele_ring k) (t) ((ring_add (adele_ring k)
               ((ring_mul (adele_ring k) ((adele_map k (a1))) (gx$1$2)))
               ((ring_mul (adele_ring k) ((adele_map k (a2)))
               (gx$2$2))))))))`,
  MATCH_ACCEPT_TAC RSEA_THETA_SUMMABLE);;

let RS_THETA_BOUND_LARGE = prove
 (`!(k:A ring) c d v1 v2 r.
   number_field k /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ &1 <= r
   ==> ?bd. !t x0 u1 u2
     (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
              ring_unit (adele_ring k) t /\ x0 IN ring_carrier(adele_ring
                k) /\
              ring_unit (adele_ring k) u1 /\ ring_unit (adele_ring k) u2
                /\ v IN adelic_maximal_compact k
              ==> norm(cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t
                (ring_matrix_mul (adele_ring k) ((ring_matrix_mul
                (adele_ring k) ((ring_mat2 (ring_1(adele_ring k)) (x0)
                (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                ((ring_mat2 u1 (ring_0(adele_ring k)) (ring_0(adele_ring k))
                u2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))))
                (v))) <=
                  bd * idele_norm k (t) rpow (--r) *
                  (idele_norm k (u2) rpow (--r) +
                   idele_norm k (u1) rpow (--r) * (&1 + inv(idele_norm k
                     (t) * idele_norm k (u2))))`,
  MATCH_ACCEPT_TAC RSEA_THETA_BOUND_LARGE);;

let RS_EIS_INTEGRABLE = prove
 (`!(k:A ring) mi dom c d v1 v2 et x
  (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
   number_field k /\ haar_measure (unit_group(adele_ring k))
     (idele_topology k) mi /\ fundamental_domain (principal_ideles k)
     (ring_mul (adele_ring k)) mi dom /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ hecke_character k et /\
     has_modulus k et (&0) /\ &1 < x /\ gx IN
     group_carrier(general_linear_group(adele_ring k))
   ==> measure_integrable (restrict_measure mi dom)
         (\t. cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t gx * et t *
              Cx(idele_norm k (t) rpow (&2 * x)))`,
  MATCH_ACCEPT_TAC RSEA_EIS_INTEGRABLE);;

let RS_EIS_LEFT_INVARIANT = prove
 (`!(k:A ring) mi dom c d v1 v2 et x (q:A^2^2)
  (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
   number_field k /\ haar_measure (unit_group(adele_ring k))
     (idele_topology k) mi /\ fundamental_domain (principal_ideles k)
     (ring_mul (adele_ring k)) mi dom /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ hecke_character k et /\
     has_modulus k et (&0) /\ &1 < x /\
   q IN group_carrier(general_linear_group k) /\ gx IN
     group_carrier(general_linear_group(adele_ring k))
   ==> cbd_rs_eis k mi dom ((cbd_rs_tensor k c d v1 v2)) (et) (x)
     ((ring_matrix_mul (adele_ring k) ((ring_matrix_map (adele_map k)
     (q):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
     (gx))) = cbd_rs_eis k mi dom ((cbd_rs_tensor k c d v1 v2)) (et) (x)
     (gx)`,
  MATCH_ACCEPT_TAC RSEA_EIS_LEFT_INVARIANT);;

let RS_EIS_CENTRE = prove
 (`!(k:A ring) mi dom c d v1 v2 et x u
  (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
   number_field k /\ haar_measure (unit_group(adele_ring k))
     (idele_topology k) mi /\ fundamental_domain (principal_ideles k)
     (ring_mul (adele_ring k)) mi dom /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ hecke_character k et /\
     has_modulus k et (&0) /\ &1 < x /\ ring_unit (adele_ring k) u /\ gx IN
     group_carrier(general_linear_group(adele_ring k))
   ==> cbd_rs_eis k mi dom ((cbd_rs_tensor k c d v1 v2)) (et) (x)
     ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u) (ring_0(adele_ring k))
     (ring_0(adele_ring k))
     (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
     (gx))) =
       cnj(et u) * cbd_rs_eis k mi dom ((cbd_rs_tensor k c d v1 v2)) (et)
         (x) (gx)`,
  MATCH_ACCEPT_TAC RSEA_EIS_CENTRE);;

let RS_EIS_CONTINUOUS = prove
 (`!(k:A ring) mi dom c d v1 v2 et x.
   number_field k /\ haar_measure (unit_group(adele_ring k))
     (idele_topology k) mi /\ fundamental_domain (principal_ideles k)
     (ring_mul (adele_ring k)) mi dom /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ hecke_character k et /\
     has_modulus k et (&0) /\ &1 < x
   ==> continuous_map ((general_linear_topology (adele_ring k)
     (adele_topology k)),euclidean)
         (cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2) et x)`,
  MATCH_ACCEPT_TAC RSEA_EIS_CONTINUOUS);;

remove_type_abbrev "rsea_adele";;
remove_type_abbrev "rsea_fadele";;

the_interface := cbd_rs_eisenstein_saved_interface;;
type_invention_error := cbd_rs_eisenstein_saved_tie;;
