(* ========================================================================= *)
(* Twists of modular forms by Dirichlet characters.                          *)
(*                                                                           *)
(* For a sequence c:num->complex and a function f:complex->complex with the  *)
(* q-coefficients a(m) = qcoefficient (&1) f m,                              *)
(*                                                                           *)
(*   modular_twist c f = \z. sum_(m >= 0) c(m) a(m) q^m,   q = nome (&1) z,  *)
(*                                                                           *)
(* the sum being infsum (from 0). For a Dirichlet character c mod r          *)
(* (dirichlet_character r c of 100/dirichlet.ml) and a form f of level n     *)
(* with the character psi this is the twist of f by c, a form of level       *)
(* n r^2 with the character psi c^2. Equations between functions hold on     *)
(* the upper half-plane. "f has a q-series" means that                       *)
(* (\m. a m * nome (&1) z pow m) sums f z on from 0 for b < Im z, as in      *)
(* Multivariate/periodic_holomorphic.ml; for a form on a group that          *)
(* contains sl2_t this holds with b = &0 and the q-coefficients of f         *)
(* (MODULAR_FORMS_QSERIES). Levels n and moduli r are natural numbers, and   *)
(* ~(n = 0), ~(r = 0) are assumed where they are needed. The Gauss sums are  *)
(* those of Sieve/gauss.ml: gauss_sum q c n = sum_(a < q) c(a) e(a n / q)    *)
(* with e(x) = expi x = exp(2 pi i x), and primitive_character q c of        *)
(* Sieve/characters.ml.                                                      *)
(*                                                                           *)
(* Gauss sums as the finite Fourier transform, and characters (general       *)
(* lemmas):                                                                  *)
(*   NOME_CX_EXPI: nome (&1) (Cx x) = expi x.                                *)
(*   GAUSS_SUM_INVERSION: for a sequence c with period q (c(m + q) = c(m)    *)
(*     for all m) the sum over a < q of gauss_sum q c a * e(-a n / q) is     *)
(*     q c(n).                                                               *)
(*   DIRICHLET_CHARACTER_MODULAR_TWIST: for characters psi mod n and c mod   *)
(*     r, \m. psi m * c m * c m is a Dirichlet character mod n r^2.          *)
(*   The other facts on Gauss sums of Dirichlet characters that are used     *)
(*   (the Gauss sum at n e for e coprime to q, and that of the conjugate     *)
(*   character) are in Sieve/gauss.ml; a primitive character has a modulus   *)
(*   q > 0 by Sieve/characters.ml; and the sums over the residues coprime to *)
(*   n are reindexed with a lemma of Modular/congruence_forms.ml.            *)
(*                                                                           *)
(* The twist of a function f with a q-series, for a bounded sequence c:      *)
(*   MODULAR_TWIST_QSERIES, QCOEFFICIENT_MODULAR_TWIST,                      *)
(*   HOLOMORPHIC_ON_MODULAR_TWIST: the q-series of the twist converges where *)
(*     that of f does, the twist is holomorphic there and its                *)
(*     q-coefficients are the c(m) a(m).                                     *)
(*   MODULAR_TWIST_EQ, MODULAR_TWIST_ADD, _CMUL, _LMUL: the twist depends    *)
(*     only on the values of f on the upper half-plane (for all c and f), it *)
(*     is linear in f, and a scalar factor of c can be taken out.            *)
(*   MODULAR_TWIST_TWIST, MODULAR_TWIST_1: the twist by c of the twist by c' *)
(*     is the twist by \m. c m * c' m (as functions), and the twist by the   *)
(*     constant sequence 1 is f.                                             *)
(*   MODULAR_TWIST_TRANSLATES: for c with period r > 0,                      *)
(*       modular_twist c f z =                                               *)
(*       (1 / r) sum_(u < r) gauss_sum r c u * f(z - u / r);                 *)
(*     MODULAR_TWIST_TRANSLATES_GEN: the same sum with the translates by     *)
(*     u e / r is the twist by \m. c(e * m);                                 *)
(*     MODULAR_TWIST_TRANSLATES_PRIMITIVE: for a primitive character c mod r *)
(*     the twist is (gauss_sum r c 1 / r) sum_(u < r) cnj(c u) f(z - u / r). *)
(*                                                                           *)
(* Translations by rational numbers:                                         *)
(*   MODULAR_SLASH_RATIONAL_TRANSLATION: the slash of f by                   *)
(*     ring_mat2 (&r) x (&0) (&r) is r^-k f(z + x / r).                      *)
(*   CONGRUENCE_SUBGROUP_0_RATIONAL_TRANSLATION, _1_: for g in Gamma_0(n     *)
(*     r^2), d = g$2$2 and y == x d^2 (mod r) there is g' in Gamma_0(n),     *)
(*     with the diagonal entries of g mod n r, such that                     *)
(*     ring_mat2 (&r) x (&0) (&r) g = g' ring_mat2 (&r) y (&0) (&r); for g   *)
(*     in Gamma_1(n r^2) and y = x, g' is in Gamma_1(n).                     *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION (and CUSP_),   *)
(*   MODULAR_SLASH_RATIONAL_TRANSLATION_CONGRUENCE_SUBGROUP_0: so            *)
(*     f(z + x / r) is a form on Gamma_1(n r^2) if f is one on Gamma_1(n),   *)
(*     and its slash by g is the translate by y / r of the slash of f by g'. *)
(*                                                                           *)
(* Modularity of the twist:                                                  *)
(*   MODULAR_TWIST_MODULAR_FORMS, MODULAR_TWIST_CUSP_FORMS: the twist by a   *)
(*     sequence with period r > 0 of a form (cusp form) on Gamma_1(n) is a   *)
(*     form (cusp form) on Gamma_1(n r^2).                                   *)
(*   QCOEFFICIENT_MODULAR_FORMS_TWIST, _TWIST_PERIODIC: the q-coefficients   *)
(*     of the twist of a form by a bounded sequence, or by a sequence with   *)
(*     period r > 0, are the c(m) a(m).                                      *)
(*   MODULAR_TWIST_MODULAR_FORMS_CHARACTER, _CUSP_FORMS_CHARACTER: for a     *)
(*     Dirichlet character c mod r and f in modular_forms_character k n psi  *)
(*     the twist is in                                                       *)
(*     modular_forms_character k (n * r EXP 2) (\m. psi m * c m * c m).      *)
(*                                                                           *)
(* Hecke operators (hecke_operator_level of Modular/hecke_level.ml), for f   *)
(* of level n with the character psi and a Dirichlet character c mod r:      *)
(*   HECKE_OPERATOR_LEVEL_MODULAR_TWIST: T_m of level n r^2 applied to the   *)
(*     twist is c(m) times the twist of T_m f, with T_m of level n, for      *)
(*     every m > 0.                                                          *)
(*   HECKE_OPERATOR_LEVEL_MODULAR_TWIST_EIGEN: so if T_m f = lam f then T_m  *)
(*     of the twist is c(m) lam times the twist.                             *)
(*   MODULAR_TWIST_CHI_0_EULER_PRODUCT: for a normalized eigenform f of all  *)
(*     T_m the Dirichlet series of the twist by the principal character      *)
(*     chi_0 r is the limit of the products of the Euler factors             *)
(*     1 / (1 - a(p) / p^s + psi(p) p^(k-1) / p^(2 s)) of f over the primes  *)
(*     p <= i that do not divide r.                                          *)
(*                                                                           *)
(* The L-function (modular_lfunction_level of Modular/lfunction_level.ml),   *)
(* for f on Gamma_1(n) of weight k and c with period r:                      *)
(*   MODULAR_LFUNCTION_LEVEL_TWIST_SUMS, _SUMS_CUSP_FORMS: for Re s > k + 1  *)
(*     (for cusp forms: Re s > k / 2 + 1) the series of the c(m) a(m) / m^s  *)
(*     over m >= 1 sums to the L-function of level n r^2 of the twist.       *)
(*   HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_TWIST, _CUSP_FORMS: it is        *)
(*     holomorphic away from k, and entire for cusp forms.                   *)
(*                                                                           *)
(* The Fricke involution and the functional equation, for f of level n and   *)
(* weight k with the character psi, and a primitive character c mod r with   *)
(* r coprime to n:                                                           *)
(*   FRICKE_INVOLUTION_RATIONAL_TRANSLATION_SLASH: for every function f and  *)
(*     every r > 0, if t r - n x y = 1 then W_(n r^2) of f(z + x / r) is     *)
(*     (W_n (f | g))(z + y / r) for the matrix                               *)
(*     g = ring_mat2 t x (&n * y) (&r) of Gamma_0(n).                        *)
(*   FRICKE_INVOLUTION_RATIONAL_TRANSLATION: so for every r > 0, if          *)
(*     n x y == -1 (mod r) then W_(n r^2) of f(z + x / r) is                 *)
(*     psi(r) (W_n f)(z + y / r).                                            *)
(*   FRICKE_INVOLUTION_MODULAR_TWIST: with                                   *)
(*       w = psi(r) c(n) (gauss_sum r c 1)^2 / r,                            *)
(*     W_(n r^2) (modular_twist c f) =                                       *)
(*     w * modular_twist (\m. cnj(c m)) (W_n f);                             *)
(*     FRICKE_INVOLUTION_MODULAR_TWIST_NORM: norm w = 1.                     *)
(*   MODULAR_LFUNCTION_LEVEL_FRICKE_INVOLUTION_TWIST: so the L-function of   *)
(*     level n r^2 of W_(n r^2) of the twist is w times that of the twist of *)
(*     W_n f by the conjugate character.                                     *)
(*   MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION: with                 *)
(*     Lambda(h,s) = Gamma(s) (sqrt(n r^2) / (2 pi))^s L(h,s) for the        *)
(*     L-functions of level n r^2,                                           *)
(*       Lambda(twist of f by c, k - s) =                                    *)
(*       i^k w Lambda(twist of W_n f by cnj c, s)                            *)
(*     for all s other than 0, -1, -2, ... and k, k + 1, k + 2, ...;         *)
(*     MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION_ALT: the same with  *)
(*     the gamma factors on the other sides, as the entire function          *)
(*     inv o cgamma, for all s other than 0 and k;                           *)
(*     MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION_CUSP_FORMS: for     *)
(*     every s if f is a cusp form.                                          *)
(*   QCOEFFICIENT_FRICKE_INVOLUTION_MODULAR_TWIST: the q-coefficients of     *)
(*     W_(n r^2) of the twist are w cnj(c m) b(m), with the q-coefficients   *)
(*     b(m) of W_n f.                                                        *)
(*   HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_TWIST_NO_POLE,                   *)
(*   MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION_NO_POLE: if r > 1     *)
(*     then the L-function of the twist is entire, also if f is not a cusp   *)
(*     form, and the functional equation in the second form holds for every  *)
(*     s. These are instances of two complements for a form f on             *)
(*     Gamma_1(n) in Modular/lfunction_level.ml: if the constant term of     *)
(*     W_n f vanishes then the L-function of f is entire, and if that of f   *)
(*     vanishes as well then the functional equation holds for every s.      *)
(*                                                                           *)
(* Two further properties:                                                   *)
(*   MODULAR_TWIST_CHI_0_PRIME: for a prime p and a form f on Gamma_1(n) the *)
(*     twist by the principal character chi_0 p is f(z) - (U_p f)(p z),      *)
(*     where U_p is the Hecke operator T_p of level n p.                     *)
(*   REAL_QCOEFFICIENT_MODULAR_TWIST: the twist of a form with real          *)
(*     q-coefficients by a bounded sequence with real values (for example a  *)
(*     quadratic character) has real q-coefficients.                         *)
(*                                                                           *)
(* The Fricke involution of a translate, for every function f and r > 0:     *)
(*   FRICKE_INVOLUTION_RATIONAL_TRANSLATION_FRICKE,                          *)
(*   FRICKE_INVOLUTION_RATIONAL_TRANSLATION_PERIODIC: if t r - n x y = 1,    *)
(*     then W_(n r^2) of f(z + x / r) is the slash of W_n f by               *)
(*     ring_mat2 (&r) (--y) (--(&n * x)) t, taken at z + y / r; and if f has *)
(*     the period 1, it is the slash of W_n f by any matrix of Gamma_0(n)    *)
(*     with the first row (r,-y), taken at z + y / r, where                  *)
(*     n x y == -1 (mod r).                                                  *)
(*                                                                           *)
(* Method. The inversion formula for Gauss sums writes c(m) as a combination *)
(* of the e(-u m / r), and the translate f(z - u / r) has the coefficients   *)
(* a(m) e(-u m / r); this gives the twist as a combination of translates.    *)
(* A translate by x / r is, up to the factor r^k, the slash by               *)
(* h = ring_mat2 (&r) x (&0) (&r), and h g = g' h' for g in Gamma_0(n r^2)   *)
(* with an explicit g' in Gamma_0(n) and h' the matrix of y == x d^2. So the *)
(* conditions at the cusps hold by the general slash                         *)
(* MODULAR_SLASH_MODULAR_FORMS of Modular/subgroup_forms.ml, and the slash   *)
(* of the twist by g is psi(d) times the combination of the translates by    *)
(* u d^2 / r, which is the twist by \m. c(d^2 m) = c(d)^2 c(m). The relation *)
(* with the Hecke operators is a comparison of q-coefficients                *)
(* (QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER), and the statements on the  *)
(* L-function are those of Modular/lfunction_level.ml for the twist as a     *)
(* form of level n r^2. For the Fricke involution, the point                 *)
(* -1 / (n r^2 z) + x / r is the image of -1 / (n (z + y / r)) under the     *)
(* matrix with the rows ((1 + n x y) / r, x), (n y, r) of Gamma_0(n), whose  *)
(* lower right entry is r; for a primitive character the Gauss sums are      *)
(* cnj(c u) gauss_sum r c 1 (GAUSS_SUM_SEPARABLE), the map u |-> y on the    *)
(* residues coprime to r is a bijection, and the constant comes out as w by  *)
(* GAUSS_SUM_NORM and GAUSS_SUM_CNJ of Sieve/gauss.ml. The statements and    *)
(* proofs here follow the standard texts (Miyake, Modular Forms, section     *)
(* 4.3; Iwaniec and Kowalski, Analytic Number Theory, chapter 14).           *)
(* ========================================================================= *)

needs "Modular/hecke_level.ml";;
needs "Modular/lfunction_level.ml";;
needs "Sieve/gauss.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Gauss sums as the finite Fourier transform. With e(x) = expi x =          *)
(* exp(2 pi i x) of Sieve/gauss.ml, which is nome (&1) at a real argument,   *)
(* the sequence of the Gauss sums gauss_sum q c n = sum_(a < q) c(a)         *)
(* e(a n / q) of a sequence c with period q determines c by the inversion    *)
(* formula c(n) = (1 / q) sum_(a < q) gauss_sum q c a * e(-a n / q).         *)
(* ------------------------------------------------------------------------- *)

let NOME_CX_EXPI = prove
 (`!x. nome (&1) (Cx x) = expi x`,
  GEN_TAC THEN REWRITE_TAC[nome; expi; COMPLEX_DIV_1; CX_MUL] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let GAUSS_SUM_INVERSION = prove
 (`!q c n.
        (!m. c(m + q) = c m)
        ==> vsum {a | a < q}
                 (\a. gauss_sum q c a * expi(--(&a * &n / &q))) =
            Cx(&q) * c n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `q = 0` THENL
   [ASM_REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                    COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[gauss_sum] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL
   [`\a b. ((c:num->complex) b * expi(&b * &a / &q)) *
           expi(--(&a * &n / &q))`;
    `{a:num | a < q}`; `{b:num | b < q}`] VSUM_SWAP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM EXPI_ADD] THEN
  SUBGOAL_THEN
   `!a b. &b * &a / &q + --(&a * &n / &q) = (&b - &n) * &a / &q`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[VSUM_EXPI_RESIDUES; INTEGER_CLOSED; INTEGER_QUOTIENT_CONG] THEN
  TRANS_TAC EQ_TRANS
   `vsum {b | b < q}
         (\b. if b = n MOD q then Cx(&q) * (c:num->complex) n else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b == n) (mod q) <=> b = n MOD q` SUBST1_TAC THENL
     [ASM_SIMP_TAC[CONG; MOD_LT]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
    SUBGOAL_THEN `(c:num->complex) b = c n` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`n DIV q`; `n MOD q`] o
        MATCH_MP PERIODIC_OFFSET_MULT) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP];
      REWRITE_TAC[COMPLEX_MUL_SYM]];
    REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[MOD_LT_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Characters: the product psi c^2 of a character psi mod n and the square   *)
(* of a character c mod r is a character mod n r^2. (That there is no        *)
(* primitive character mod 0 is PRIMITIVE_CHARACTER_IMP_NZ of                *)
(* Sieve/characters.ml.)                                                     *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_MODULAR_TWIST = prove
 (`!n r psi c.
        dirichlet_character n psi /\ dirichlet_character r c
        ==> dirichlet_character (n * r EXP 2) (\m. psi m * c m * c m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN
    SUBGOAL_THEN
     `psi(m + n * r EXP 2) = (psi:num->complex) m /\
      c(m + n * r EXP 2) = (c:num->complex) m`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THENL
     [EXISTS_TAC `n:num`; EXISTS_TAC `r:num`] THEN
    ASM_REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `m:num` THEN REWRITE_TAC[COMPLEX_ENTIRE] THEN
    MP_TAC(SPECL [`n:num`; `psi:num->complex`; `m:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    MP_TAC(SPECL [`r:num`; `c:num->complex`; `m:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[EXP_2; COPRIME_RMUL] THEN CONV_TAC TAUT;
    MAP_EVERY X_GEN_TAC [`m:num`; `m':num`] THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th])) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The twist of a function f by a sequence c: the sum of the q-series with   *)
(* the coefficients c(m) a(m), where a(m) = qcoefficient (&1) f m.           *)
(* ------------------------------------------------------------------------- *)

let modular_twist = new_definition
 `modular_twist (c:num->complex) (f:complex->complex) =
        \z. infsum (from 0)
              (\m. c m * qcoefficient (&1) f m * nome (&1) z pow m)`;;

let MODULAR_TWIST = prove
 (`!c f z.
        modular_twist c f z =
        infsum (from 0)
          (\m. c m * qcoefficient (&1) f m * nome (&1) z pow m)`,
  REWRITE_TAC[modular_twist]);;

let MODULAR_TWIST_EQ = prove
 (`!c f f'.
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> modular_twist c f' = modular_twist c f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_twist] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE th]));;

(* ------------------------------------------------------------------------- *)
(* For a bounded sequence c and a function f with a q-series on a            *)
(* half-plane the q-series of the twist converges there; so the twist is     *)
(* holomorphic, and its q-coefficients are the c(m) a(m).                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_QSERIES = prove
 (`!c f a b B.
        (!m. norm(c m) <= B) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\m. (c m * a m) * nome (&1) z pow m) sums
                     modular_twist c f z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[modular_twist; COMPLEX_MUL_ASSOC; SUMS_INFSUM] THEN
  MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\m. B * norm((a:num->complex) m * nome (&1) z pow m)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC SUMMABLE_CMUL THEN
    MATCH_MP_TAC QSERIES_ABSCONV THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `b:real`] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    EXISTS_TAC `0` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

let QCOEFFICIENT_MODULAR_TWIST = prove
 (`!c f a b B.
        (!m. norm(c m) <= B) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !m. qcoefficient (&1) (modular_twist c f) m =
                c m * qcoefficient (&1) f m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f = a /\
    qcoefficient (&1) (modular_twist c f) = \m. c m * a m`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC MODULAR_TWIST_QSERIES THEN EXISTS_TAC `B:real` THEN
  ASM_REWRITE_TAC[]);;

let HOLOMORPHIC_ON_MODULAR_TWIST = prove
 (`!c f a b B.
        (!m. norm(c m) <= B) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> modular_twist c f holomorphic_on {z | b < Im z}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
  MAP_EVERY EXISTS_TAC [`&1`; `\m. (c:num->complex) m * a m`] THEN
  REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC MODULAR_TWIST_QSERIES THEN
  EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist is linear in f, and a scalar factor of c can be taken out.      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_ADD = prove
 (`!c f g a a' b B.
        (!m. norm(c m) <= B) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0)) /\
        (!z. b < Im z ==> ((\m. a' m * nome (&1) z pow m) sums g z) (from 0))
        ==> !z. b < Im z
                ==> modular_twist c (\z. f z + g z) z =
                    modular_twist c f z + modular_twist c g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `g:complex->complex`; `a:num->complex`;
    `a':num->complex`; `b:real`; `b:real`] QCOEFFICIENT_ADD) THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  MP_TAC(ISPECL
   [`&1`; `g:complex->complex`; `a':num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [MODULAR_TWIST] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\m. ((c:num->complex) m * a m) * nome (&1) z pow m +
        (c m * a' m) * nome (&1) z pow m` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`c:num->complex`; `f:complex->complex`; `a:num->complex`;
        `b:real`; `B:real`] MODULAR_TWIST_QSERIES);
      MP_TAC(ISPECL
       [`c:num->complex`; `g:complex->complex`; `a':num->complex`;
        `b:real`; `B:real`] MODULAR_TWIST_QSERIES)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULAR_TWIST_CMUL = prove
 (`!c e f a b B.
        (!m. norm(c m) <= B) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !z. b < Im z
                ==> modular_twist c (\z. e * f z) z =
                    e * modular_twist c f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `e:complex`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_CMUL) THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [MODULAR_TWIST] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\m. e * ((c:num->complex) m * a m) * nome (&1) z pow m` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    MP_TAC(ISPECL
     [`c:num->complex`; `f:complex->complex`; `a:num->complex`;
      `b:real`; `B:real`] MODULAR_TWIST_QSERIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULAR_TWIST_LMUL = prove
 (`!c e f a b B.
        (!m. norm(c m) <= B) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !z. b < Im z
                ==> modular_twist (\m. e * c m) f z =
                    e * modular_twist c f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [MODULAR_TWIST] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\m. e * ((c:num->complex) m * a m) * nome (&1) z pow m` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    MP_TAC(ISPECL
     [`c:num->complex`; `f:complex->complex`; `a:num->complex`;
      `b:real`; `B:real`] MODULAR_TWIST_QSERIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Twisting twice, and the twist by the constant sequence 1.                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_TWIST = prove
 (`!c c' f a b B.
        (!m. norm(c' m) <= B) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> modular_twist c (modular_twist c' f) =
            modular_twist (\m. c m * c' m) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`c':num->complex`; `f:complex->complex`; `a:num->complex`; `b:real`;
    `B:real`] QCOEFFICIENT_MODULAR_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [modular_twist] THEN
  GEN_REWRITE_TAC RAND_CONV [modular_twist] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let MODULAR_TWIST_1 = prove
 (`!f a b.
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !z. b < Im z ==> modular_twist (\m. Cx(&1)) f z = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MODULAR_TWIST; COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist by a sequence c with period r as a combination of translates:   *)
(* modular_twist c f z = (1 / r) sum_(u < r) gauss_sum r c u * f(z - u / r), *)
(* by the inversion formula for the finite Fourier transform; more generally *)
(* the translates by the multiples of e / r give the twist by c(e m).        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_TRANSLATES_GEN = prove
 (`!r c e f a b.
        ~(r = 0) /\ (!m. c(m + r) = c m) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !z. b < Im z
                ==> modular_twist (\m. c(e * m)) f z =
                    inv(Cx(&r)) *
                    vsum {u | u < r}
                         (\u. gauss_sum r c u * f(z - Cx(&(u * e) / &r)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MODULAR_TWIST] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(ISPECL
   [`\u m. gauss_sum r c u *
           ((a:num->complex) m * nome (&1) (Cx(--(&(u * e) / &r))) pow m) *
           nome (&1) z pow m`;
    `\u. gauss_sum r c u * (f:complex->complex)(z - Cx(&(u * e) / &r))`;
    `from 0`; `{u:num | u < r}`] SERIES_VSUM_FINITE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    REWRITE_TAC[complex_sub; GSYM CX_NEG] THEN
    MP_TAC(ISPECL
     [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`;
      `--(&(u * e) / &r)`] QSERIES_TRANSLATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(Cx(&r))` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u. nome (&1) (Cx(--(&(u * e) / &r))) pow m =
        expi(--(&u * &(e * m) / &r))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[NOME_CX_EXPI; GSYM EXPI_NUM_MUL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. gauss_sum r c u *
        ((a:num->complex) m * expi(--(&u * &(e * m) / &r))) *
        nome (&1) z pow m =
        (gauss_sum r c u * expi(--(&u * &(e * m) / &r))) *
        a m * nome (&1) z pow m`
   (fun th -> REWRITE_TAC[th])
  THENL [GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[GAUSS_SUM_INVERSION] THEN
  SUBGOAL_THEN `~(Cx(&r) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let MODULAR_TWIST_TRANSLATES = prove
 (`!r c f a b.
        ~(r = 0) /\ (!m. c(m + r) = c m) /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !z. b < Im z
                ==> modular_twist c f z =
                    inv(Cx(&r)) *
                    vsum {u | u < r}
                         (\u. gauss_sum r c u * f(z - Cx(&u / &r)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:num`; `c:num->complex`; `1`; `f:complex->complex`; `a:num->complex`;
    `b:real`] MODULAR_TWIST_TRANSLATES_GEN) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MODULAR_TWIST_TRANSLATES_PRIMITIVE = prove
 (`!r c f a b.
        primitive_character r c /\
        (!z. b < Im z ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> !z. b < Im z
                ==> modular_twist c f z =
                    gauss_sum r c 1 / Cx(&r) *
                    vsum {u | u < r} (\u. cnj(c u) * f(z - Cx(&u / &r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MP_TAC(ISPECL
   [`r:num`; `c:num->complex`; `f:complex->complex`; `a:num->complex`;
    `b:real`] MODULAR_TWIST_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC];
    DISCH_THEN(MP_TAC o SPEC `z:complex`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!u. gauss_sum r c u = cnj(c u) * gauss_sum r c 1`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC GAUSS_SUM_SEPARABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `(x * g) * y:complex = g * x * y`] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Translations by rational numbers x / r. The translate of f is r^k times   *)
(* the slash of f by h = ring_mat2 (&r) x (&0) (&r). For g in Gamma_0(n r^2) *)
(* and y == x d^2 (mod r), d = g$2$2, there is g' in Gamma_0(n) with         *)
(* h g = g' h', h' = ring_mat2 (&r) y (&0) (&r), and with the same diagonal  *)
(* entries as g mod n r; for g in Gamma_1(n r^2) one can take y = x, and g'  *)
(* is in Gamma_1(n).                                                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_RATIONAL_TRANSLATION = prove
 (`!k r x f z.
        ~(r = 0)
        ==> modular_slash k (ring_mat2 (&r) x (&0) (&r)) f z =
            f(z + Cx(real_of_int x / &r)) / complex_zpow (Cx(&r)) k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(&r) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let CONGRUENCE_SUBGROUP_0_RATIONAL_TRANSLATION = prove
 (`!n r g x y.
        g IN congruence_subgroup_0 (n * r EXP 2) /\
        (y == x * g$2$2 pow 2) (mod &r)
        ==> ?g'. g' IN congruence_subgroup_0 n /\
                 (g'$1$1 == g$1$1) (mod &(n * r)) /\
                 (g'$2$2 == g$2$2) (mod &(n * r)) /\
                 ring_matrix_mul integer_ring
                   (ring_mat2 (&r) x (&0) (&r)) g =
                 ring_matrix_mul integer_ring
                   g' (ring_mat2 (&r) y (&0) (&r))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `e:int`; `x:int`; `y:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides]))
     (X_CHOOSE_TAC `s:int` o REWRITE_RULE[int_congruent])) THEN
  EXISTS_TAC
   `ring_mat2 (a + x * &n * &r * t)
              (b - x * e * b * &n * &r * t - a * s -
               x pow 2 * &n * t * e pow 2 - x * &n * &r * t * s)
              ((&n * &r pow 2) * t)
              (e - &n * &r * t * y):int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INT_RING;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING]);;

let CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION = prove
 (`!n r g x.
        g IN congruence_subgroup_1 (n * r EXP 2)
        ==> ?g'. g' IN congruence_subgroup_1 n /\
                 ring_matrix_mul integer_ring
                   (ring_mat2 (&r) x (&0) (&r)) g =
                 ring_matrix_mul integer_ring
                   g' (ring_mat2 (&r) x (&0) (&r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `r:num`; `g:int^2^2`; `x:int`; `x:int`]
    CONGRUENCE_SUBGROUP_0_RATIONAL_TRANSLATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `((g:int^2^2)$2$2 == &1) (mod &(n * r EXP 2))` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; INT_POW_2] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g':int^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `((g':int^2^2)$2$2 == (g:int^2^2)$2$2) (mod &(n * r))` THEN
    UNDISCH_TAC `((g:int^2^2)$2$2 == &1) (mod &(n * r EXP 2))` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; INT_POW_2] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Hence the translates z |-> f(z + x / r) of a form on Gamma_1(n) are forms *)
(* on Gamma_1(n r^2), and the slash of a translate by g in Gamma_0(n r^2) is *)
(* a translate of the slash of f by g'.                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION = prove
 (`!k n r x f.
        ~(r = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> (\z. f(z + Cx(real_of_int x / &r))) IN
            modular_forms k (congruence_subgroup_1 (n * r EXP 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`;
    `congruence_subgroup_1 (n * r EXP 2)`;
    `ring_mat2 (&r) x (&0) (&r):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_MODULAR_FORMS) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_OF_NUM_MUL;
                    INT_OF_NUM_LT; LT_NZ; MULT_EQ_0] THEN
    MESON_TAC[CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `complex_zpow (Cx(&r)) k` o
    MATCH_MP MODULAR_FORMS_CMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[MODULAR_SLASH_RATIONAL_TRANSLATION] THEN
  MATCH_MP_TAC COMPLEX_DIV_LMUL THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION = prove
 (`!k n r x f.
        ~(r = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> (\z. f(z + Cx(real_of_int x / &r))) IN
            cusp_forms k (congruence_subgroup_1 (n * r EXP 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`;
    `congruence_subgroup_1 (n * r EXP 2)`;
    `ring_mat2 (&r) x (&0) (&r):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_OF_NUM_MUL;
                    INT_OF_NUM_LT; LT_NZ; MULT_EQ_0] THEN
    MESON_TAC[CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `complex_zpow (Cx(&r)) k` o
    MATCH_MP CUSP_FORMS_CMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[MODULAR_SLASH_RATIONAL_TRANSLATION] THEN
  MATCH_MP_TAC COMPLEX_DIV_LMUL THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]);;

let MODULAR_SLASH_RATIONAL_TRANSLATION_CONGRUENCE_SUBGROUP_0 = prove
 (`!n r g x y.
        ~(r = 0) /\ g IN congruence_subgroup_0 (n * r EXP 2) /\
        (y == x * g$2$2 pow 2) (mod &r)
        ==> ?g'. g' IN congruence_subgroup_0 n /\
                 (g'$2$2 == g$2$2) (mod &(n * r)) /\
                 !k f z. z IN upper_halfplane
                         ==> modular_slash k g
                               (\z. f(z + Cx(real_of_int x / &r))) z =
                             modular_slash k g' f
                               (z + Cx(real_of_int y / &r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `r:num`; `g:int^2^2`; `x:int`; `y:int`]
    CONGRUENCE_SUBGROUP_0_RATIONAL_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g':int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (g:int^2^2) = &1 /\
    ring_matrix_det integer_ring (g':int^2^2) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 < ring_matrix_det integer_ring (ring_mat2 (&r) x (&0) (&r))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO;
                    INT_OF_NUM_MUL; INT_OF_NUM_LT; LT_NZ; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(complex_zpow (Cx(&r)) k = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(z + Cx(real_of_int x / &r))) =
    (\z. complex_zpow (Cx(&r)) k *
         modular_slash k (ring_mat2 (&r) x (&0) (&r)) f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:complex` THEN
    ASM_SIMP_TAC[MODULAR_SLASH_RATIONAL_TRANSLATION; COMPLEX_DIV_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN
  MP_TAC(ISPECL
   [`k:int`; `ring_mat2 (&r) x (&0) (&r):int^2^2`; `g:int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  MP_TAC(ISPECL
   [`k:int`; `g':int^2^2`; `ring_mat2 (&r) y (&0) (&r):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULAR_SLASH_RATIONAL_TRANSLATION; COMPLEX_DIV_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The twist by a sequence with period r of a form on Gamma_1(n) is a form   *)
(* on Gamma_1(n r^2).                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_MODULAR_FORMS = prove
 (`!k n r c f.
        ~(r = 0) /\ (!m. c(m + r) = c m) /\
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> modular_twist c f IN
            modular_forms k (congruence_subgroup_1 (n * r EXP 2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_EQ THEN
  EXISTS_TAC
   `\z. inv(Cx(&r)) *
        vsum {u | u < r}
             (\u. gauss_sum r c u *
                  (f:complex->complex)(z - Cx(&u / &r)))` THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC `u:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
    MP_TAC(ISPECL
     [`k:int`; `n:num`; `r:num`; `-- &u:int`; `f:complex->complex`]
     MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION) THEN
    ASM_REWRITE_TAC[int_neg_th; int_of_num_th; real_div; REAL_MUL_LNEG;
                    CX_NEG; GSYM complex_sub];
    MP_TAC(ISPECL
     [`r:num`; `c:num->complex`; `f:complex->complex`;
      `qcoefficient (&1) f`; `&0`] MODULAR_TWIST_TRANSLATES) THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]]);;

let MODULAR_TWIST_CUSP_FORMS = prove
 (`!k n r c f.
        ~(r = 0) /\ (!m. c(m + r) = c m) /\
        f IN cusp_forms k (congruence_subgroup_1 n)
        ==> modular_twist c f IN
            cusp_forms k (congruence_subgroup_1 (n * r EXP 2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_EQ THEN
  EXISTS_TAC
   `\z. inv(Cx(&r)) *
        vsum {u | u < r}
             (\u. gauss_sum r c u *
                  (f:complex->complex)(z - Cx(&u / &r)))` THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC `u:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_CMUL THEN
    MP_TAC(ISPECL
     [`k:int`; `n:num`; `r:num`; `-- &u:int`; `f:complex->complex`]
     CUSP_FORMS_CONGRUENCE_SUBGROUP_1_RATIONAL_TRANSLATION) THEN
    ASM_REWRITE_TAC[int_neg_th; int_of_num_th; real_div; REAL_MUL_LNEG;
                    CX_NEG; GSYM complex_sub];
    MP_TAC(ISPECL
     [`r:num`; `c:num->complex`; `f:complex->complex`;
      `qcoefficient (&1) f`; `&0`] MODULAR_TWIST_TRANSLATES) THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS]]);;

let QCOEFFICIENT_MODULAR_FORMS_TWIST = prove
 (`!k G c f B m.
        sl2_t IN G /\ f IN modular_forms k G /\ (!m. norm(c m) <= B)
        ==> qcoefficient (&1) (modular_twist c f) m =
            c m * qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`c:num->complex`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`;
    `B:real`] QCOEFFICIENT_MODULAR_TWIST) THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let QCOEFFICIENT_MODULAR_FORMS_TWIST_PERIODIC = prove
 (`!k G r c f m.
        sl2_t IN G /\ f IN modular_forms k G /\
        ~(r = 0) /\ (!m. c(m + r) = c m)
        ==> qcoefficient (&1) (modular_twist c f) m =
            c m * qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_TWIST THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `G:int^2^2->bool`;
    `sum(1..r) (\j. norm((c:num->complex) j)) + norm(c 0)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j = 0` THENL
   [ASM_REWRITE_TAC[REAL_LE_ADDL] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC(REAL_ARITH `x <= s /\ &0 <= y ==> x <= s + y`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(ISPECL [`c:num->complex`; `r:num`] PERIODIC_NORM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The twist by a Dirichlet character c mod r of a form of level n with the  *)
(* character psi is a form of level n r^2 with the character psi c^2.        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_MODULAR_FORMS_CHARACTER = prove
 (`!k n r psi c f.
        ~(n = 0) /\ ~(r = 0) /\
        dirichlet_character n psi /\ dirichlet_character r c /\
        f IN modular_forms_character k n psi
        ==> modular_twist c f IN
            modular_forms_character k (n * r EXP 2)
              (\m. psi m * c m * c m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN `!m. (c:num->complex)(m + r) = c m` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &0 < Im z
        ==> ((\m. qcoefficient (&1) f m * nome (&1) z pow m) sums f z)
            (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n * r EXP 2`; `g:int^2^2`]
    CONGRUENCE_SUBGROUP_0_RESIDUE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `d = num_of_int((g:int^2^2)$2$2 rem &(n * r EXP 2))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k g
      (\z. inv(Cx(&r)) *
           vsum {u | u < r}
                (\u. gauss_sum r c u * (f:complex->complex)(z - Cx(&u / &r))))
      z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_TWIST_TRANSLATES THEN
    EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL] THEN
  SIMP_TAC[MODULAR_SLASH_VSUM; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL] THEN
  SUBGOAL_THEN
   `!u. modular_slash k g (\z. f(z - Cx(&u / &r))) z =
        psi d * f(z - Cx(&(u * d EXP 2) / &r))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `u:num` THEN
    MP_TAC(SPECL
     [`n:num`; `r:num`; `g:int^2^2`; `-- &u:int`; `-- &(u * d EXP 2):int`]
     MODULAR_SLASH_RATIONAL_TRANSLATION_CONGRUENCE_SUBGROUP_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((g:int^2^2)$2$2 == &d) (mod &(n * r EXP 2))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; INT_POW_2] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`k:int`; `f:complex->complex`; `z:complex`]) THEN
    ASM_REWRITE_TAC[int_neg_th; int_of_num_th; real_div; REAL_MUL_LNEG;
                    CX_NEG; GSYM complex_sub] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CHARACTER_SLASH THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_SUB; IM_CX; REAL_SUB_RZERO] THEN
    UNDISCH_TAC `((g':int^2^2)$2$2 == (g:int^2^2)$2$2) (mod &(n * r))` THEN
    UNDISCH_TAC `((g:int^2^2)$2$2 == &d) (mod &(n * r EXP 2))` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; INT_POW_2] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `psi(d:num) * modular_twist (\m. c(d EXP 2 * m)) f z` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:num`; `c:num->complex`; `d EXP 2`; `f:complex->complex`;
      `qcoefficient (&1) f`; `&0`] MODULAR_TWIST_TRANSLATES_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC
   [MATCH_MP DIRICHLET_CHARACTER_MUL (ASSUME `dirichlet_character r c`);
    MATCH_MP DIRICHLET_CHARACTER_POW (ASSUME `dirichlet_character r c`)] THEN
  MP_TAC(ISPECL
   [`c:num->complex`; `(c:num->complex) d pow 2`; `f:complex->complex`;
    `qcoefficient (&1) f`; `&0`; `&1`] MODULAR_TWIST_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

let MODULAR_TWIST_CUSP_FORMS_CHARACTER = prove
 (`!k n r psi c f.
        ~(n = 0) /\ ~(r = 0) /\
        dirichlet_character n psi /\ dirichlet_character r c /\
        f IN cusp_forms_character k n psi
        ==> modular_twist c f IN
            cusp_forms_character k (n * r EXP 2)
              (\m. psi m * c m * c m)`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_TWIST_CUSP_FORMS THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC]]);;

(* ------------------------------------------------------------------------- *)
(* Twists and Hecke operators. For a form f of level n with the character    *)
(* psi and a character c mod r, T_m of level n r^2 applied to the twist is   *)
(* c(m) times the twist of T_m f, with T_m of level n: the coefficients of   *)
(* index l of both sides are the sums over the common divisors d of m and l  *)
(* of psi(d) d^(k-1) c(m) c(l) a(m l / d^2) (for l > 0 this is also an       *)
(* instance of GENERAL_HECKE_COEFFICIENT_TWIST of                            *)
(* Multivariate/hecke_sequences.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MODULAR_TWIST = prove
 (`!n r m k psi c f z.
        ~(n = 0) /\ ~(r = 0) /\ ~(m = 0) /\
        dirichlet_character n psi /\ dirichlet_character r c /\
        f IN modular_forms_character k n psi /\ z IN upper_halfplane
        ==> hecke_operator_level (n * r EXP 2) m k (modular_twist c f) z =
            c m * modular_twist c (hecke_operator_level n m k f) z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `chi = \j. (psi:num->complex) j * c j * c j` THEN
  SUBGOAL_THEN `dirichlet_character (n * r EXP 2) chi` ASSUME_TAC THENL
   [EXPAND_TAC "chi" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_MODULAR_TWIST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_twist c f IN modular_forms_character k (n * r EXP 2) chi`
  ASSUME_TAC THENL
   [EXPAND_TAC "chi" THEN
    MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_operator_level n m k f IN modular_forms_character k n psi`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. norm((c:num->complex) j) <= &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. (c:num->complex)(j + r) = c j` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_twist c (hecke_operator_level n m k f) IN
    modular_forms k (congruence_subgroup_1 (n * r EXP 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 (n * r EXP 2)`;
    `hecke_operator_level (n * r EXP 2) m k (modular_twist c f)`;
    `\z. (c:num->complex) m *
         modular_twist c (hecke_operator_level n m k f) z`]
   MODULAR_FORMS_EQ_QCOEFFICIENT) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS THEN
    EXISTS_TAC `chi:num->complex` THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 (n * r EXP 2)`; `(c:num->complex) m`;
    `modular_twist c (hecke_operator_level n m k f)`; `l:num`]
   QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `c:num->complex`;
    `hecke_operator_level n m k f`; `&1`; `l:num`]
   QCOEFFICIENT_MODULAR_FORMS_TWIST) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`n * r EXP 2`; `m:num`; `k:int`; `chi:num->complex`; `modular_twist c f`]
   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `psi:num->complex`; `f:complex->complex`]
   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[general_hecke_coefficient] THEN
  SUBGOAL_THEN
   `!j. qcoefficient (&1) (modular_twist c f) j =
        c j * qcoefficient (&1) f j`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_TWIST THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`; `&1`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN EXPAND_TAC "chi" THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(c:num->complex) m = c d * c(m DIV d) /\ c l = c d * c(l DIV d)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL
      (ASSUME `dirichlet_character r c`))] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL
    (ASSUME `dirichlet_character r c`)] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* So the twist of an eigenfunction of T_m of level n is an eigenfunction of *)
(* T_m of level n r^2, with c(m) times the eigenvalue.                       *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MODULAR_TWIST_EIGEN = prove
 (`!n r m k psi c f lam.
        ~(n = 0) /\ ~(r = 0) /\ ~(m = 0) /\
        dirichlet_character n psi /\ dirichlet_character r c /\
        f IN modular_forms_character k n psi /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n m k f z = lam * f z)
        ==> !z. z IN upper_halfplane
                ==> hecke_operator_level (n * r EXP 2) m k
                      (modular_twist c f) z =
                    (c m * lam) * modular_twist c f z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_TWIST] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`c:num->complex`; `\z. lam * (f:complex->complex) z`;
    `hecke_operator_level n m k f`] MODULAR_TWIST_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`c:num->complex`; `lam:complex`; `f:complex->complex`;
    `qcoefficient (&1) f`; `&0`; `&1`] MODULAR_TWIST_CMUL) THEN
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE];
      MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
      REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
      ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twist by the principal character mod r of a normalized eigenform      *)
(* removes the Euler factors at the primes dividing r.                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_CHI_0_EULER_PRODUCT = prove
 (`!n r k psi f lam s.
        ~(n = 0) /\ ~(r = 0) /\ dirichlet_character n psi /\
        f IN modular_forms_character k n psi /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z) /\
        real_summable (from 1)
          (\m. norm(qcoefficient (&1) f m / Cx(&m) cpow s))
        ==> ((\i. cproduct {p | prime p /\ p <= i /\ coprime(p,r)}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             (psi p * complex_zpow (Cx(&p)) (k - &1)) /
                             Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1)
                   (\m. qcoefficient (&1) (modular_twist (chi_0 r) f) m /
                        Cx(&m) cpow s))
            sequentially`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPEC `r:num` (GEN_ALL DIRICHLET_CHARACTER_CHI_0)) THEN
  ABBREV_TAC `chi = \j. (psi:num->complex) j * chi_0 r j * chi_0 r j` THEN
  SUBGOAL_THEN
   `!j. qcoefficient (&1) (modular_twist (chi_0 r) f) j =
        chi_0 r j * qcoefficient (&1) f j`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_TWIST THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`; `&1`] THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS;
                  DIRICHLET_CHARACTER_NORM_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n * r EXP 2`; `k:int`; `chi:num->complex`;
    `modular_twist (chi_0 r) f`; `\m. chi_0 r m * (lam:num->complex) m`;
    `s:complex`] HECKE_EIGENFORM_LEVEL_EULER_PRODUCT) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "chi" THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_MODULAR_TWIST THEN
      ASM_REWRITE_TAC[ETA_AX];
      EXPAND_TAC "chi" THEN
      MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS_CHARACTER THEN
      ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[chi_0; COPRIME_1; COMPLEX_MUL_LID];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL
       [`n:num`; `r:num`; `m:num`; `k:int`; `psi:num->complex`; `chi_0 r`;
        `f:complex->complex`; `(lam:num->complex) m`]
       HECKE_OPERATOR_LEVEL_MODULAR_TWIST_EIGEN) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        REAL_SUMMABLE_COMPARISON)) THEN
      EXISTS_TAC `0` THEN X_GEN_TAC `m:num` THEN REPEAT DISCH_TAC THEN
      REWRITE_TAC[REAL_ABS_NORM; complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN
  TRANS_TAC EQ_TRANS
   `cproduct {p | prime p /\ p <= i /\ coprime(p,r)}
      (\p. inv(Cx(&1) -
               (chi_0 r p * qcoefficient (&1) f p) / Cx(&p) cpow s +
               (chi p * complex_zpow (Cx(&p)) (k - &1)) /
               Cx(&p) cpow (Cx(&2) * s)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `p:num` THEN EXPAND_TAC "chi" THEN REWRITE_TAC[chi_0] THEN
    ASM_CASES_TAC `coprime(p:num,r)` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC TAUT;
      REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_ADD_RID; COMPLEX_INV_1]];
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN EXPAND_TAC "chi" THEN
    ASM_REWRITE_TAC[chi_0; COMPLEX_MUL_LID; COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The L-function of a twist, of level n r^2: it is the continuation of the  *)
(* Dirichlet series of the c(m) a(m), holomorphic away from s = k, and       *)
(* entire for cusp forms.                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_TWIST_SUMS = prove
 (`!n r k c f s.
        ~(n = 0) /\ ~(r = 0) /\ (!m. c(m + r) = c m) /\
        f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        &k + &1 < Re s
        ==> ((\m. c m * qcoefficient (&1) f m / Cx(&m) cpow s) sums
             modular_lfunction_level (n * r EXP 2) k (modular_twist c f) s)
            (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n * r EXP 2`; `k:num`; `modular_twist c f`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_SUMS) THEN
  ASM_SIMP_TAC[MODULAR_TWIST_MODULAR_FORMS; MULT_EQ_0; EXP_EQ_0;
               ARITH_EQ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_TWIST_PERIODIC THEN
  MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`; `r:num`] THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

let MODULAR_LFUNCTION_LEVEL_TWIST_SUMS_CUSP_FORMS = prove
 (`!n r k c f s.
        ~(n = 0) /\ ~(r = 0) /\ (!m. c(m + r) = c m) /\
        f IN cusp_forms (&k) (congruence_subgroup_1 n) /\
        &k / &2 + &1 < Re s
        ==> ((\m. c m * qcoefficient (&1) f m / Cx(&m) cpow s) sums
             modular_lfunction_level (n * r EXP 2) k (modular_twist c f) s)
            (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n * r EXP 2`; `k:num`; `modular_twist c f`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_SUMS_CUSP_FORMS) THEN
  ASM_SIMP_TAC[MODULAR_TWIST_CUSP_FORMS; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_TWIST_PERIODIC THEN
  MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`; `r:num`] THEN
  ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; CUSP_FORMS_IMP_MODULAR_FORMS]);;

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_TWIST = prove
 (`!n r k c f t.
        ~(n = 0) /\ ~(r = 0) /\ (!m. c(m + r) = c m) /\
        f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        ~(Cx(&k) IN t)
        ==> modular_lfunction_level (n * r EXP 2) k (modular_twist c f)
            holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL THEN
  ASM_SIMP_TAC[MODULAR_TWIST_MODULAR_FORMS; MULT_EQ_0; EXP_EQ_0; ARITH_EQ]);;

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_TWIST_CUSP_FORMS = prove
 (`!n r k c f t.
        ~(n = 0) /\ ~(r = 0) /\ (!m. c(m + r) = c m) /\
        f IN cusp_forms (&k) (congruence_subgroup_1 n)
        ==> modular_lfunction_level (n * r EXP 2) k (modular_twist c f)
            holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_CUSP_FORMS THEN
  ASM_SIMP_TAC[MODULAR_TWIST_CUSP_FORMS; MULT_EQ_0; EXP_EQ_0; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution of a translate. Let t r - n x y = 1, so that        *)
(* g = ring_mat2 t x (&n * y) (&r) is in Gamma_0(n) with the lower right     *)
(* entry r. Then W_(n r^2) of the translate of f by x / r is the translate   *)
(* by y / r of W_n of the slash of f by g, for every function f: the point   *)
(* -1 / (n r^2 z) + x / r is the image of -1 / (n (z + y / r)) under g, and  *)
(* the automorphy factor of g there is r z / (z + y / r). For a form f of    *)
(* level n with the character psi, and n x y == -1 (mod r), this is psi(r)   *)
(* times the translate of W_n f by y / r.                                    *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_RATIONAL_TRANSLATION_SLASH = prove
 (`!n r k f t x y z.
        ~(n = 0) /\ ~(r = 0) /\ t * &r - &n * x * y = &1 /\
        z IN upper_halfplane
        ==> fricke_involution (n * r EXP 2) k
              (\z. f(z + Cx(real_of_int x / &r))) z =
            fricke_involution n k
              (modular_slash k (ring_mat2 t x (&n * y) (&r)) f)
              (z + Cx(real_of_int y / &r))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = z + Cx(real_of_int y / &r)` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(z = Cx(&0)) /\ ~(w = Cx(&0)) /\ ~(Cx(&n) = Cx(&0)) /\
    ~(Cx(&r) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UPPER_HALFPLANE_NONZERO; CX_INJ; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(real_of_int t) * Cx(&r) =
    Cx(&n) * Cx(real_of_int x) * Cx(real_of_int y) + Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int` o
      check (is_eq o concl)) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FRICKE_INVOLUTION; modular_slash; FRACTIONAL_LINEAR_MAT2;
              AUTOMORPHY_FACTOR_MAT2; int_mul_th; int_of_num_th; CX_MUL] THEN
  SUBGOAL_THEN
   `(Cx(&n) * Cx(real_of_int y)) * --inv(Cx(&n) * w) + Cx(&r) =
    Cx(&r) * z / w`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(w = Cx(&0))`; `~(Cx(&n) = Cx(&0))`; `~(Cx(&r) = Cx(&0))`] THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(real_of_int t) * --inv(Cx(&n) * w) + Cx(real_of_int x)) /
    (Cx(&r) * z / w) =
    --inv(Cx(&(n * r EXP 2)) * z) + Cx(real_of_int x / &r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; CX_MUL; CX_POW;
                CX_DIV] THEN
    MAP_EVERY UNDISCH_TAC
     [`Cx(real_of_int t) * Cx(&r) =
       Cx(&n) * Cx(real_of_int x) * Cx(real_of_int y) + Cx(&1)`;
      `~(z = Cx(&0))`; `~(w = Cx(&0))`; `~(Cx(&n) = Cx(&0))`;
      `~(Cx(&r) = Cx(&0))`] THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(sqrt(&(n * r EXP 2))) * z = (Cx(sqrt(&n)) * w) * (Cx(&r) * z / w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; SQRT_MUL] THEN
    SIMP_TAC[POW_2_SQRT; REAL_POS; CX_MUL] THEN
    UNDISCH_TAC `~(w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `p = Cx(sqrt(&n)) * w` THEN
  ABBREV_TAC `q = Cx(&r) * z / w` THEN
  REWRITE_TAC[COMPLEX_ZPOW_MUL; COMPLEX_ZPOW_NEG; complex_div;
              COMPLEX_INV_MUL; COMPLEX_MUL_AC]);;

let FRICKE_INVOLUTION_RATIONAL_TRANSLATION = prove
 (`!n r k psi f x y z.
        ~(n = 0) /\ ~(r = 0) /\ dirichlet_character n psi /\
        f IN modular_forms_character k n psi /\
        (&n * x * y == -- &1) (mod &r) /\ z IN upper_halfplane
        ==> fricke_involution (n * r EXP 2) k
              (\z. f(z + Cx(real_of_int x / &r))) z =
            psi r * fricke_involution n k f (z + Cx(real_of_int y / &r))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `t:int` o GEN_REWRITE_RULE I [int_congruent]) THEN
  MP_TAC(ISPECL
   [`n:num`; `r:num`; `k:int`; `f:complex->complex`; `t:int`; `x:int`;
    `y:int`; `z:complex`] FRICKE_INVOLUTION_RATIONAL_TRANSLATION_SLASH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `fricke_involution n k (\z. psi(r:num) * (f:complex->complex) z)
      (z + Cx(real_of_int y / &r))` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FRICKE_INVOLUTION_CMUL]] THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_CHARACTER_SLASH THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                  INT_CONG_REFL] THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC INTEGER_RULE] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution of a twist by a primitive character c mod r, for r  *)
(* coprime to the level n of f:                                              *)
(*   W_(n r^2) (twist of f by c) = w * (twist of W_n f by cnj c),            *)
(*   w = psi(r) c(n) gauss_sum r c 1 pow 2 / r,                              *)
(* a number of norm 1.                                                       *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_MODULAR_TWIST = prove
 (`!n r k psi c f z.
        ~(n = 0) /\ coprime(r,n) /\ dirichlet_character n psi /\
        primitive_character r c /\ f IN modular_forms_character k n psi /\
        z IN upper_halfplane
        ==> fricke_involution (n * r EXP 2) k (modular_twist c f) z =
            (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
            modular_twist (\m. cnj(c m)) (fricke_involution n k f) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_CNJ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  ABBREV_TAC `g = fricke_involution n k f` THEN
  SUBGOAL_THEN `g IN modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN modular_forms k (congruence_subgroup_1 n)
        ==> !z. &0 < Im z
                ==> ((\m. qcoefficient (&1) h m * nome (&1) z pow m) sums h z)
                    (from 0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:num`; `\m. cnj((c:num->complex) m)`; `g:complex->complex`;
    `qcoefficient (&1) g`; `&0`] MODULAR_TWIST_TRANSLATES_PRIMITIVE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[CNJ_CNJ] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `fricke_involution (n * r EXP 2) k
      (\z. gauss_sum r c 1 / Cx(&r) *
           vsum {u | u < r}
                (\u. cnj(c u) * (f:complex->complex)(z - Cx(&u / &r)))) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ; IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_TWIST_TRANSLATES_PRIMITIVE THEN
    EXISTS_TAC `qcoefficient (&1) f` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FRICKE_INVOLUTION_CMUL] THEN
  SIMP_TAC[FRICKE_INVOLUTION_VSUM; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[FRICKE_INVOLUTION_CMUL] THEN
  SUBGOAL_THEN `?e. (n * e + 1 == 0) (mod r)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `r - 1`; `r:num`] CONG_SOLVE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SUBGOAL_THEN `?p. r = p + 1` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `r - 1` THEN ASM_ARITH_TAC;
      REWRITE_TAC[ADD_SUB] THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(e:num,r)` ASSUME_TAC THENL
   [UNDISCH_TAC `(n * e + 1 == 0) (mod r)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum {u | u < r}
         (\u. cnj(c u) *
              fricke_involution (n * r EXP 2) k
                (\z. (f:complex->complex)(z - Cx(&u / &r))) z) =
    (cnj(c e) * psi r) *
    vsum {v | v < r} (\v. c v * (g:complex->complex)(z - Cx(&v / &r)))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    TRANS_TAC EQ_TRANS
     `vsum {u | u < r /\ coprime(u,r)}
           (\u. cnj(c u) *
                fricke_involution (n * r EXP 2) k
                  (\z. (f:complex->complex)(z - Cx(&u / &r))) z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `u:num` THEN
      ASM_CASES_TAC `coprime(u:num,r)` THEN ASM_REWRITE_TAC[] THENL
       [CONV_TAC TAUT; DISCH_TAC] THEN
      MP_TAC(SPECL [`r:num`; `c:num->complex`; `u:num`]
        DIRICHLET_CHARACTER_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {v | v < r /\ coprime(v,r)}
           (\v. (cnj(c e) * psi r) *
                c v * (g:complex->complex)(z - Cx(&v / &r)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `v:num` THEN
      ASM_CASES_TAC `coprime(v:num,r)` THEN ASM_REWRITE_TAC[] THENL
       [CONV_TAC TAUT; DISCH_TAC] THEN
      MP_TAC(SPECL [`r:num`; `c:num->complex`; `v:num`]
        DIRICHLET_CHARACTER_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]] THEN
    MATCH_MP_TAC VSUM_REDUCED_RESIDUES_INVERSES THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(u:num,r) /\ coprime(v:num,r)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`((u:num) * v == e) (mod r)`; `coprime(e:num,r)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n:num`; `r:num`; `k:int`; `psi:num->complex`; `f:complex->complex`;
      `-- &u:int`; `-- &v:int`; `z:complex`]
     FRICKE_INVOLUTION_RATIONAL_TRANSLATION) THEN
    ASM_REWRITE_TAC[int_neg_th; int_of_num_th; real_div; REAL_MUL_LNEG;
                    CX_NEG; GSYM complex_sub] THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`((u:num) * v == e) (mod r)`; `(n * e + 1 == 0) (mod r)`] THEN
      REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL;
                  GSYM INT_OF_NUM_ADD] THEN
      CONV_TAC INTEGER_RULE;
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `cnj((c:num->complex) u) = cnj(c e) * c v`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[COMPLEX_MUL_AC]] THEN
    SUBGOAL_THEN `(c:num->complex) e = c u * c v` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL
        (ASSUME `dirichlet_character r c`))] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CONG_SYM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:num`; `c:num->complex`; `v:num`]
      DIRICHLET_CHARACTER_MUL_CNJ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[CNJ_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC
   `V = vsum {v | v < r}
             (\v. c v * (g:complex->complex)(z - Cx(&v / &r)))` THEN
  MP_TAC(SPECL [`r:num`; `c:num->complex`; `n * e:num`] GAUSS_SUM_CNJ) THEN
  MP_TAC(SPECL [`r:num`; `c:num->complex`] GAUSS_SUM_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
  REWRITE_TAC[CX_POW; GSYM COMPLEX_MUL_CNJ] THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL
    (ASSUME `dirichlet_character r c`)] THEN
  SUBGOAL_THEN
   `((c:num->complex) n * c e) * (c n * c e) = Cx(&1) /\
    c e * cnj(c e) = Cx(&1)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL
        (ASSUME `dirichlet_character r c`))] THEN
      TRANS_TAC EQ_TRANS `(c:num->complex) 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(n * e + 1 == 0) (mod r)` THEN
        CONV_TAC NUMBER_RULE;
        ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_1]];
      MP_TAC(SPECL [`r:num`; `c:num->complex`; `e:num`]
        DIRICHLET_CHARACTER_MUL_CNJ) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&r) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let FRICKE_INVOLUTION_MODULAR_TWIST_NORM = prove
 (`!n r psi c.
        coprime(r,n) /\ dirichlet_character n psi /\ primitive_character r c
        ==> norm(psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  SUBGOAL_THEN `coprime(n:num,r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_POW;
              COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[GAUSS_SUM_NORM] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_NORM th])) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_DIV_REFL THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation of the L-function of a twist by a primitive       *)
(* character c mod r, r coprime to n: with                                   *)
(* Lambda(h,s) = Gamma(s) (sqrt(n r^2) / (2 pi))^s L(h,s) at the level n r^2 *)
(* and w as above,                                                           *)
(*   Lambda(twist of f by c, k - s) =                                        *)
(*   i^k w Lambda(twist of W_n f by cnj c, s).                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_FRICKE_INVOLUTION_TWIST = prove
 (`!n r k psi c f s.
        ~(n = 0) /\ coprime(r,n) /\ dirichlet_character n psi /\
        primitive_character r c /\
        f IN modular_forms_character (&k) n psi
        ==> modular_lfunction_level (n * r EXP 2) k
              (fricke_involution (n * r EXP 2) (&k) (modular_twist c f)) s =
            (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
            modular_lfunction_level (n * r EXP 2) k
              (modular_twist (\m. cnj(c m)) (fricke_involution n (&k) f)) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  SUBGOAL_THEN `~(n * r EXP 2 = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_lfunction_level (n * r EXP 2) k
      (\z. (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
           modular_twist (\m. cnj(c m)) (fricke_involution n (&k) f) z) s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_TWIST THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_CMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC];
      MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN
      ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]]]);;

let MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION = prove
 (`!n r k psi c f s.
        ~(n = 0) /\ coprime(r,n) /\ dirichlet_character n psi /\
        primitive_character r c /\
        f IN modular_forms_character (&k) n psi /\
        (!m. ~(s = --Cx(&m))) /\ (!m. ~(s = Cx(&(k + m))))
        ==> cgamma(Cx(&k) - s) *
            modular_lfunction_level (n * r EXP 2) k (modular_twist c f)
              (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow (Cx(&k) - s) =
            ii pow k * (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
            cgamma s *
            modular_lfunction_level (n * r EXP 2) k
              (modular_twist (\m. cnj(c m)) (fricke_involution n (&k) f)) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MP_TAC(SPECL
   [`n * r EXP 2`; `k:num`; `modular_twist c f`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC;
                  MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `r:num`; `k:num`; `psi:num->complex`; `c:num->complex`;
    `f:complex->complex`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FRICKE_INVOLUTION_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

let MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION_ALT = prove
 (`!n r k psi c f s.
        ~(n = 0) /\ coprime(r,n) /\ dirichlet_character n psi /\
        primitive_character r c /\
        f IN modular_forms_character (&k) n psi /\
        ~(s = Cx(&0)) /\ ~(s = Cx(&k))
        ==> inv(cgamma s) *
            modular_lfunction_level (n * r EXP 2) k (modular_twist c f)
              (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow (Cx(&k) - s) =
            ii pow k * (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
            inv(cgamma(Cx(&k) - s)) *
            modular_lfunction_level (n * r EXP 2) k
              (modular_twist (\m. cnj(c m)) (fricke_involution n (&k) f)) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MP_TAC(SPECL
   [`n * r EXP 2`; `k:num`; `modular_twist c f`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_ALT) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC;
                  MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `r:num`; `k:num`; `psi:num->complex`; `c:num->complex`;
    `f:complex->complex`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FRICKE_INVOLUTION_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

let MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION_CUSP_FORMS = prove
 (`!n r k psi c f s.
        ~(n = 0) /\ coprime(r,n) /\ dirichlet_character n psi /\
        primitive_character r c /\
        f IN cusp_forms_character (&k) n psi
        ==> inv(cgamma s) *
            modular_lfunction_level (n * r EXP 2) k (modular_twist c f)
              (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow (Cx(&k) - s) =
            ii pow k * (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
            inv(cgamma(Cx(&k) - s)) *
            modular_lfunction_level (n * r EXP 2) k
              (modular_twist (\m. cnj(c m)) (fricke_involution n (&k) f)) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MP_TAC(SPECL
   [`n * r EXP 2`; `k:num`; `modular_twist c f`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_CUSP_FORMS THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC;
                  CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `r:num`; `k:num`; `psi:num->complex`; `c:num->complex`;
    `f:complex->complex`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FRICKE_INVOLUTION_TWIST) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Twists by a primitive character c mod r with r > 1 coprime to n. The      *)
(* q-coefficients of W_(n r^2) of the twist are w cnj(c m) b(m), b(m) those  *)
(* of W_n f; the constant terms of the twist and of its image vanish, so the *)
(* L-function of the twist is entire also if f is not a cusp form, and the   *)
(* functional equation holds for every s.                                    *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_FRICKE_INVOLUTION_MODULAR_TWIST = prove
 (`!n r k psi c f m.
        ~(n = 0) /\ coprime(r,n) /\ dirichlet_character n psi /\
        primitive_character r c /\ f IN modular_forms_character k n psi
        ==> qcoefficient (&1)
              (fricke_involution (n * r EXP 2) k (modular_twist c f)) m =
            (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
            cnj(c m) * qcoefficient (&1) (fricke_involution n k f) m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  SUBGOAL_THEN
   `fricke_involution n k f IN modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `fricke_involution (n * r EXP 2) k (modular_twist c f)`;
    `\z. (psi(r:num) * c(n:num) * gauss_sum r c 1 pow 2 / Cx(&r)) *
         modular_twist (\m. cnj(c m)) (fricke_involution n k f) z`]
   QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_TWIST THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 (n * r EXP 2)`;
    `psi(r:num) * c(n:num) * gauss_sum r c 1 pow 2 / Cx(&r)`;
    `modular_twist (\m. cnj(c m)) (fricke_involution n k f)`; `m:num`]
   QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN AP_TERM_TAC THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `\m. cnj((c:num->complex) m)`;
    `fricke_involution n k f`; `&1`; `m:num`]
   QCOEFFICIENT_MODULAR_FORMS_TWIST) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_NORM_CNJ] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]);;

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_TWIST_NO_POLE = prove
 (`!n r k psi c f t.
        ~(n = 0) /\ coprime(r,n) /\ ~(r = 1) /\ dirichlet_character n psi /\
        primitive_character r c /\
        f IN modular_forms_character (&k) n psi
        ==> modular_lfunction_level (n * r EXP 2) k (modular_twist c f)
            holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_NO_POLE THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC;
                  MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    MP_TAC(ISPECL
     [`n:num`; `r:num`; `&k:int`; `psi:num->complex`; `c:num->complex`;
      `f:complex->complex`; `0`]
     QCOEFFICIENT_FRICKE_INVOLUTION_MODULAR_TWIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(c:num->complex) 0 = Cx(&0)` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_0];
      REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]]]);;

let MODULAR_LFUNCTION_LEVEL_TWIST_FUNCTIONAL_EQUATION_NO_POLE = prove
 (`!n r k psi c f s.
        ~(n = 0) /\ coprime(r,n) /\ ~(r = 1) /\ dirichlet_character n psi /\
        primitive_character r c /\
        f IN modular_forms_character (&k) n psi
        ==> inv(cgamma s) *
            modular_lfunction_level (n * r EXP 2) k (modular_twist c f)
              (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow (Cx(&k) - s) =
            ii pow k * (psi r * c n * gauss_sum r c 1 pow 2 / Cx(&r)) *
            inv(cgamma(Cx(&k) - s)) *
            modular_lfunction_level (n * r EXP 2) k
              (modular_twist (\m. cnj(c m)) (fricke_involution n (&k) f)) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&(n * r EXP 2)))) cpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN `(c:num->complex) 0 = Cx(&0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`n * r EXP 2`; `k:num`; `modular_twist c f`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_NO_POLE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_TWIST_MODULAR_FORMS THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC];
      MP_TAC(ISPECL
       [`&k:int`; `congruence_subgroup_1 n`; `c:num->complex`;
        `f:complex->complex`; `&1`; `0`]
       QCOEFFICIENT_MODULAR_FORMS_TWIST) THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_MUL_LZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE];
      MP_TAC(ISPECL
       [`n:num`; `r:num`; `&k:int`; `psi:num->complex`; `c:num->complex`;
        `f:complex->complex`; `0`]
       QCOEFFICIENT_FRICKE_INVOLUTION_MODULAR_TWIST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `r:num`; `k:num`; `psi:num->complex`; `c:num->complex`;
    `f:complex->complex`; `s:complex`]
   MODULAR_LFUNCTION_LEVEL_FRICKE_INVOLUTION_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Two further properties. The twist by the principal character mod a prime  *)
(* p removes the coefficients at the multiples of p: it is f(z) minus        *)
(* (U_p f)(p z), where U_p is the Hecke operator T_p of level n p. And the   *)
(* twist of a form with real coefficients by a sequence with real values     *)
(* (for example a quadratic character) has real coefficients.                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TWIST_CHI_0_PRIME = prove
 (`!n p k f z.
        prime p /\ f IN modular_forms k (congruence_subgroup_1 n) /\
        z IN upper_halfplane
        ==> modular_twist (chi_0 p) f z =
            f z - hecke_operator_level (n * p) p k f (Cx(&p) * z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms k (congruence_subgroup_1 (n * p))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:int`; `n * p:num`; `n:num`]
      MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    REWRITE_TAC[SUBSET; NUMBER_RULE `(n:num) divides n * p`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `h = hecke_operator_level (n * p) p k f` THEN
  SUBGOAL_THEN `h IN modular_forms k (congruence_subgroup_1 (n * p))`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. qcoefficient (&1) h l = qcoefficient (&1) f (p * l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN GEN_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN modular_forms k (congruence_subgroup_1 (n * p))
        ==> !z. &0 < Im z
                ==> ((\m. qcoefficient (&1) g m * nome (&1) z pow m) sums g z)
                    (from 0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 (n * p)`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_TWIST] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(ISPECL
   [`&1`; `h:complex->complex`; `qcoefficient (&1) h`; `&0`; `p:num`]
   QSERIES_NUM_DILATION) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LT_NZ; real_div;
               REAL_MUL_LZERO] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[chi_0] THEN
  SUBGOAL_THEN `coprime(m:num,p) <=> ~(p divides m)` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:num) divides m` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `p * m DIV p = m` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT];
      CONV_TAC COMPLEX_RING];
    CONV_TAC COMPLEX_RING]);;

let REAL_QCOEFFICIENT_MODULAR_TWIST = prove
 (`!k G c f B.
        sl2_t IN G /\ f IN modular_forms k G /\ (!m. norm(c m) <= B) /\
        (!m. real(c m)) /\ (!m. real(qcoefficient (&1) f m))
        ==> !m. real(qcoefficient (&1) (modular_twist c f) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `c:num->complex`; `f:complex->complex`;
    `B:real`; `m:num`] QCOEFFICIENT_MODULAR_FORMS_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_MUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution of level n r^2 of a translate f(z + x / r): it is a *)
(* slash of W_n f by a matrix with the upper left entry r, taken at          *)
(* z + y / r, where t r - n x y = 1; if f has the period 1, by any matrix of *)
(* Gamma_0(n) with the first row (r,-y), where n x y == -1 (mod r).          *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_RATIONAL_TRANSLATION_FRICKE = prove
 (`!n r k f t x y z.
        ~(n = 0) /\ ~(r = 0) /\ t * &r - &n * x * y = &1 /\
        z IN upper_halfplane
        ==> fricke_involution (n * r EXP 2) k
              (\z. f(z + Cx(real_of_int x / &r))) z =
            modular_slash k (ring_mat2 (&r) (--y) (--(&n * x)) t)
              (fricke_involution n k f) (z + Cx(real_of_int y / &r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `r:num`; `k:int`; `f:complex->complex`; `t:int`; `x:int`;
    `y:int`; `z:complex`] FRICKE_INVOLUTION_RATIONAL_TRANSLATION_SLASH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:int`; `f:complex->complex`; `&r:int`; `--y:int`; `--x:int`;
    `t:int`; `z + Cx(real_of_int y / &r)`]
   MODULAR_SLASH_FRICKE_INVOLUTION) THEN
  ASM_REWRITE_TAC[TRANSLATION_IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [UNDISCH_TAC `t * &r - &n * x * y:int = &1` THEN INT_ARITH_TAC;
    REWRITE_TAC[INT_NEG_NEG; INT_MUL_RNEG] THEN DISCH_THEN SUBST1_TAC THEN
    REFL_TAC]);;

let FRICKE_INVOLUTION_RATIONAL_TRANSLATION_PERIODIC = prove
 (`!n r k f h x y z.
        ~(n = 0) /\ ~(r = 0) /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        h IN congruence_subgroup_0 n /\ h$1$1 = &r /\ h$1$2 = --y /\
        (&n * x * y == -- &1) (mod &r) /\ z IN upper_halfplane
        ==> fricke_involution (n * r EXP 2) k
              (\z. f(z + Cx(real_of_int x / &r))) z =
            modular_slash k h (fricke_involution n k f)
              (z + Cx(real_of_int y / &r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONGRUENCE_SUBGROUP_0_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  ABBREV_TAC `t = (h:int^2^2)$2$2` THEN
  SUBGOAL_THEN `?j:int. x + &r * j = --s` (X_CHOOSE_TAC `j:int`) THENL
   [SUBGOAL_THEN `(--s:int == x) (mod &r)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(&n * x * y:int == -- &1) (mod &r)`;
        `&r * t - &n * --y * s:int = &1`] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[int_congruent] THEN MATCH_MP_TAC MONO_EXISTS THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `r:num`; `k:int`; `f:complex->complex`; `t:int`; `--s:int`;
    `y:int`; `z:complex`] FRICKE_INVOLUTION_RATIONAL_TRANSLATION_FRICKE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&r * t - &n * --y * s:int = &1` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_RNEG; INT_NEG_NEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  UNDISCH_THEN `x + &r * j:int = --s` (SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERIODIC_UPPER_HALFPLANE_INTEGER) THEN
  DISCH_THEN(MP_TAC o SPECL [`w + Cx(real_of_int x / &r)`; `j:int`]) THEN
  ASM_REWRITE_TAC[TRANSLATION_IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_ASSOC; GSYM CX_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
  UNDISCH_TAC `~(r = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  CONV_TAC REAL_FIELD);;
