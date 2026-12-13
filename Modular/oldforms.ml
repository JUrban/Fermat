(* ========================================================================= *)
(* Oldforms: the old subspace of the cusp forms of level n, the trace to the *)
(* level n DIV q, and the main lemma of Atkin, Lehner and Li for forms with  *)
(* character.                                                                *)
(*                                                                           *)
(* For an integer weight k and a level n,                                    *)
(*                                                                           *)
(*   cusp_oldforms k n     the cusp forms f for Gamma_1(n) that are, on the  *)
(*                         upper half-plane, a sum over the primes p         *)
(*                         dividing n of functions u p (z) + v p (p z), with *)
(*                         u p and v p cusp forms for Gamma_1(n DIV p)       *)
(*   cusp_newforms k n     the cusp forms for Gamma_1(n) that are orthogonal *)
(*                         to cusp_oldforms k n for the Petersson product    *)
(*                         petersson_product_on (congruence_subgroup_1 n) k  *)
(*                         of Modular/subgroup_petersson.ml (only the        *)
(*                         definition is given here)                         *)
(*                                                                           *)
(* The main result is the main lemma (MAIN_LEMMA_CHARACTER): if n > 0, c is  *)
(* a Dirichlet character mod n and f in cusp_forms_character k n c has       *)
(* qcoefficient (&1) f m = 0 for all m coprime to n, then on the upper       *)
(* half-plane f(z) is the sum over the primes p dividing n of v p (p z),     *)
(* where each v p either vanishes or is a cusp form of level n DIV p with a  *)
(* character c' mod n DIV p that induces c. It is enough that the            *)
(* coefficients vanish for the m coprime to some number d > 0                *)
(* (MAIN_LEMMA_CHARACTER_MODULUS). Here and below "c' induces c" (c' a       *)
(* Dirichlet character modulo a divisor m of n) is written                   *)
(*                                                                           *)
(*   dirichlet_character m c' /\ (!j. coprime(j,n) ==> c j = c' j)           *)
(*                                                                           *)
(* and U_q, for q dividing n, is the Hecke operator hecke_operator_level n q *)
(* k of Modular/hecke_level.ml. Equations between functions hold on the      *)
(* upper half-plane, a(m) stands for qcoefficient (&1) f m, the weight k is  *)
(* an arbitrary integer, and an Atkin-Lehner matrix for (n,q) is an integer  *)
(* matrix g with ring_matrix_det integer_ring g = &q, &q divides g$1$1, &n   *)
(* divides g$2$1 and &q divides g$2$2, as in Modular/atkin_lehner.ml.        *)
(*                                                                           *)
(* The facts on induced characters that are used here are in earlier files:  *)
(* 100/dirichlet.ml has the characters induced from a divisor of the modulus *)
(* (c is induced by a character mod m iff c a = c b whenever a and b are     *)
(* coprime to n and congruent mod m, and a character mod n is a character    *)
(* modulo every multiple of n with the same prime divisors), and             *)
(* Modular/congruence_forms.ml has the forms with character c of level n     *)
(* under the elements of Gamma_0(m) for a character mod m that induces c.    *)
(*                                                                           *)
(* The old subspace:                                                         *)
(*   CUSP_OLDFORMS_0, _ADD, _SUB, _CMUL, _NEG, _VSUM, _EQ: it is closed      *)
(*     under linear combinations (for n > 0) and under changes off the upper *)
(*     half-plane.                                                           *)
(*   CUSP_FORMS_SUBSET_CUSP_OLDFORMS, CUSP_OLDFORMS_DILATION_PRIME,          *)
(*     CUSP_OLDFORMS_DILATION: it contains the cusp forms for                *)
(*     Gamma_1(n DIV p) and their dilations f(p z), for the primes p         *)
(*     dividing n; more generally f(d z) for f a cusp form for Gamma_1(m), m *)
(*     d dividing n and m not n.                                             *)
(*   CUSP_OLDFORMS_LEVEL_ONE: for n = 1 it consists of the functions that    *)
(*     vanish on the upper half-plane.                                       *)
(*   DIAMOND_OPERATOR_CUSP_OLDFORMS, HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS,     *)
(*     HECKE_OPERATOR_LEVEL_PRIME_DIVIDES_CUSP_OLDFORMS: it is mapped to     *)
(*     itself by the diamond operators of level n, by T_m of level n for m   *)
(*     coprime to n, and by U_p for the primes p dividing n                  *)
(*     (CUSP_OLDFORMS_OPERATOR is the general statement behind this).        *)
(*   CUSP_OLDFORMS_CHARACTER: for an old form with character c the u p and   *)
(*     v p can be chosen with a character mod n DIV p inducing c, or both    *)
(*     vanishing (by the projection of the forms for Gamma_1(n DIV p) to the *)
(*     forms with an inducing character: Modular/congruence_forms.ml).       *)
(*   MAIN_LEMMA_CHARACTER_CUSP_OLDFORMS (and _CONGRUENCE_SUBGROUP_0_,        *)
(*     _MODULUS_): the forms of the main lemma are in the old subspace.      *)
(*   FRICKE_INVOLUTION_CUSP_OLDFORMS,                                        *)
(*     HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS_GEN,                               *)
(*     MODULAR_SLASH_ATKIN_LEHNER_CUSP_OLDFORMS: for n > 0 the old subspace  *)
(*     is also mapped to itself by the Fricke involution of level n, by T_m  *)
(*     of level n for every m > 0, and by the slash by an Atkin-Lehner       *)
(*     matrix for (n,q), q a prime dividing n (such a matrix normalizes      *)
(*     Gamma_1(n) from both sides: CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER_ALT).  *)
(*   SUBMODULE_CUSP_OLDFORMS, IN_RESTRICTION_CUSP_OLDFORMS: the restrictions *)
(*     of the old forms to the upper half-plane are a submodule of           *)
(*     cusp_forms_module k (congruence_subgroup_1 n) for n > 0; they are the *)
(*     old forms that are ARB off the upper half-plane.                      *)
(*                                                                           *)
(* The operators U_q on forms with character and descent (a form f of level  *)
(* n with a(m) = 0 for all m not divisible by a prime q dividing n is        *)
(* (U_q f)(q z), and U_q f is a form of level n DIV q) are in                *)
(* Modular/hecke_level.ml. The slash by an Atkin-Lehner matrix on forms with *)
(* character, the trace with character for arbitrary representatives of the  *)
(* cosets of Gamma_0(n) in Gamma_0(m), and the explicit representatives for  *)
(* a prime are in Modular/atkin_lehner.ml.                                   *)
(*                                                                           *)
(* The trace to the level n DIV q, for an Atkin-Lehner matrix g for (n,q)    *)
(* and a character c' mod n DIV q that induces c:                            *)
(*   ATKIN_LEHNER_TRACE_MODULAR_FORMS_CHARACTER (and _CUSP_),                *)
(*     HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER (and        *)
(*     _CUSP_): for a prime q with coprime(q,n DIV q) the trace to level     *)
(*     n DIV q is f + q cnj(c'(g$2$2)) U_q(modular_slash k g f), and U_q f + *)
(*     q^(k-1) c'(g$1$1) modular_slash k g f is a form of level n DIV q with *)
(*     character c'.                                                         *)
(*   HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS (and         *)
(*     _CUSP_FORMS), HECKE_OPERATOR_LEVEL_FRICKE_INVOLUTION_MODULAR_FORMS    *)
(*     (and _CUSP_FORMS): for f a form for Gamma_0(n) and such a prime q,    *)
(*     U_q f + q^(k/2-1) atkin_lehner_involution n q k f is a form for       *)
(*     Gamma_0(n DIV q); for a prime level p, U_p f +                        *)
(*     p^(k/2-1) fricke_involution p k f is a form of level one.             *)
(*                                                                           *)
(* The main lemma:                                                           *)
(*   MAIN_LEMMA_CHARACTER_PRIMES: the statement for a finite set s of primes *)
(*     dividing n, if a(m) = 0 for all m divisible by no prime of s.         *)
(*   MAIN_LEMMA_CHARACTER, MAIN_LEMMA_CONGRUENCE_SUBGROUP_0: the main lemma, *)
(*     and its form for the cusp forms for Gamma_0(n), where the v p are     *)
(*     cusp forms for Gamma_0(n DIV p).                                      *)
(*   QCOEFFICIENT_VSUM_DILATION_COPRIME: conversely, such a sum has a(m) = 0 *)
(*     for all m coprime to n.                                               *)
(*   CUSP_FORMS_CHARACTER_SUPPORT_PRIME_EQ_0,                                *)
(*     CUSP_FORMS_CHARACTER_SUPPORT_PRIMES_EQ_0: a cusp form with character  *)
(*     whose a(m) vanish at all m divisible by none of finitely many primes  *)
(*     that do not divide the level is 0.                                    *)
(*   CUSP_FORMS_CHARACTER_QCOEFFICIENT_COPRIME_GCD: if a(m) = 0 for all m    *)
(*     coprime to a number d > 0, then a(m) = 0 for all m coprime to         *)
(*     gcd(n,d).                                                             *)
(*   MAIN_LEMMA_CHARACTER_MODULUS, MAIN_LEMMA_CONGRUENCE_SUBGROUP_0_MODULUS: *)
(*     the main lemma if a(m) = 0 for all m coprime to a number d > 0.       *)
(*                                                                           *)
(* Method. The proof of the main lemma follows Atkin, Lehner and Li as       *)
(* presented in Cohen and Stromberg, Modular Forms, chapter 13. It is an     *)
(* induction over finite sets s of primes, for all levels at which c is a    *)
(* character. For s = q INSERT s' one needs a function g that vanishes or is *)
(* a cusp form of level n DIV q with a character inducing c, with            *)
(* coefficients a(q m) at the m divisible by no prime of s'; then f(z) - g(q *)
(* z) is treated by induction. If c is induced by no character mod n DIV q,  *)
(* all these a(q m) vanish, by descent applied to the part of f supported on *)
(* the indices coprime to s' (MAIN_LEMMA_CHARACTER_NOT_INDUCED). If q^2      *)
(* divides n, g = U_q f. If q divides n exactly once, let f0 be the part of  *)
(* f supported on the indices coprime to s', at a level m; then f0 = u(q z)  *)
(* by descent, f - f0 is a sum of functions h p (p z) by induction, and for  *)
(* an Atkin-Lehner matrix w for (m,q) the slash by w of f has the            *)
(* coefficients v a(q m) / q^k at the m divisible by no prime of s', with    *)
(* |v| = 1; so U_q f +                                                       *)
(* q^(k-1) c'(w$1$1) modular_slash k w f, a form of level n DIV q by the     *)
(* trace, has the coefficients a(q m) times a number of absolute value at    *)
(* least 1 - 1/q. Descent is proved (in Modular/hecke_level.ml) without the  *)
(* decomposition of Gamma_0(n DIV q): for f supported on the multiples of q  *)
(* all slashes of f by the matrices with the rows (1,b), (0,q) are equal,    *)
(* and for x in Gamma_0(n DIV q) there are b and b' with (1,b; 0,q) x = h    *)
(* (1,b'; 0,q), h in Gamma_0(n),                                             *)
(* h$2$2 == x$2$2 (mod n DIV q). The trace with character is proved (in      *)
(* Modular/atkin_lehner.ml) for arbitrary representatives of the cosets, and *)
(* the explicit representatives for a prime q are those of                   *)
(* ATKIN_LEHNER_TRACE_REPRESENTATIVES of that file. For the                  *)
(* modulus, a cusp form of level n whose coefficients vanish off the         *)
(* multiples of a prime q not dividing n is g(q z) with g = U_q f of level   *)
(* n, by descent at level n q; comparing the slashes of both sides by an     *)
(* Atkin-Lehner matrix for (n q,q) gives f(z) = v f(q^2 z), so f = 0.        *)
(* ========================================================================= *)

needs "Modular/hecke_level.ml";;
needs "Modular/atkin_lehner.ml";;
needs "Modular/subgroup_petersson.ml";;
needs "100/dirichlet_lemmas.ml";;
needs "Library/prime_lemmas.ml";;
needs "Multivariate/transcendentals_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The old subspace of the cusp forms of level n: the sums over the primes p *)
(* dividing n of forms u p of level n DIV p and of the functions v p (p z)   *)
(* with v p of level n DIV p. The new subspace is its orthogonal complement  *)
(* for the Petersson product; only its definition is given here.             *)
(* ------------------------------------------------------------------------- *)

let cusp_oldforms = new_definition
 `cusp_oldforms (k:int) n =
        {f | f IN cusp_forms k (congruence_subgroup_1 n) /\
             ?u v. (!p. prime p /\ p divides n
                        ==> u p IN cusp_forms k
                                    (congruence_subgroup_1 (n DIV p)) /\
                            v p IN cusp_forms k
                                    (congruence_subgroup_1 (n DIV p))) /\
                   !z. z IN upper_halfplane
                       ==> f z = vsum {p | prime p /\ p divides n}
                                      (\p. u p z + v p (Cx(&p) * z))}`;;

let cusp_newforms = new_definition
 `!k n. cusp_newforms (k:int) n =
        {f | f IN cusp_forms k (congruence_subgroup_1 n) /\
             !g. g IN cusp_oldforms k n
                 ==> petersson_product_on (congruence_subgroup_1 n) k f g =
                     Cx(&0)}`;;

let IN_CUSP_OLDFORMS = prove
 (`!k n f.
        f IN cusp_oldforms k n <=>
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        ?u v. (!p. prime p /\ p divides n
                   ==> u p IN cusp_forms k
                               (congruence_subgroup_1 (n DIV p)) /\
                       v p IN cusp_forms k
                               (congruence_subgroup_1 (n DIV p))) /\
              !z. z IN upper_halfplane
                  ==> f z = vsum {p | prime p /\ p divides n}
                                 (\p. u p z + v p (Cx(&p) * z))`,
  REWRITE_TAC[cusp_oldforms; IN_ELIM_THM]);;

let CUSP_OLDFORMS_SUBSET_CUSP_FORMS = prove
 (`!k n. cusp_oldforms k n SUBSET cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[SUBSET; IN_CUSP_OLDFORMS]);;

let CUSP_OLDFORMS_IMP_CUSP_FORMS = prove
 (`!k n f. f IN cusp_oldforms k n
           ==> f IN cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_CUSP_OLDFORMS]);;

let CUSP_OLDFORMS_0 = prove
 (`!k n. (\z. Cx(&0)) IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS; CUSP_FORMS_0] THEN
  REPEAT(EXISTS_TAC `\(p:num) (z:complex). Cx(&0)`) THEN
  REWRITE_TAC[CUSP_FORMS_0; COMPLEX_ADD_LID] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

let CUSP_OLDFORMS_EQ = prove
 (`!k n f f'.
        f IN cusp_oldforms k n /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    MAP_EVERY EXISTS_TAC
     [`u:num->complex->complex`; `v:num->complex->complex`] THEN
    ASM_SIMP_TAC[]]);;

let CUSP_OLDFORMS_ADD = prove
 (`!k n f1 f2.
        ~(n = 0) /\ f1 IN cusp_oldforms k n /\ f2 IN cusp_oldforms k n
        ==> (\z. f1 z + f2 z) IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[CUSP_FORMS_ADD; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u2:num->complex->complex`; `v2:num->complex->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`u1:num->complex->complex`; `v1:num->complex->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\p z. (u1:num->complex->complex) p z + u2 p z`;
    `\p z. (v1:num->complex->complex) p z + v2 p z`] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD; FINITE_PRIME_FACTORS] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_ADD THEN ASM_SIMP_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

let CUSP_OLDFORMS_CMUL = prove
 (`!k n c f.
        ~(n = 0) /\ f IN cusp_oldforms k n
        ==> (\z. c * f z) IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CMUL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:num->complex->complex`; `v:num->complex->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\p z. c * (u:num->complex->complex) p z`;
    `\p z. c * (v:num->complex->complex) p z`] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_PRIME_FACTORS] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_CMUL THEN ASM_SIMP_TAC[ETA_AX]);;

let CUSP_OLDFORMS_NEG = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_oldforms k n
        ==> (\z. --(f z)) IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `--Cx(&1)`; `f:complex->complex`]
    CUSP_OLDFORMS_CMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let CUSP_OLDFORMS_SUB = prove
 (`!k n f1 f2.
        ~(n = 0) /\ f1 IN cusp_oldforms k n /\ f2 IN cusp_oldforms k n
        ==> (\z. f1 z - f2 z) IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `f1:complex->complex`; `\z. --((f2:complex->complex) z)`]
   CUSP_OLDFORMS_ADD) THEN
  ASM_SIMP_TAC[CUSP_OLDFORMS_NEG; GSYM complex_sub]);;

let CUSP_OLDFORMS_VSUM = prove
 (`!k n (f:A->complex->complex) s.
        ~(n = 0) /\ FINITE s /\ (!i. i IN s ==> f i IN cusp_oldforms k n)
        ==> (\z. vsum s (\i. f i z)) IN cusp_oldforms k n`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0; CUSP_OLDFORMS_0] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `n:num`; `(f:A->complex->complex) x`;
    `\z. vsum s (\i. (f:A->complex->complex) i z)`] CUSP_OLDFORMS_ADD) THEN
  ASM_SIMP_TAC[]);;

let CUSP_FORMS_SUBSET_CUSP_OLDFORMS = prove
 (`!k n p.
        ~(n = 0) /\ prime p /\ p divides n
        ==> cusp_forms k (congruence_subgroup_1 (n DIV p)) SUBSET
            cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_CUSP_OLDFORMS] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `n:num`; `n DIV p`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN `n = n DIV p * p` MP_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    SPEC_TAC(`n DIV p`,`l:num`) THEN GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\(r:num) z. if r = p then (f:complex->complex) z else Cx(&0)`;
    `\(r:num) (z:complex). Cx(&0)`] THEN
  REWRITE_TAC[CUSP_FORMS_0; COMPLEX_ADD_RID] THEN CONJ_TAC THENL
   [X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `r:num = p` THEN ASM_REWRITE_TAC[ETA_AX; CUSP_FORMS_0];
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[]]);;

let CUSP_OLDFORMS_DILATION_PRIME = prove
 (`!k n p f.
        ~(n = 0) /\ prime p /\ p divides n /\
        f IN cusp_forms k (congruence_subgroup_1 (n DIV p))
        ==> (\z. f(Cx(&p) * z)) IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `n = n DIV p * p` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "IN" o concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ASM_MESON_TAC[DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\(r:num) (z:complex). Cx(&0)`;
    `\(r:num) z. if r = p then (f:complex->complex) z else Cx(&0)`] THEN
  REWRITE_TAC[CUSP_FORMS_0; COMPLEX_ADD_LID] THEN CONJ_TAC THENL
   [X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `r:num = p` THEN ASM_REWRITE_TAC[ETA_AX; CUSP_FORMS_0];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {r | prime r /\ r divides n}
           (\r. if r = p then (f:complex->complex)(Cx(&p) * z)
                else vec 0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0]]]);;

let CUSP_OLDFORMS_DILATION = prove
 (`!k n m d f.
        ~(n = 0) /\ m * d divides n /\ ~(m = n) /\
        f IN cusp_forms k (congruence_subgroup_1 m)
        ==> (\z. f(Cx(&d) * z)) IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `d = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    SUBGOAL_THEN `?e. n = m * e /\ ~(e = 1)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `m divides n` THEN REWRITE_TAC[divides] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(m:num = n)` THEN ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
      MATCH_MP PRIME_FACTOR) THEN
    SUBGOAL_THEN `p divides n /\ m divides n DIV p` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `p divides e` THEN REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `e':num` SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC THENL
       [EXISTS_TAC `m * e':num` THEN ARITH_TAC;
        SUBGOAL_THEN `(m * p * e') DIV p = m * e'` SUBST1_TAC THENL
         [SUBGOAL_THEN `m * p * e':num = p * m * e'` SUBST1_TAC THENL
           [ARITH_TAC; ASM_MESON_TAC[DIV_MULT; PRIME_0]];
          EXISTS_TAC `e':num` THEN REFL_TAC]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:int`; `n:num`; `p:num`]
      CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:int`; `n DIV p`; `m:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?p. prime p /\ p divides d` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_FACTOR]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(e = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `m * p * 0 divides n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides n /\ m * e divides n DIV p` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `m * p * e divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `e':num` SUBST_ALL_TAC) THEN CONJ_TAC THENL
     [EXISTS_TAC `m * e * e':num` THEN ARITH_TAC;
      SUBGOAL_THEN `((m * p * e) * e') DIV p = (m * e) * e'` SUBST1_TAC THENL
       [SUBGOAL_THEN `(m * p * e) * e':num = p * (m * e) * e'`
        SUBST1_TAC THENL [ARITH_TAC; ASM_SIMP_TAC[DIV_MULT]];
        EXISTS_TAC `e':num` THEN REFL_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `p:num`; `\z. (f:complex->complex)(Cx(&e) * z)`]
   CUSP_OLDFORMS_DILATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`k:int`; `n DIV p`; `m * e:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:int`; `m:num`; `e:num`; `f:complex->complex`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

let CUSP_OLDFORMS_LEVEL_ONE = prove
 (`!k f. f IN cusp_oldforms k 1 <=>
         !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS; DIVIDES_ONE] THEN
  SUBGOAL_THEN `{p | prime p /\ p = 1} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN EQ_TAC THENL
   [MESON_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[CUSP_FORMS_0; SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    REPEAT(EXISTS_TAC `\(p:num) (z:complex). Cx(&0)`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* The old subspace is mapped to itself by the diamond operators of level n, *)
(* by T_m of level n for m coprime to n and by T_p for the primes p dividing *)
(* n. In general, an operator on functions that is additive on the upper     *)
(* half-plane and maps the forms of level n DIV p and their dilations by p   *)
(* into the old subspace maps the old subspace to itself.                    *)
(* ------------------------------------------------------------------------- *)

let CUSP_OLDFORMS_OPERATOR = prove
 (`!k n (t:(complex->complex)->complex->complex).
        ~(n = 0) /\
        (!f f' z. (!w. w IN upper_halfplane ==> f' w = f w) /\
                  z IN upper_halfplane
                  ==> t f' z = t f z) /\
        (!f1 f2 z. z IN upper_halfplane
                   ==> t (\w. f1 w + f2 w) z = t f1 z + t f2 z) /\
        (!(g:num->complex->complex) s z.
                FINITE s /\ z IN upper_halfplane
                ==> t (\w. vsum s (\i. g i w)) z = vsum s (\i. t (g i) z)) /\
        (!p u. prime p /\ p divides n /\
               u IN cusp_forms k (congruence_subgroup_1 (n DIV p))
               ==> t u IN cusp_oldforms k n /\
                   t (\z. u(Cx(&p) * z)) IN cusp_oldforms k n)
        ==> !f. f IN cusp_oldforms k n ==> t f IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:complex->complex` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_CUSP_OLDFORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:num->complex->complex`; `v:num->complex->complex`] THEN
  STRIP_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_EQ THEN
  EXISTS_TAC
   `\z. vsum {p | prime p /\ p divides n}
             (\p. (t:(complex->complex)->complex->complex) (u p) z +
                  t (\w. v p (Cx(&p) * w)) z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_OLDFORMS_VSUM THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(u:num->complex->complex) p IN
      cusp_forms k (congruence_subgroup_1 (n DIV p)) /\
      (v:num->complex->complex) p IN
      cusp_forms k (congruence_subgroup_1 (n DIV p))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`p:num`; `(u:num->complex->complex) p`] th) THEN
      MP_TAC(SPECL [`p:num`; `(v:num->complex->complex) p`] th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CUSP_OLDFORMS_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(t:(complex->complex)->complex->complex)
        (\w. vsum {p | prime p /\ p divides n}
                  (\p. (\w. u p w + v p (Cx(&p) * w)) w)) z` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o
        check (is_conj o lhand o snd o strip_forall o concl)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FINITE_PRIME_FACTORS] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[ETA_AX]]]);;

let DIAMOND_OPERATOR_CUSP_OLDFORMS = prove
 (`!n k d f.
        ~(n = 0) /\ f IN cusp_oldforms k n
        ==> diamond_operator n k d f IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THENL
   [ALL_TAC; ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; CUSP_OLDFORMS_0]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC CUSP_OLDFORMS_OPERATOR THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[DIAMOND_OPERATOR_ADD];
    SIMP_TAC[DIAMOND_OPERATOR_VSUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `u:complex->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l:num. n = l * p` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * p) DIV p = l`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 l /\ w IN upper_halfplane
          ==> modular_slash k g u w = u w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `u IN cusp_forms k (congruence_subgroup_1 l)` THEN
    SIMP_TAC[IN_CUSP_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `diamond_operator l k d u IN cusp_forms k (congruence_subgroup_1 l)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_EQ THENL
   [EXISTS_TAC `diamond_operator l k d u` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k:int`; `l * p:num`; `p:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`] THEN
      ASM SET_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_MULTIPLE THEN
      ASM_REWRITE_TAC[]];
    EXISTS_TAC `\z. diamond_operator l k d u (Cx(&p) * z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIAMOND_OPERATOR_DILATION THEN ASM_REWRITE_TAC[]]]);;

let HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS_GENERATORS = prove
 (`!n p m k u.
        ~(n = 0) /\ prime p /\ p divides n /\ ~(m = 0) /\ coprime(m,p) /\
        u IN cusp_forms k (congruence_subgroup_1 (n DIV p))
        ==> hecke_operator_level n m k u IN cusp_oldforms k n /\
            hecke_operator_level n m k (\z. u(Cx(&p) * z)) IN
            cusp_oldforms k n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l:num. n = l * p` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * p) DIV p = l`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 l /\ w IN upper_halfplane
          ==> modular_slash k g u w = u w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `u IN cusp_forms k (congruence_subgroup_1 l)` THEN
    SIMP_TAC[IN_CUSP_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_operator_level l m k u IN cusp_forms k (congruence_subgroup_1 l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_EQ THENL
   [EXISTS_TAC `hecke_operator_level l m k u` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k:int`; `l * p:num`; `p:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`] THEN
      ASM SET_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MULTIPLE THEN
      ASM_REWRITE_TAC[]];
    EXISTS_TAC `\z. hecke_operator_level l m k u (Cx(&p) * z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_DILATION THEN ASM_REWRITE_TAC[]]]);;

let HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS = prove
 (`!n m k f.
        ~(n = 0) /\ ~(m = 0) /\ coprime(m,n) /\ f IN cusp_oldforms k n
        ==> hecke_operator_level n m k f IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC CUSP_OLDFORMS_OPERATOR THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_ADD];
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS_GENERATORS THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`coprime(m:num,n)`; `p divides n`] THEN
    CONV_TAC NUMBER_RULE]);;

let HECKE_OPERATOR_LEVEL_PRIME_DIVIDES_CUSP_OLDFORMS = prove
 (`!n p k f.
        ~(n = 0) /\ prime p /\ p divides n /\ f IN cusp_oldforms k n
        ==> hecke_operator_level n p k f IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC CUSP_OLDFORMS_OPERATOR THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_ADD];
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:num`; `u:complex->complex`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:num = r` THENL
   [ALL_TAC;
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS_GENERATORS THEN
    ASM_SIMP_TAC[DISTINCT_PRIME_COPRIME]] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `?l:num. n = l * p` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * p) DIV p = l`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 l /\ w IN upper_halfplane
          ==> modular_slash k g u w = u w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `u IN cusp_forms k (congruence_subgroup_1 l)` THEN
    SIMP_TAC[IN_CUSP_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN cusp_forms k (congruence_subgroup_1 l)
        ==> f IN cusp_oldforms k (l * p)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:int`; `l * p:num`; `p:num`]
      CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_EQ THENL
   [EXISTS_TAC
     `\z. hecke_operator_level l p k u z -
          complex_zpow (Cx(&p)) (k - &1) *
          diamond_operator l k p u (Cx(&p) * z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_OLDFORMS_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS];
        MP_TAC(SPECL
         [`k:int`; `l * p:num`; `p:num`;
          `\w. complex_zpow (Cx(&p)) (k - &1) *
               diamond_operator l k p u w`]
         CUSP_OLDFORMS_DILATION_PRIME) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
        ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS]];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL
       [`l:num`; `l * p:num`; `p:num`; `k:int`; `u:complex->complex`;
        `z:complex`] HECKE_OPERATOR_LEVEL_PRIME_MULTIPLE) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      CONV_TAC COMPLEX_RING];
    EXISTS_TAC `u:complex->complex` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_PRIME_DILATION THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* The old subspace and characters. For m dividing n and a character c mod n *)
(* the average (1 / phi(n)) sum_d cnj(c(d)) <d> g over the d < n coprime to  *)
(* n, with the diamond operators of level m, maps the forms g for Gamma_1(m) *)
(* to forms of level m with the character c' mod m that induces c, and to 0  *)
(* if there is none. Applied to the two sides of the equation that defines   *)
(* the old subspace it shows that for an old form f with character c the     *)
(* functions u p and v p can be taken with the characters inducing c.        *)
(* ------------------------------------------------------------------------- *)

let CUSP_OLDFORMS_CHARACTER = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_oldforms k n /\ f IN cusp_forms_character k n c
        ==> ?u v. (!p. prime p /\ p divides n
                       ==> (!z. z IN upper_halfplane
                                ==> u p z = Cx(&0) /\ v p z = Cx(&0)) \/
                           (?c'. dirichlet_character (n DIV p) c' /\
                                 (!j. coprime(j,n) ==> c j = c' j) /\
                                 u p IN
                                 cusp_forms_character k (n DIV p) c' /\
                                 v p IN
                                 cusp_forms_character k (n DIV p) c')) /\
                  !z. z IN upper_halfplane
                      ==> f z = vsum {p | prime p /\ p divides n}
                                     (\p. u p z + v p (Cx(&p) * z))`,
  let lemma = prove
   (`!n p k d u z.
        prime p /\ p divides n /\ coprime(d,n) /\
        (!g w. g IN congruence_subgroup_1 (n DIV p) /\ w IN upper_halfplane
               ==> modular_slash k g u w = u w) /\
        z IN upper_halfplane
        ==> diamond_operator n k d u z =
            diamond_operator (n DIV p) k d u z /\
            diamond_operator n k d (\w. u(Cx(&p) * w)) z =
            diamond_operator (n DIV p) k d u (Cx(&p) * z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `?l:num. n = l * p`
     (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC)
    THENL [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `(l * p) DIV p = l` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIAMOND_OPERATOR_MULTIPLE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIAMOND_OPERATOR_DILATION THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) ASSUME_TAC))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:num->complex->complex`; `v:num->complex->complex`] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `\p w. inv(Cx(&(phi n))) *
          vsum {d | d < n /\ coprime(d,n)}
               (\d. cnj(c d) *
                    diamond_operator (n DIV p) k d
                      ((u:num->complex->complex) p) w)` THEN
  EXISTS_TAC
   `\p w. inv(Cx(&(phi n))) *
          vsum {d | d < n /\ coprime(d,n)}
               (\d. cnj(c d) *
                    diamond_operator (n DIV p) k d
                      ((v:num->complex->complex) p) w)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n DIV p) divides n` ASSUME_TAC THENL
     [FIRST_ASSUM(X_CHOOSE_THEN `l:num` SUBST1_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      SUBGOAL_THEN `(p * l) DIV p = l` SUBST1_TAC THENL
       [ASM_MESON_TAC[DIV_MULT; PRIME_0]; CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o
      check (is_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `n DIV p`; `c:num->complex`;
      `(u:num->complex->complex) p`]
     CUSP_FORMS_CHARACTER_PROJECTION_INDUCED) THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `n DIV p`; `c:num->complex`;
      `(v:num->complex->complex) p`]
     CUSP_FORMS_CHARACTER_PROJECTION_INDUCED) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `?c'. dirichlet_character (n DIV p) c' /\
           !j. coprime(j,n) ==> c j = c' j`
    THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(MP_TAC o SPEC `c':num->complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `c':num->complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `c':num->complex` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      DISJ1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `c:num->complex`;
    `f:complex->complex`; `z:complex`]
   MODULAR_FORMS_CHARACTER_PROJECTION_EQ) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB] THEN
  SIMP_TAC[GSYM VSUM_ADD; FINITE_REDUCED_RESIDUES] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_PRIME_FACTORS] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_PRIME_FACTORS; FINITE_REDUCED_RESIDUES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_PRIME_FACTORS] THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `diamond_operator n k d
      (\w. vsum {p | prime p /\ p divides n}
                (\p. (\p w. (u:num->complex->complex) p w +
                            v p (Cx(&p) * w)) p w)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_VSUM; FINITE_PRIME_FACTORS] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[DIAMOND_OPERATOR_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o
    check (is_imp o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN STRIP_TAC THEN
  BINOP_TAC THENL
   [MP_TAC(SPECL
     [`n:num`; `p:num`; `k:int`; `d:num`; `(u:num->complex->complex) p`;
      `z:complex`] lemma) THEN
    ASM_SIMP_TAC[ETA_AX];
    MP_TAC(SPECL
     [`n:num`; `p:num`; `k:int`; `d:num`; `(v:num->complex->complex) p`;
      `z:complex`] lemma) THEN
    ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The trace from level n to level n DIV q, for a prime q with               *)
(* coprime(q,n DIV q), in terms of U_q and an Atkin-Lehner matrix g for      *)
(* (n,q): over the representatives of ATKIN_LEHNER_COSET_REPRESENTATIVES     *)
(* (Modular/atkin_lehner.ml), the sum of the                                 *)
(* cnj(c'(y$2$2)) * modular_slash k y f is                                   *)
(* f + q cnj(c'(g$2$2)) U_q(modular_slash k g f). Applied to the slash of f  *)
(* by g this shows that U_q f + q^(k-1) c'(g$1$1) modular_slash k g f is a   *)
(* form of level n DIV q with character c'. For the forms on Gamma_0(n) this *)
(* is U_q f + q^(k/2-1) W_q f with the Atkin-Lehner involution W_q.          *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_TRACE_REPRESENTATIVES_CHARACTER = prove
 (`!k n q c' g f.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        dirichlet_character (n DIV q) c' /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> ?r. FINITE r /\ r SUBSET congruence_subgroup_0 (n DIV q) /\
                (!h. h IN congruence_subgroup_0 (n DIV q)
                     ==> ?!y. y IN r /\
                              h IN right_coset modular_group
                                     (congruence_subgroup_0 n) y) /\
                !z. z IN upper_halfplane
                    ==> vsum r (\y. cnj(c'(num_of_int(y$2$2 rem &(n DIV q)))) *
                                    modular_slash k y f z) =
                        f z +
                        Cx(&q) * cnj(c'(num_of_int(g$2$2 rem &(n DIV q)))) *
                        hecke_operator_level n q k (modular_slash k g f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `k:int`; `g:int^2^2`; `f:complex->complex`]
    MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `?l:num. n = l * q` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * q) DIV q = l` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `q:num`; `x:int`; `y:int`; `u:int`; `v:int`]
    ATKIN_LEHNER_COSET_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(ring_matrix_1 integer_ring:int^2^2) INSERT
    IMAGE (\j. ring_mat2 x (x * &j + y) (&l * u) (&l * u * &j + &q * v))
          {j | j < q}` THEN
  SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                INT_DIVIDES_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[IN_IMAGE; MODULAR_SLASH_ID] THEN
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
  MP_TAC(SPECL [`l:num`; `c':num->complex`; `&1:int`; `1`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th]) THEN
  REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LID] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`l * q:num`; `q:num`; `k:int`;
    `modular_slash k (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v)) f`;
    `z:complex`] HECKE_OPERATOR_LEVEL_PRIME_DIVIDES_SLASH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `modular_slash k (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v)) f IN
      modular_forms k (congruence_subgroup_1 (l * q))` THEN
    SIMP_TAC[IN_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM; RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&l * u * &j + &q * v) rem &l = (&q * v) rem &l`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `&q:int`;
    `ring_mat2 x (x * &j + y) (&l * u) (&l * u * &j + &q * v):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_SCALAR_MUL) THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 (&q * x) y (&(l * q) * u) (&q * v):int^2^2`;
    `ring_mat2 (&1) (&j) (&0) (&q):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; LT_NZ;
                  INTEGER_MATRIX_DET_MAT2; INT_MUL_LID; INT_MUL_RZERO;
                  INT_SUB_RZERO] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring
     (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v))
     (ring_mat2 (&1) (&j) (&0) (&q)) =
    ring_matrix_mul integer_ring (ring_matrix_scalar integer_ring (&q))
     (ring_mat2 x (x * &j + y) (&l * u) (&l * u * &j + &q * v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_SCALAR_MUL_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_of_num_th] THEN
  UNDISCH_THEN
   `!i j. i < q /\ j < q /\
          ring_mat2 x (x * &i + y) (&l * u) (&l * u * &i + &q * v):int^2^2 =
          ring_mat2 x (x * &j + y) (&l * u) (&l * u * &j + &q * v)
          ==> i = j` (K ALL_TAC) THEN
  ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; CX_INJ; REAL_OF_NUM_EQ; COMPLEX_ZPOW_1] THEN
  SUBGOAL_THEN
   `~(Cx(&q) = Cx(&0)) /\ ~(complex_zpow (Cx(&q)) k = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
    CONV_TAC COMPLEX_FIELD]);;

let ATKIN_LEHNER_TRACE_MODULAR_FORMS_CHARACTER = prove
 (`!k n q c c' g f.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN modular_forms_character k n c
        ==> (\z. f z +
                 Cx(&q) * cnj(c'(num_of_int(g$2$2 rem &(n DIV q)))) *
                 hecke_operator_level n q k (modular_slash k g f) z)
            IN modular_forms_character k (n DIV q) c'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `c':num->complex`; `g:int^2^2`;
    `f:complex->complex`] ATKIN_LEHNER_TRACE_REPRESENTATIVES_CHARACTER) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULAR_FORMS_CHARACTER_EQ THEN
  EXISTS_TAC
   `\z. vsum r (\y. cnj(c'(num_of_int(y$2$2 rem &(n DIV q)))) *
                    modular_slash k y f z)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULAR_FORMS_CHARACTER_TRACE THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `n = n DIV q * q` MP_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SPEC_TAC(`n DIV q`,`l:num`) THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE);;

let ATKIN_LEHNER_TRACE_CUSP_FORMS_CHARACTER = prove
 (`!k n q c c' g f.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN cusp_forms_character k n c
        ==> (\z. f z +
                 Cx(&q) * cnj(c'(num_of_int(g$2$2 rem &(n DIV q)))) *
                 hecke_operator_level n q k (modular_slash k g f) z)
            IN cusp_forms_character k (n DIV q) c'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `c':num->complex`; `g:int^2^2`;
    `f:complex->complex`] ATKIN_LEHNER_TRACE_REPRESENTATIVES_CHARACTER) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
  EXISTS_TAC
   `\z. vsum r (\y. cnj(c'(num_of_int(y$2$2 rem &(n DIV q)))) *
                    modular_slash k y f z)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC CUSP_FORMS_CHARACTER_TRACE THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `n = n DIV q * q` MP_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SPEC_TAC(`n DIV q`,`l:num`) THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE);;

let HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER = prove
 (`!k n q c c' g f.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN modular_forms_character k n c
        ==> (\z. hecke_operator_level n q k f z +
                 complex_zpow (Cx(&q)) (k - &1) *
                 c'(num_of_int(g$1$1 rem &(n DIV q))) *
                 modular_slash k g f z)
            IN modular_forms_character k (n DIV q) c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC
   `a = (c':num->complex)(num_of_int((g:int^2^2)$1$1 rem &(n DIV q)))` THEN
  ABBREV_TAC
   `b = (c':num->complex)(num_of_int((g:int^2^2)$2$2 rem &(n DIV q)))` THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> hecke_operator_level n q k f z +
            complex_zpow (Cx(&q)) (k - &1) * a * modular_slash k g f z =
            (complex_zpow (Cx(&q)) (k - &1) * a) *
            (modular_slash k g f z +
             Cx(&q) * cnj b *
             hecke_operator_level n q k
               (modular_slash k g (modular_slash k g f)) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `q:num`; `k:int`;
      `\w. (b * cnj a / complex_zpow (Cx(&q)) k) * (f:complex->complex) w`;
      `modular_slash k g (modular_slash k g f)`; `z:complex`]
     HECKE_OPERATOR_LEVEL_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_SQUARE THEN
      EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL] THEN
    MP_TAC(SPECL
     [`n:num`; `q:num`; `g:int^2^2`] ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(n DIV q = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `q divides n` THEN
      ASM_REWRITE_TAC[DIVIDES_DIV_MULT; MULT_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n DIV q`; `c':num->complex`; `(g:int^2^2)$1$1`]
      DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
    MP_TAC(SPECL [`n DIV q`; `c':num->complex`; `(g:int^2^2)$2$2`]
      DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    MATCH_MP_TAC(TAUT
     `(p /\ p') /\ (q /\ q' ==> r) ==> (p ==> q) ==> (p' ==> q') ==> r`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&q * x * v - &(n DIV q) * y * u:int = &1` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; CX_INJ; REAL_OF_NUM_EQ; COMPLEX_ZPOW_1] THEN
    SUBGOAL_THEN
     `~(Cx(&q) = Cx(&0)) /\ ~(complex_zpow (Cx(&q)) k = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_CHARACTER_EQ THEN
  EXISTS_TAC
   `\z. (complex_zpow (Cx(&q)) (k - &1) * a) *
        (modular_slash k g f z +
         Cx(&q) * cnj b *
         hecke_operator_level n q k
           (modular_slash k g (modular_slash k g f)) z)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULAR_FORMS_CHARACTER_CMUL THEN
  EXPAND_TAC "b" THEN
  MATCH_MP_TAC ATKIN_LEHNER_TRACE_MODULAR_FORMS_CHARACTER THEN
  EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `c':num->complex`] THEN
  ASM_REWRITE_TAC[]);;

let HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_CUSP_FORMS_CHARACTER = prove
 (`!k n q c c' g f.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN cusp_forms_character k n c
        ==> (\z. hecke_operator_level n q k f z +
                 complex_zpow (Cx(&q)) (k - &1) *
                 c'(num_of_int(g$1$1 rem &(n DIV q))) *
                 modular_slash k g f z)
            IN cusp_forms_character k (n DIV q) c'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(q = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS]; ALL_TAC] THEN
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `c:num->complex`; `c':num->complex`;
    `g:int^2^2`; `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\z. hecke_operator_level n q k f z +
         complex_zpow (Cx(&q)) (k - &1) *
         c'(num_of_int(g$1$1 rem &(n DIV q))) *
         modular_slash k g f z)
    IN cusp_forms k (congruence_subgroup_1 n)`
  MP_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_ADD THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN MATCH_MP_TAC CUSP_FORMS_CMUL THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_1 THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case of the trivial character, with the Atkin-Lehner involution W_q   *)
(* of Modular/atkin_lehner.ml: for a prime q that divides n exactly once and *)
(* f a form for Gamma_0(n), U_q f + q^(k/2-1) W_q f is a form for            *)
(* Gamma_0(n DIV q). For a prime level p this is a form of level one, and    *)
(* W_p is the Fricke involution.                                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS = prove
 (`!k n q f.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n)
        ==> (\z. hecke_operator_level n q k f z +
                 complex_zpow (Cx(sqrt(&q))) (k - &2) *
                 atkin_lehner_involution n q k f z)
            IN modular_forms k (congruence_subgroup_0 (n DIV q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n DIV q = 0) /\ (n DIV q) divides n` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `chi_0 n`; `chi_0 (n DIV q)`; `g:int^2^2`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[chi_0] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(j:num,n DIV q)` (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(j:num,n)`; `(n DIV q) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  SUBGOAL_THEN
   `chi_0 (n DIV q) (num_of_int((g:int^2^2)$1$1 rem &(n DIV q))) = Cx(&1)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
      ATKIN_LEHNER_MATRIX_COPRIME) THEN
    ASM_REWRITE_TAC[chi_0] THEN
    ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT_REM; INT_COPRIME_LREM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_zpow (Cx(&q)) (k - &1) =
    complex_zpow (Cx(sqrt(&q))) (k - &2) * complex_zpow (Cx(sqrt(&q))) k`
  SUBST1_TAC THENL
   [SUBST1_TAC(SYM(SPEC `q:num` CX_SQRT_NUM_MUL)) THEN
    REWRITE_TAC[COMPLEX_ZPOW_MUL] THEN
    SUBGOAL_THEN `~(Cx(sqrt(&q)) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_SQRT_NUM_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM COMPLEX_ZPOW_ADD] THEN
    AP_TERM_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_ASSOC]]);;

let HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_INVOLUTION_CUSP_FORMS = prove
 (`!k n q f.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        f IN cusp_forms k (congruence_subgroup_0 n)
        ==> (\z. hecke_operator_level n q k f z +
                 complex_zpow (Cx(sqrt(&q))) (k - &2) *
                 atkin_lehner_involution n q k f z)
            IN cusp_forms k (congruence_subgroup_0 (n DIV q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n DIV q = 0) /\ (n DIV q) divides n` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `chi_0 n`; `chi_0 (n DIV q)`; `g:int^2^2`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_CUSP_FORMS_CHARACTER) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[chi_0] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(j:num,n DIV q)` (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(j:num,n)`; `(n DIV q) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  SUBGOAL_THEN
   `chi_0 (n DIV q) (num_of_int((g:int^2^2)$1$1 rem &(n DIV q))) = Cx(&1)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
      ATKIN_LEHNER_MATRIX_COPRIME) THEN
    ASM_REWRITE_TAC[chi_0] THEN
    ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT_REM; INT_COPRIME_LREM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_zpow (Cx(&q)) (k - &1) =
    complex_zpow (Cx(sqrt(&q))) (k - &2) * complex_zpow (Cx(sqrt(&q))) k`
  SUBST1_TAC THENL
   [SUBST1_TAC(SYM(SPEC `q:num` CX_SQRT_NUM_MUL)) THEN
    REWRITE_TAC[COMPLEX_ZPOW_MUL] THEN
    SUBGOAL_THEN `~(Cx(sqrt(&q)) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_SQRT_NUM_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM COMPLEX_ZPOW_ADD] THEN
    AP_TERM_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_ASSOC]]);;

let HECKE_OPERATOR_LEVEL_FRICKE_INVOLUTION_MODULAR_FORMS = prove
 (`!k p f.
        prime p /\ f IN modular_forms k (congruence_subgroup_0 p)
        ==> (\z. hecke_operator_level p p k f z +
                 complex_zpow (Cx(sqrt(&p))) (k - &2) *
                 fricke_involution p k f z)
            IN modular_forms k (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `p:num`; `p:num`; `f:complex->complex`]
    HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS) THEN
  ASM_SIMP_TAC[DIV_REFL; DIVIDES_REFL; COPRIME_1;
               MODULAR_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE] THEN
  DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_EQ THEN
  EXISTS_TAC
   `\z. hecke_operator_level p p k f z +
        complex_zpow (Cx(sqrt(&p))) (k - &2) *
        atkin_lehner_involution p p k f z` THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION_FRICKE THEN ASM_REWRITE_TAC[]);;

let HECKE_OPERATOR_LEVEL_FRICKE_INVOLUTION_CUSP_FORMS = prove
 (`!k p f.
        prime p /\ f IN cusp_forms k (congruence_subgroup_0 p)
        ==> (\z. hecke_operator_level p p k f z +
                 complex_zpow (Cx(sqrt(&p))) (k - &2) *
                 fricke_involution p k f z)
            IN cusp_forms k (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `p:num`; `p:num`; `f:complex->complex`]
    HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_INVOLUTION_CUSP_FORMS) THEN
  ASM_SIMP_TAC[DIV_REFL; DIVIDES_REFL; COPRIME_1;
               CUSP_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE] THEN
  DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_EQ THEN
  EXISTS_TAC
   `\z. hecke_operator_level p p k f z +
        complex_zpow (Cx(sqrt(&p))) (k - &2) *
        atkin_lehner_involution p p k f z` THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION_FRICKE THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;

(* ------------------------------------------------------------------------- *)
(* The main lemma. First three auxiliary facts: a sum over primes p of       *)
(* functions v p (p z) has vanishing q-coefficients at the indices that are  *)
(* divisible by none of the primes; a function that vanishes or is a cusp    *)
(* form with a character c' mod m inducing c is a cusp form for Gamma_1(m),  *)
(* and its dilation by q is a cusp form of level m q with character c.       *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_CHARACTER_INDUCED_IMP_CUSP_FORMS = prove
 (`!k n m c g.
        (!z. z IN upper_halfplane ==> g z = Cx(&0)) \/
        (?c'. dirichlet_character m c' /\
              (!j. coprime(j,n) ==> c j = c' j) /\
              g IN cusp_forms_character k m c')
        ==> g IN cusp_forms k (congruence_subgroup_1 m)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[CUSP_FORMS_0; SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS]]);;

let CUSP_FORMS_CHARACTER_INDUCED_DILATION = prove
 (`!k n q c g.
        ~(n = 0) /\ q divides n /\
        ((!z. z IN upper_halfplane ==> g z = Cx(&0)) \/
         (?c'. dirichlet_character (n DIV q) c' /\
               (!j. coprime(j,n) ==> c j = c' j) /\
               g IN cusp_forms_character k (n DIV q) c'))
        ==> (\z. g(Cx(&q) * z)) IN cusp_forms_character k n c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    DISJ_CASES_TAC))
  THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
    EXISTS_TAC `\z:complex. Cx(&0)` THEN
    REWRITE_TAC[CUSP_FORMS_CHARACTER_0] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]];
    FIRST_X_ASSUM(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
    MAP_EVERY EXISTS_TAC [`n DIV q`; `c':num->complex`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `n DIV q * q = n` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT]; REWRITE_TAC[DIVIDES_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* The step of the main lemma for a prime q such that c is not induced by a  *)
(* character mod n DIV q: then a(q m) = 0 for all m divisible by no prime of *)
(* s. The part g0 of f supported on the indices coprime to s is supported on *)
(* the multiples of q, at a level n d with d coprime to q; by descent it     *)
(* vanishes unless c is induced by a character mod (n d) DIV q, and then c   *)
(* would be induced by a character mod n DIV q.                              *)
(* ------------------------------------------------------------------------- *)

let MAIN_LEMMA_CHARACTER_NOT_INDUCED = prove
 (`!k c s q n f.
        FINITE s /\ ~(q IN s) /\ ~(n = 0) /\ dirichlet_character n c /\
        prime q /\ q divides n /\
        ~(?c'. dirichlet_character (n DIV q) c' /\
               !j. coprime(j,n) ==> c j = c' j) /\
        (!p. p IN s ==> prime p /\ p divides n) /\
        f IN cusp_forms_character k n c /\
        (!m. ~(q divides m) /\ (!p. p IN s ==> ~(p divides m))
             ==> qcoefficient (&1) f m = Cx(&0))
        ==> !m. (!p. p IN s ==> ~(p divides m))
                ==> qcoefficient (&1) f (q * m) = Cx(&0)`,
  let lemma = prove
   (`!l q d a b:num.
        ~(l = 0) /\ ~(q = 0) /\ ~(d = 0) /\ coprime(q,d) /\
        (a == b) (mod l)
        ==> ?x. (x == a) (mod (l * q)) /\ (x == b) (mod (l * d))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`&a:int`; `&b:int`; `&l:int`; `&q:int`; `&d:int`]
     (INTEGER_RULE
       `!a b l q d:int.
          coprime(q,d) /\ (a == b) (mod l)
          ==> ?x. (x == a) (mod (l * q)) /\ (x == b) (mod (l * d))`)) THEN
    ASM_REWRITE_TAC[GSYM num_coprime; GSYM num_congruent] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `num_of_int(x rem &(l * q * d))` THEN
    MP_TAC(SPECL [`l * q * d:num`; `x:int`] INT_OF_NUM_OF_INT_REM) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    REWRITE_TAC[num_congruent] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`x:int`; `&(l * q * d):int`] INT_REM_MOD_SELF) THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:int == &a) (mod (&l * &q))`; `(x:int == &b) (mod (&l * &d))`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    SPEC_TAC(`x rem (&l * &q * &d)`,`r:int`) THEN
    CONV_TAC INTEGER_RULE) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `c:num->complex`; `s:num->bool`]
    CUSP_FORMS_CHARACTER_COPRIME_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `s:num->bool`]
    DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(nproduct s (\p:num. p) = 0) /\ coprime(q,nproduct s (\p:num. p))`
  MP_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; COPRIME_NPRODUCT_EQ] THEN
    ASM_SMT_TAC[PRIME_0; DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  SPEC_TAC(`nproduct s (\p:num. p)`,`d:num`) THEN GEN_TAC THEN
  STRIP_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?l:num. n = l * q` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * q) DIV q = l` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~(q divides m) ==> qcoefficient (&1) g0 m = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g0 IN modular_forms k (congruence_subgroup_1 ((l * q) * d))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                  CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN `q divides (l * q) * d` ASSUME_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `(l * q) * d:num`; `q:num`; `c:num->complex`;
    `g0:complex->complex`]
   HECKE_OPERATOR_LEVEL_DESCENT_CUSP_FORMS_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `((l * q) * d) DIV q = l * d` SUBST1_TAC THENL
   [SUBGOAL_THEN `(l * q) * d:num = q * l * d` SUBST1_TAC THENL
     [ARITH_TAC; ASM_SIMP_TAC[DIV_MULT]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c'':num->complex` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(?c'. dirichlet_character l c' /\
             (!j. coprime(j,l * q) ==> c j = c' j))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l * q:num`; `l:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_INDUCED_BY) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `(l:num) divides l * q`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:num`; `q:num`; `d:num`; `a:num`; `b:num`] lemma) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!j. coprime(j,l * q) <=> coprime(j,(l * q) * d)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `coprime(x:num,l * q)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:num == a) (mod (l * q))`; `coprime(a:num,l * q)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(c:num->complex) x` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
      EXISTS_TAC `l * q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(c'':num->complex) x` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(c'':num->complex) b` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
      EXISTS_TAC `l * d:num` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!j. qcoefficient (&1) g0 j = Cx(&0)` MP_TAC THENL
   [MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 ((l * q) * d)`; `g0:complex->complex`]
     MODULAR_FORMS_EQ_0) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `(l * q) * d:num`; `q:num`; `g0:complex->complex`]
     HECKE_OPERATOR_LEVEL_DESCENT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN MP_TAC(SPEC `q * m:num` th)) THEN
  SUBGOAL_THEN `!p. p IN s ==> ~(p divides q * m)`
   (fun th -> SIMP_TAC[th]) THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `q:num`; `m:num`] PRIME_DIVPROD) THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The main lemma, by induction over the set of primes. The two local lemmas *)
(* are for the step for a prime q that divides n exactly once: the slash by  *)
(* an Atkin-Lehner matrix of g(q z), g of level n DIV q, up to a factor of   *)
(* absolute value 1; and the cusp form of level n DIV q with the             *)
(* coefficients a(q m) at the m divisible by no prime of s, from the trace.  *)
(* ------------------------------------------------------------------------- *)

let MAIN_LEMMA_CHARACTER_PRIMES = prove
 (`!k c s.
        FINITE s
        ==> !n f. ~(n = 0) /\ dirichlet_character n c /\
                  (!p. p IN s ==> prime p /\ p divides n) /\
                  f IN cusp_forms_character k n c /\
                  (!m. (!p. p IN s ==> ~(p divides m))
                       ==> qcoefficient (&1) f m = Cx(&0))
                  ==> ?v. (!p. p IN s
                               ==> (!z. z IN upper_halfplane
                                        ==> v p z = Cx(&0)) \/
                                   (?c'. dirichlet_character (n DIV p) c' /\
                                         (!j. coprime(j,n) ==> c j = c' j) /\
                                         v p IN
                                         cusp_forms_character k
                                           (n DIV p) c')) /\
                          !z. z IN upper_halfplane
                              ==> f z = vsum s (\p. v p (Cx(&p) * z))`,
  let lemma_dil = prove
   (`!k n q c g f.
          ~(n = 0) /\ q divides n /\
          ring_matrix_det integer_ring g = &q /\
          &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
          ((!z. z IN upper_halfplane ==> f z = Cx(&0)) \/
           (?c'. dirichlet_character (n DIV q) c' /\
                 (!j. coprime(j,n) ==> c j = c' j) /\
                 f IN cusp_forms_character k (n DIV q) c'))
          ==> ?a. norm a = &1 /\
                  !z. z IN upper_halfplane
                      ==> modular_slash k g (\x. f(Cx(&q) * x)) z =
                          a * f z / complex_zpow (Cx(&q)) k`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    STRIP_TAC THENL
     [EXISTS_TAC `Cx(&1)` THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[modular_slash] THEN
      SUBGOAL_THEN
       `f(Cx(&q) * fractional_linear g z) = Cx(&0) /\ f z = Cx(&0)`
       (fun th -> REWRITE_TAC[th; complex_div; COMPLEX_MUL_LZERO;
                              COMPLEX_MUL_RZERO]) THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      EXISTS_TAC `cnj(c'(num_of_int((g:int^2^2)$1$1 rem &(n DIV q))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[COMPLEX_NORM_CNJ] THEN
        SUBGOAL_THEN `~(n DIV q = 0)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `q divides n` THEN
          ASM_REWRITE_TAC[DIVIDES_DIV_MULT; MULT_CLAUSES];
          ALL_TAC] THEN
        MP_TAC(SPECL [`n DIV q`; `c':num->complex`; `(g:int^2^2)$1$1`]
          DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
            ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
          ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
          MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
          DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
          REWRITE_TAC[RING_MAT2_COMPONENT] THEN CONV_TAC INTEGER_RULE;
          REWRITE_TAC[COMPLEX_MUL_CNJ; CX_INJ; GSYM CX_POW] THEN
          DISCH_THEN(MP_TAC o MATCH_MP (MESON[REAL_POW_EQ_1_IMP; ARITH_EQ]
           `!x:real. x pow 2 = &1 ==> abs x = &1`)) THEN
          REWRITE_TAC[REAL_ABS_NORM]];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_DILATION THEN
        ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER]]]) in
  let lemma_exact = prove
   (`!k c s q n c' f.
        FINITE s /\ ~(q IN s) /\
        (!m h. ~(m = 0) /\ dirichlet_character m c /\
               (!p. p IN s ==> prime p /\ p divides m) /\
               h IN cusp_forms_character k m c /\
               (!j. (!p. p IN s ==> ~(p divides j))
                    ==> qcoefficient (&1) h j = Cx(&0))
               ==> ?v. (!p. p IN s
                            ==> (!z. z IN upper_halfplane
                                     ==> v p z = Cx(&0)) \/
                                (?c'. dirichlet_character (m DIV p) c' /\
                                      (!j. coprime(j,m) ==> c j = c' j) /\
                                      v p IN
                                      cusp_forms_character k (m DIV p) c')) /\
                       !z. z IN upper_halfplane
                           ==> h z = vsum s (\p. v p (Cx(&p) * z))) /\
        ~(n = 0) /\ dirichlet_character n c /\ prime q /\ q divides n /\
        ~(q * q divides n) /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        (!p. p IN s ==> prime p /\ p divides n) /\
        f IN cusp_forms_character k n c /\
        (!m. ~(q divides m) /\ (!p. p IN s ==> ~(p divides m))
             ==> qcoefficient (&1) f m = Cx(&0))
        ==> ?g. g IN cusp_forms_character k (n DIV q) c' /\
                !m. (!p. p IN s ==> ~(p divides m))
                    ==> qcoefficient (&1) g m = qcoefficient (&1) f (q * m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:int`; `c:num->complex`; `s:num->bool`]
      CUSP_FORMS_CHARACTER_COPRIME_PART) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `f:complex->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `c:num->complex`; `s:num->bool`]
      DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~(nproduct s (\p:num. p) = 0) /\ coprime(q,nproduct s (\p:num. p))`
    MP_TAC THENL
     [ASM_SIMP_TAC[NPRODUCT_EQ_0; COPRIME_NPRODUCT_EQ] THEN
      ASM_SMT_TAC[PRIME_0; DISTINCT_PRIME_COPRIME];
      ALL_TAC] THEN
    SPEC_TAC(`nproduct s (\p:num. p)`,`d:num`) THEN GEN_TAC THEN
    STRIP_TAC THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:complex->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?l:num. n = l * q`
     (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC)
    THENL [ASM_SMT_TAC[divides; MULT_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `(l * q) DIV q = l`
     (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
    THENL [ASM_SMT_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(q:num,l)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(q * q divides l * q)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `q divides l` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((l * q) * d = 0) /\ l * q divides (l * q) * d /\
      q divides (l * q) * d /\ ((l * q) * d) DIV q = l * d /\
      coprime(q,l * d) /\ (!p. p IN s ==> prime p /\ p divides (l * q) * d)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0; COPRIME_RMUL] THEN
      REPEAT CONJ_TAC THENL
       [CONV_TAC NUMBER_RULE;
        CONV_TAC NUMBER_RULE;
        SUBGOAL_THEN `(l * q) * d:num = q * l * d` SUBST1_TAC THENL
         [ARITH_TAC; ASM_SIMP_TAC[DIV_MULT]];
        ASM_SMT_TAC[DIVIDES_RMUL]];
      ALL_TAC] THEN
    ABBREV_TAC `m = (l * q) * d:num` THEN
    SUBGOAL_THEN `f IN cusp_forms_character k m c` ASSUME_TAC THENL
     [MP_TAC(SPECL
       [`k:int`; `l * q:num`; `m:num`; `c:num->complex`; `c:num->complex`]
       CUSP_FORMS_CHARACTER_MONO) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `f IN modular_forms k (congruence_subgroup_1 m) /\
      g0 IN modular_forms k (congruence_subgroup_1 m) /\
      f IN modular_forms k (congruence_subgroup_1 (l * q))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                    CUSP_FORMS_IMP_MODULAR_FORMS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ~(q divides j) ==> qcoefficient (&1) g0 j = Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `u = hecke_operator_level m q k g0` THEN
    SUBGOAL_THEN
     `u IN cusp_forms_character k m c /\
      (!z. z IN upper_halfplane ==> g0 z = u(Cx(&q) * z)) /\
      ((!z. z IN upper_halfplane ==> u z = Cx(&0)) \/
       (?c''. dirichlet_character (l * d) c'' /\
              (!j. coprime(j,m) ==> c j = c'' j) /\
              u IN cusp_forms_character k (l * d) c''))`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
    THENL
     [EXPAND_TAC "u" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_DESCENT_EQ THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL
         [`k:int`; `m:num`; `q:num`; `c:num->complex`; `g0:complex->complex`]
         HECKE_OPERATOR_LEVEL_DESCENT_CUSP_FORMS_CHARACTER) THEN
        ASM_REWRITE_TAC[] THEN SMT_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`m:num`; `\z. (f:complex->complex) z - g0 z`] o
     check (is_forall o concl) o
     check (fun th -> can (find_term is_exists) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_SUB] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 m`; `f:complex->complex`;
        `g0:complex->complex`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_SUB_REFL];
      DISCH_THEN(X_CHOOSE_THEN `hp:num->complex->complex`
       (STRIP_ASSUME_TAC o BETA_RULE))] THEN
    MP_TAC(SPECL [`m:num`; `q:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&(l * q) divides (w:int^2^2)$2$1` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&m divides (w:int^2^2)$2$1`; `l * q divides m`] THEN
      REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN s
          ==> ?g'. ring_matrix_det integer_ring g' = &q /\
                   &q divides g'$1$1 /\ &(m DIV p) divides g'$2$1 /\
                   &q divides g'$2$2 /\
                   !k f z. z IN upper_halfplane
                           ==> modular_slash k w (\x. f(Cx(&p) * x)) z =
                               modular_slash k g' f (Cx(&p) * z)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_DILATION_COPRIME THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_0];
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `v:num->int^2^2` THEN DISCH_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN s
          ==> modular_slash k ((v:num->int^2^2) p) (hp p) IN
              modular_forms k (congruence_subgroup_1 (m DIV p))`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_1 THEN
      EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `q divides (m DIV p) * p` MP_TAC THENL
         [ASM_SMT_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
        SUBGOAL_THEN `coprime(q:num,p)` MP_TAC THENL
         [ASM_SMT_TAC[DISTINCT_PRIME_COPRIME]; ALL_TAC] THEN
        SPEC_TAC(`m DIV p`,`e:num`) THEN CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
        MATCH_MP_TAC CUSP_FORMS_CHARACTER_INDUCED_IMP_CUSP_FORMS THEN
        MAP_EVERY EXISTS_TAC [`m:num`; `c:num->complex`] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC
     `k0 = \z. vsum s (\p. modular_slash k ((v:num->int^2^2) p) (hp p)
                                         (Cx(&p) * z))` THEN
    SUBGOAL_THEN
     `k0 IN modular_forms k (congruence_subgroup_1 m) /\
      !j. (!p. p IN s ==> ~(p divides j)) ==> qcoefficient (&1) k0 j = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k0" THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_FORMS_VSUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `m = m DIV p * p` SUBST1_TAC THENL
         [ASM_SMT_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
        MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[PRIME_0];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC QCOEFFICIENT_VSUM_DILATION_EQ_0 THEN
        MAP_EVERY EXISTS_TAC [`k:int`; `m:num`] THEN ASM_SIMP_TAC[ETA_AX] THEN
        ASM_SMT_TAC[PRIME_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `u IN modular_forms k (congruence_subgroup_1 m)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                    CUSP_FORMS_IMP_MODULAR_FORMS];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`k:int`; `m:num`; `q:num`; `c:num->complex`; `w:int^2^2`;
      `u:complex->complex`] lemma_dil) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> modular_slash k w f z =
              (v0 / complex_zpow (Cx(&q)) k) * u z + k0 z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (w:int^2^2)`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `modular_slash k w
         (\x. u(Cx(&q) * x) + vsum s (\p. hp p (Cx(&p) * x))) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC(COMPLEX_RING
         `!g a f b:complex. g = a /\ f - g = b ==> f = a + b`) THEN
        EXISTS_TAC `(g0:complex->complex) x` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MODULAR_SLASH_ADD; MODULAR_SLASH_VSUM] THEN
      BINOP_TAC THENL
       [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
        EXPAND_TAC "k0" THEN REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `p:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. (!p. p IN s ==> ~(p divides j))
          ==> qcoefficient (&1) (modular_slash k w f) j =
              (v0 / complex_zpow (Cx(&q)) k) * qcoefficient (&1) f (q * j)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`&1`; `modular_slash k w f`;
        `\z. (v0 / complex_zpow (Cx(&q)) k) * (u:complex->complex) z +
             k0 z`] QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 m`;
        `\z. (v0 / complex_zpow (Cx(&q)) k) * (u:complex->complex) z`;
        `k0:complex->complex`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
      ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; MODULAR_FORMS_CMUL] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 m`; `v0 / complex_zpow (Cx(&q)) k`;
        `u:complex->complex`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_ADD_RID] THEN
      AP_TERM_TAC THEN EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES] THEN
      SUBGOAL_THEN `!p. p IN s ==> ~(p divides q * j)`
       (fun th -> SIMP_TAC[th]) THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(SPECL [`p:num`; `q:num`; `j:num`] PRIME_DIVPROD) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[DIVIDES_PRIME_PRIME];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`k:int`; `l * q:num`; `q:num`; `c:num->complex`; `c':num->complex`;
      `w:int^2^2`; `f:complex->complex`]
     HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_CUSP_FORMS_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `norm((c':num->complex)(num_of_int((w:int^2^2)$1$1 rem &l))) = &1`
    MP_TAC THENL
     [MP_TAC(SPECL [`l:num`; `c':num->complex`; `(w:int^2^2)$1$1`]
        DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MP_TAC(SPECL [`l * q:num`; `q:num`; `w:int^2^2`]
          ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
        ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u':int`; `v':int`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
        REWRITE_TAC[RING_MAT2_COMPONENT] THEN CONV_TAC INTEGER_RULE;
        REWRITE_TAC[COMPLEX_MUL_CNJ; CX_INJ; GSYM CX_POW] THEN
        DISCH_THEN(MP_TAC o MATCH_MP (MESON[REAL_POW_EQ_1_IMP; ARITH_EQ]
         `!x:real. x pow 2 = &1 ==> abs x = &1`)) THEN
        REWRITE_TAC[REAL_ABS_NORM]];
      ALL_TAC] THEN
    ABBREV_TAC
     `a = (c':num->complex)(num_of_int((w:int^2^2)$1$1 rem &l))` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(&1) + a * v0 / Cx(&q) = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `norm(a * v0 / Cx(&q)) = norm(--Cx(&1))` MP_TAC THENL
       [AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
                      COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_EQ_LDIV_EQ; REAL_OF_NUM_LT; LT_NZ; REAL_MUL_LID;
                   REAL_OF_NUM_EQ] THEN
      ASM_SMT_TAC[PRIME_1];
      ALL_TAC] THEN
    EXISTS_TAC
     `\z. inv(Cx(&1) + a * v0 / Cx(&q)) *
          (hecke_operator_level (l * q) q k f z +
           complex_zpow (Cx(&q)) (k - &1) * a * modular_slash k w f z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_CMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hecke_operator_level (l * q) q k f IN
      modular_forms k (congruence_subgroup_1 (l * q)) /\
      modular_slash k w f IN modular_forms k (congruence_subgroup_1 (l * q))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS] THEN
      MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_1 THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. a * modular_slash k w f z) IN
      modular_forms k (congruence_subgroup_1 (l * q)) /\
      (\z. complex_zpow (Cx(&q)) (k - &1) * a * modular_slash k w f z) IN
      modular_forms k (congruence_subgroup_1 (l * q))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT(MATCH_MP_TAC MODULAR_FORMS_CMUL) THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 l`;
      `inv(Cx(&1) + a * v0 / Cx(&q))`;
      `\z. hecke_operator_level (l * q) q k f z +
           complex_zpow (Cx(&q)) (k - &1) * a * modular_slash k w f z`;
      `j:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                    CUSP_FORMS_IMP_MODULAR_FORMS];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 (l * q)`;
      `hecke_operator_level (l * q) q k f`;
      `\z. complex_zpow (Cx(&q)) (k - &1) * a * modular_slash k w f z`;
      `j:num`] QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 (l * q)`;
      `complex_zpow (Cx(&q)) (k - &1)`;
      `\z. a * modular_slash k w f z`; `j:num`]
     QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 (l * q)`; `a:complex`;
      `modular_slash k w f`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES] THEN
    ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; CX_INJ; REAL_OF_NUM_EQ; COMPLEX_ZPOW_1] THEN
    SUBGOAL_THEN
     `~(Cx(&q) = Cx(&0)) /\ ~(complex_zpow (Cx(&q)) k = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    UNDISCH_TAC `~(Cx(&1) + a * v0 / Cx(&q) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `\p:num z:complex. Cx(&0)` THEN
    REWRITE_TAC[NOT_IN_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`]
     MODULAR_FORMS_EQ_0) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                    CUSP_FORMS_IMP_MODULAR_FORMS];
      DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `j:num` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NOT_IN_EMPTY]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:complex->complex`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. ((!z. z IN upper_halfplane ==> g z = Cx(&0)) \/
         (?c'. dirichlet_character (n DIV q) c' /\
               (!j. coprime(j,n) ==> c j = c' j) /\
               g IN cusp_forms_character k (n DIV q) c')) /\
        !m. (!p. p IN s ==> ~(p divides m))
            ==> qcoefficient (&1) g m = qcoefficient (&1) f (q * m)`
   (X_CHOOSE_THEN `g:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
  THENL
   [ASM_CASES_TAC
     `?c'. dirichlet_character (n DIV q) c' /\
           (!j. coprime(j,n) ==> c j = c' j)`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
      ASM_CASES_TAC `q * q divides n` THENL
       [EXISTS_TAC `hecke_operator_level n q k f` THEN CONJ_TAC THENL
         [DISJ2_TAC THEN EXISTS_TAC `c':num->complex` THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC HECKE_OPERATOR_LEVEL_LOWER_CUSP_FORMS_CHARACTER THEN
          EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN
          MATCH_MP_TAC QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES THEN
          ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                        CUSP_FORMS_IMP_MODULAR_FORMS]];
        MP_TAC(SPECL
         [`k:int`; `c:num->complex`; `s:num->bool`; `q:num`; `n:num`;
          `c':num->complex`; `f:complex->complex`] lemma_exact) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISJ2_TAC THEN EXISTS_TAC `c':num->complex` THEN
        ASM_REWRITE_TAC[]];
      EXISTS_TAC `\z:complex. Cx(&0)` THEN REWRITE_TAC[] THEN
      SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID] THEN
      CONV_TAC(ONCE_DEPTH_CONV SYM_CONV) THEN
      MATCH_MP_TAC MAIN_LEMMA_CHARACTER_NOT_INDUCED THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `c:num->complex`; `n:num`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g IN cusp_forms k (congruence_subgroup_1 (n DIV q)) /\
    (\z. g(Cx(&q) * z)) IN cusp_forms_character k n c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_INDUCED_IMP_CUSP_FORMS THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_INDUCED_DILATION THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`n:num`; `\z. (f:complex->complex) z - g(Cx(&q) * z)`] o
   check (is_forall o concl) o
   check (fun th -> can (find_term is_exists) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_SUB] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`;
      `\z. (g:complex->complex)(Cx(&q) * z)`; `m:num`]
     QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                    CUSP_FORMS_IMP_MODULAR_FORMS];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 (n DIV q)`; `q:num`;
      `g:complex->complex`; `m:num`]
     QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `q * m DIV q = m` ASSUME_TAC THENL
       [ASM_SMT_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
      SUBGOAL_THEN `!p. p IN s ==> ~(p divides m DIV q)` ASSUME_TAC THENL
       [ASM_SMT_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_SUB_REFL];
      REWRITE_TAC[COMPLEX_SUB_RZERO] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex->complex`
   (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  EXISTS_TAC `\p:num. if p = q then (g:complex->complex) else v p` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p:num = q)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum s (\p. (if p = q then (g:complex->complex) else v p)
                  (Cx(&p) * z)) =
      vsum s (\p. v p (Cx(&p) * z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING]);;

let MAIN_LEMMA_CHARACTER = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_forms_character k n c /\
        (!m. coprime(m,n) ==> qcoefficient (&1) f m = Cx(&0))
        ==> ?v. (!p. prime p /\ p divides n
                     ==> (!z. z IN upper_halfplane ==> v p z = Cx(&0)) \/
                         (?c'. dirichlet_character (n DIV p) c' /\
                               (!j. coprime(j,n) ==> c j = c' j) /\
                               v p IN cusp_forms_character k (n DIV p) c')) /\
                !z. z IN upper_halfplane
                    ==> f z = vsum {p | prime p /\ p divides n}
                                   (\p. v p (Cx(&p) * z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `c:num->complex`; `{p | prime p /\ p divides n}`]
   MAIN_LEMMA_CHARACTER_PRIMES) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p | p divides n}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[COPRIME_PRIME_EQ] THEN ASM_MESON_TAC[]);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_0 = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n) /\
        (!m. coprime(m,n) ==> qcoefficient (&1) f m = Cx(&0))
        ==> ?v. (!p. prime p /\ p divides n
                     ==> v p IN cusp_forms k
                                 (congruence_subgroup_0 (n DIV p))) /\
                !z. z IN upper_halfplane
                    ==> f z = vsum {p | prime p /\ p divides n}
                                   (\p. v p (Cx(&p) * z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `chi_0 n`; `f:complex->complex`]
   MAIN_LEMMA_CHARACTER) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:num->complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `n DIV p divides n /\ ~(n DIV p = 0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `n = n DIV p * p` MP_TAC THENL
     [ASM_SMT_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    ASM_CASES_TAC `n DIV p = 0` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    SPEC_TAC(`n DIV p`,`l:num`) THEN GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[CUSP_FORMS_0; SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    SUBGOAL_THEN `c' = chi_0 (n DIV p)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `n DIV p`] THEN
      ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[chi_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `coprime(j,n DIV p)` (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY UNDISCH_TAC [`coprime(j:num,n)`; `n DIV p divides n`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[CUSP_FORMS_CHARACTER_CHI_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences: the forms of the main lemma are in the old subspace; and    *)
(* conversely a sum over the primes p dividing n of functions v p (p z) has  *)
(* vanishing q-coefficients at the indices coprime to n.                     *)
(* ------------------------------------------------------------------------- *)

let MAIN_LEMMA_CHARACTER_CUSP_OLDFORMS = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_forms_character k n c /\
        (!m. coprime(m,n) ==> qcoefficient (&1) f m = Cx(&0))
        ==> f IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `f:complex->complex`]
   MAIN_LEMMA_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex->complex` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_CUSP_OLDFORMS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\(p:num) (z:complex). Cx(&0)`; `v:num->complex->complex`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_0; COMPLEX_ADD_LID] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_CHARACTER_INDUCED_IMP_CUSP_FORMS THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN ASM_SIMP_TAC[]);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_0_CUSP_OLDFORMS = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n) /\
        (!m. coprime(m,n) ==> qcoefficient (&1) f m = Cx(&0))
        ==> f IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAIN_LEMMA_CHARACTER_CUSP_OLDFORMS THEN
  EXISTS_TAC `chi_0 n` THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0]);;

let QCOEFFICIENT_VSUM_DILATION_COPRIME = prove
 (`!k n (v:num->complex->complex) m.
        ~(n = 0) /\
        (!p. prime p /\ p divides n
             ==> v p IN modular_forms k (congruence_subgroup_1 (n DIV p))) /\
        coprime(m,n)
        ==> qcoefficient (&1)
              (\z. vsum {p | prime p /\ p divides n}
                        (\p. v p (Cx(&p) * z))) m = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFFICIENT_VSUM_DILATION_EQ_0 THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN
  ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM] THEN
  CONJ_TAC THENL [MESON_TAC[PRIME_0]; ALL_TAC] THEN
  UNDISCH_TAC `coprime(m:num,n)` THEN REWRITE_TAC[COPRIME_PRIME_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main lemma with a modulus: it is enough that a(m) = 0 for the m       *)
(* coprime to a number d that is not 0. The primes of d that do not divide n *)
(* can be removed. First, a cusp form f of level n with character c whose    *)
(* a(m) vanish for all m not divisible by a prime q that does not divide n   *)
(* is 0: at level n q it is g(q z) with g = U_q f by descent, g has level n  *)
(* and character c, and the slashes of f and of g(q z) by an Atkin-Lehner    *)
(* matrix for (n q,q) are multiples of f(q z) and of g, so that              *)
(* f(z) = v f(q^2 z) with a number v; so the first nonzero coefficient of f  *)
(* would have an index m divisible by q^2 with a(m DIV q^2) not 0. By        *)
(* induction the same holds for a finite set of primes not dividing n        *)
(* (remove the multiples of one prime l from the q-expansion, at level n     *)
(* l^2). Applied to the part of f supported on the indices coprime to the    *)
(* primes that divide both n and d, this gives a(m) = 0 for all m coprime to *)
(* gcd(n,d).                                                                 *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_CHARACTER_SUPPORT_PRIME_EQ_0 = prove
 (`!k n c q f.
        ~(n = 0) /\ dirichlet_character n c /\ prime q /\ ~(q divides n) /\
        f IN cusp_forms_character k n c /\
        (!m. ~(q divides m) ==> qcoefficient (&1) f m = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ 2 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(q:num,n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(n * q) DIV q = n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  ABBREV_TAC
   `c1 = \j. if coprime(j,n * q) then (c:num->complex) j else Cx(&0)` THEN
  SUBGOAL_THEN
   `dirichlet_character (n * q) c1 /\
    (!j. coprime(j,n * q) ==> c1 j = (c:num->complex) j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN SIMP_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `f IN cusp_forms_character k (n * q) c1` ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`k:int`; `n:num`; `n * q:num`; `c:num->complex`; `c1:num->complex`]
     CUSP_FORMS_CHARACTER_MONO) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; NUMBER_RULE `(n:num) divides n * q`] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `g = hecke_operator_level (n * q) q k f` THEN
  SUBGOAL_THEN
   `g IN cusp_forms_character k n c /\
    (!z. z IN upper_halfplane ==> f z = g(Cx(&q) * z))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN CONJ_TAC THENL
     [MP_TAC(SPECL
       [`k:int`; `n * q:num`; `q:num`; `c1:num->complex`;
        `f:complex->complex`]
       HECKE_OPERATOR_LEVEL_DESCENT_CUSP_FORMS_CHARACTER) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; NUMBER_RULE `(q:num) divides n * q`] THEN
      DISCH_THEN(MP_TAC o SPEC `c:num->complex` o CONJUNCT1) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_DESCENT_EQ THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides n * q`] THEN
      ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER;
                    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f IN modular_forms_character k n c /\
    g IN modular_forms_character k n c /\
    f IN modular_forms k (congruence_subgroup_1 n) /\
    g IN modular_forms k (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER;
                  MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n * q:num`; `q:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides n * q`] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `a = (c:num->complex)(num_of_int((w:int^2^2)$1$1 rem &n))` THEN
  ABBREV_TAC `b = (c:num->complex)(num_of_int((w:int^2^2)$2$2 rem &n))` THEN
  SUBGOAL_THEN `cnj a * a = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n * q:num`; `q:num`; `w:int^2^2`]
      ATKIN_LEHNER_MATRIX_COPRIME) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides n * q`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> g z = (complex_zpow (Cx(&q)) k * a * b) * f(Cx(&q) * z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`n * q:num`; `q:num`; `k:int`; `c:num->complex`; `w:int^2^2`;
      `g:complex->complex`; `z:complex`]
     MODULAR_SLASH_ATKIN_LEHNER_DILATION) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; NUMBER_RULE `(q:num) divides n * q`] THEN
    MP_TAC(SPECL
     [`n:num`; `q:num`; `k:int`; `c:num->complex`; `w:int^2^2`;
      `f:complex->complex`; `z:complex`]
     MODULAR_SLASH_ATKIN_LEHNER_LEVEL_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`k:int`; `w:int^2^2`; `\z. (g:complex->complex)(Cx(&q) * z)`;
      `f:complex->complex`; `z:complex`] MODULAR_SLASH_EQ_GEN) THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(complex_zpow (Cx(&q)) k = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      UNDISCH_TAC `cnj a * a = Cx(&1)` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`]
   MODULAR_FORMS_FIRST_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; NOT_EXISTS_THM] THEN
  X_GEN_TAC `m:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. qcoefficient (&1) f m =
         if q divides m then qcoefficient (&1) g (m DIV q) else Cx(&0)) /\
    (!m. qcoefficient (&1) g m =
         (complex_zpow (Cx(&q)) k * a * b) *
         (if q divides m then qcoefficient (&1) f (m DIV q) else Cx(&0)))`
   (CONJUNCTS_THEN2
     (fun th -> GEN_REWRITE_TAC LAND_CONV [th] THEN
                COND_CASES_TAC THEN REWRITE_TAC[])
     (fun th -> GEN_REWRITE_TAC LAND_CONV [th] THEN
                COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]))
  THENL
   [CONJ_TAC THEN X_GEN_TAC `j:num` THENL
     [MP_TAC(ISPECL
       [`&1`; `f:complex->complex`;
        `\z. (g:complex->complex)(Cx(&q) * z)`]
       QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_DILATION THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
      MP_TAC(ISPECL
       [`&1`; `g:complex->complex`;
        `\z. (complex_zpow (Cx(&q)) k * a * b) *
             (f:complex->complex)(Cx(&q) * z)`]
       QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 (n * q)`;
        `complex_zpow (Cx(&q)) k * a * b`;
        `\z. (f:complex->complex)(Cx(&q) * z)`; `j:num`]
       QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
       [MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_DILATION THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) f ((m DIV q) DIV q) = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[DIV_DIV] THEN ASM_SIMP_TAC[RDIV_LT_EQ; MULT_EQ_0] THEN
  MATCH_MP_TAC(ARITH_RULE `1 * n < m * n ==> n < m * n`) THEN
  ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
  MATCH_MP_TAC(ARITH_RULE `2 * 2 <= m ==> 1 < m`) THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]);;

let CUSP_FORMS_CHARACTER_SUPPORT_PRIMES_EQ_0 = prove
 (`!k s. FINITE s
         ==> !n c f.
                ~(n = 0) /\ dirichlet_character n c /\
                (!p. p IN s ==> prime p /\ ~(p divides n)) /\
                f IN cusp_forms_character k n c /\
                (!m. (!p. p IN s ==> ~(p divides m))
                     ==> qcoefficient (&1) f m = Cx(&0))
                ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`]
     MODULAR_FORMS_EQ_0) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER;
                  MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->complex`; `f:complex->complex`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_CHARACTER_SUPPORT_PRIME_EQ_0 THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n:num`; `c:num->complex`; `l:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC
   `c1 = \j. if coprime(j,n * l) then (c:num->complex) j else Cx(&0)` THEN
  SUBGOAL_THEN
   `dirichlet_character (n * l) c1 /\
    (!j. coprime(j,n * l) ==> c1 j = (c:num->complex) j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN SIMP_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `f IN cusp_forms_character k (n * l) c1` ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`k:int`; `n:num`; `n * l:num`; `c:num->complex`; `c1:num->complex`]
     CUSP_FORMS_CHARACTER_MONO) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; NUMBER_RULE `(n:num) divides n * l`] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:int`; `c1:num->complex`; `{l:num}`]
    CUSP_FORMS_CHARACTER_COPRIME_PART) THEN
  REWRITE_TAC[FINITE_SING] THEN
  DISCH_THEN(MP_TAC o SPECL [`n * l:num`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2; NPRODUCT_SING; MULT_EQ_0;
                  NUMBER_RULE `(l:num) divides n * l`] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(n * l) * l:num`; `c1:num->complex`; `g:complex->complex`]) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_SAME_PRIMES THEN
      EXISTS_TAC `n * l:num` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`p:num`; `n * l:num`; `l:num`] PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:num) divides l` THEN CONV_TAC NUMBER_RULE;
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `coprime(p:num,n) /\ coprime(p,l)` MP_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[PRIME_COPRIME_EQ];
          MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[] THEN
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `p divides 1` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`p divides (n * l) * l`; `coprime(p:num,n) /\ coprime(p,l)`] THEN
        CONV_TAC NUMBER_RULE;
        ASM_SMT_TAC[DIVIDES_ONE; PRIME_1]];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
    can (find_term ((=) `qcoefficient (&1) g`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`&1`; `g:complex->complex`; `\z:complex. Cx(&0)`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID]);;

let CUSP_FORMS_CHARACTER_QCOEFFICIENT_COPRIME_GCD = prove
 (`!k n c d f.
        ~(n = 0) /\ dirichlet_character n c /\ ~(d = 0) /\
        f IN cusp_forms_character k n c /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> !m. coprime(m,gcd(n,d)) ==> qcoefficient (&1) f m = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s = {p | prime p /\ p divides n /\ p divides d}` THEN
  SUBGOAL_THEN
   `FINITE(s:num->bool) /\
    FINITE {p | prime p /\ p divides d /\ ~(p divides n)} /\
    (!p. p IN s ==> prime p /\ p divides n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{p | prime p /\ p divides d}` THEN
      ASM_SIMP_TAC[FINITE_PRIME_FACTORS] THEN EXPAND_TAC "s" THEN SET_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{p | prime p /\ p divides d}` THEN
      ASM_SIMP_TAC[FINITE_PRIME_FACTORS] THEN SET_TAC[];
      EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `c:num->complex`; `s:num->bool`]
    CUSP_FORMS_CHARACTER_COPRIME_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `s:num->bool`]
    DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `{p | prime p /\ p divides d /\ ~(p divides n)}`]
   CUSP_FORMS_CHARACTER_SUPPORT_PRIMES_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n * nproduct s (\p:num. p)`; `c:num->complex`;
    `g:complex->complex`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; MULT_EQ_0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_SMT_TAC[PRIME_0];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `coprime(p:num,n) /\ coprime(p,nproduct s (\p:num. p))`
      ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
        ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
        X_GEN_TAC `r:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN SUBGOAL_THEN `p divides 1` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`p divides n * nproduct s (\p:num. p)`;
          `coprime(p:num,n) /\ coprime(p,nproduct s (\p:num. p))`] THEN
        CONV_TAC NUMBER_RULE;
        ASM_SMT_TAC[DIVIDES_ONE; PRIME_1]];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COPRIME_PRIME_EQ] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(p:num) divides n` THENL
       [UNDISCH_TAC `!p:num. p IN s ==> ~(p divides m)` THEN
        EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
    can (find_term ((=) `qcoefficient (&1) g`)) (concl th))) THEN
  SUBGOAL_THEN `!p:num. p IN s ==> ~(p divides m)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `p divides 1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`coprime(m:num,gcd(n,d))`; `(p:num) divides n`;
        `(p:num) divides d`; `(p:num) divides m`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_SMT_TAC[DIVIDES_ONE; PRIME_1]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`&1`; `g:complex->complex`; `\z:complex. Cx(&0)`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID]);;

let MAIN_LEMMA_CHARACTER_MODULUS = prove
 (`!k n c d f.
        ~(n = 0) /\ dirichlet_character n c /\ ~(d = 0) /\
        f IN cusp_forms_character k n c /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> ?v. (!p. prime p /\ p divides n
                     ==> (!z. z IN upper_halfplane ==> v p z = Cx(&0)) \/
                         ?c'. dirichlet_character (n DIV p) c' /\
                              (!j. coprime(j,n) ==> c j = c' j) /\
                              v p IN cusp_forms_character k (n DIV p) c') /\
                !z. z IN upper_halfplane
                    ==> f z = vsum {p | prime p /\ p divides n}
                                   (\p. v p (Cx(&p) * z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAIN_LEMMA_CHARACTER THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `d:num`; `f:complex->complex`]
   CUSP_FORMS_CHARACTER_QCOEFFICIENT_COPRIME_GCD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `coprime(m:num,n)` THEN CONV_TAC NUMBER_RULE);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_0_MODULUS = prove
 (`!k n d f.
        ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_forms k (congruence_subgroup_0 n) /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> ?v. (!p. prime p /\ p divides n
                     ==> v p IN cusp_forms k
                                 (congruence_subgroup_0 (n DIV p))) /\
                !z. z IN upper_halfplane
                    ==> f z = vsum {p | prime p /\ p divides n}
                                   (\p. v p (Cx(&p) * z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAIN_LEMMA_CONGRUENCE_SUBGROUP_0 THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `chi_0 n`; `d:num`; `f:complex->complex`]
   CUSP_FORMS_CHARACTER_QCOEFFICIENT_COPRIME_GCD) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `coprime(m:num,n)` THEN CONV_TAC NUMBER_RULE);;

let MAIN_LEMMA_CHARACTER_MODULUS_CUSP_OLDFORMS = prove
 (`!k n c d f.
        ~(n = 0) /\ dirichlet_character n c /\ ~(d = 0) /\
        f IN cusp_forms_character k n c /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> f IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAIN_LEMMA_CHARACTER_CUSP_OLDFORMS THEN
  EXISTS_TAC `c:num->complex` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `d:num`; `f:complex->complex`]
   CUSP_FORMS_CHARACTER_QCOEFFICIENT_COPRIME_GCD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `coprime(m:num,n)` THEN CONV_TAC NUMBER_RULE);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_0_MODULUS_CUSP_OLDFORMS = prove
 (`!k n d f.
        ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_forms k (congruence_subgroup_0 n) /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> f IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAIN_LEMMA_CHARACTER_MODULUS_CUSP_OLDFORMS THEN
  MAP_EVERY EXISTS_TAC [`chi_0 n`; `d:num`] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0]);;

(* ------------------------------------------------------------------------- *)
(* The old subspace is mapped to itself by the Fricke involution W_n (for a  *)
(* prime p dividing n and u of level n DIV p, W_n u is a multiple of (W'     *)
(* u)(p z) and W_n of u(p z) is a multiple of W' u, with W' the Fricke       *)
(* involution of level n DIV p), by the Hecke operators T_m of level n for   *)
(* all m > 0, and by the slash by an Atkin-Lehner matrix g for a prime q     *)
(* dividing n (such a matrix normalizes Gamma_1(n) from both sides); and its *)
(* restrictions to the upper half-plane are a submodule of the module of the *)
(* cusp forms for Gamma_1(n).                                                *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_CUSP_OLDFORMS = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_oldforms k n
        ==> fricke_involution n k f IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC CUSP_OLDFORMS_OPERATOR THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FRICKE_INVOLUTION_ADD];
    SIMP_TAC[FRICKE_INVOLUTION_VSUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `u:complex->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l:num. n = l * p` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * p) DIV p = l`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `fricke_involution l k u IN cusp_forms k (congruence_subgroup_1 l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRICKE_INVOLUTION_CUSP_FORMS_1]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_EQ THENL
   [EXISTS_TAC
     `\z. complex_zpow (Cx(sqrt(&p))) k *
          (\z. fricke_involution l k u (Cx(&p) * z)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_OLDFORMS_CMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`];
      REWRITE_TAC[FRICKE_INVOLUTION_LEVEL_MUL]];
    EXISTS_TAC
     `\z. complex_zpow (Cx(sqrt(&p))) (--k) *
          fricke_involution l k u z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_OLDFORMS_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(SPECL [`k:int`; `l * p:num`; `p:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`] THEN
      ASM SET_TAC[];
      ASM_SIMP_TAC[FRICKE_INVOLUTION_DILATION]]]);;

let HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS_GEN = prove
 (`!n m k f.
        ~(n = 0) /\ ~(m = 0) /\ f IN cusp_oldforms k n
        ==> hecke_operator_level n m k f IN cusp_oldforms k n`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`k:int`; `f:complex->complex`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `coprime(m:num,n)` THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [COPRIME_PRIME_EQ]) THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `p divides m` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
   REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM] o check (is_neg o concl) o
   check (fun th -> free_in `l:num` (concl th))) THEN
  MATCH_MP_TAC CUSP_OLDFORMS_EQ THEN
  EXISTS_TAC `hecke_operator_level n p k (hecke_operator_level n l k f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_PRIME_DIVIDES_CUSP_OLDFORMS THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `l = 1 * l`] THEN
      ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MUL_PRIME_DIVIDES THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS;
                 CUSP_OLDFORMS_IMP_CUSP_FORMS]]);;

let SUBMODULE_CUSP_OLDFORMS = prove
 (`!k n. ~(n = 0)
         ==> submodule complex_ring
               (cusp_forms_module k (congruence_subgroup_1 n))
               {RESTRICTION upper_halfplane f | f IN cusp_oldforms k n}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cusp_forms_module] THEN
  SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_PRODUCT_MODULE;
           MODULE_RING_MODULE; SUBMODULE_CUSP_FORMS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUBMODULE_OF_SUBGROUP_GENERATED o
    snd) THEN
  REWRITE_TAC[PAIR; SUBMODULE_CUSP_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_PRODUCT_MODULE_RESTRICTIONS THEN
    REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; IN_UNIV; CUSP_OLDFORMS_0] THEN
    ASM_SIMP_TAC[CUSP_OLDFORMS_ADD; CUSP_OLDFORMS_CMUL];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_MESON_TAC[CUSP_OLDFORMS_IMP_CUSP_FORMS]]);;

let IN_RESTRICTION_CUSP_OLDFORMS = prove
 (`!k n x. x IN {RESTRICTION upper_halfplane f | f IN cusp_oldforms k n} <=>
           x IN cusp_oldforms k n /\ x IN EXTENSIONAL upper_halfplane`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC CUSP_OLDFORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[RESTRICTION];
    STRIP_TAC THEN EXISTS_TAC `x:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

let CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER_ALT = prove
 (`!n q g h.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        h IN congruence_subgroup_1 n
        ==> ?h'. h' IN congruence_subgroup_1 n /\
                 ring_matrix_mul integer_ring h g =
                 ring_matrix_mul integer_ring g h'`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `q:num`; `ring_mat2 d (--b) (--c) a:int^2^2`; `h:int^2^2`]
   CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_MATRIX_DET_MAT2;
                  INT_DIVIDES_RNEG] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &q` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h':int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(&q:int = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `a * d - b * c:int = &q` THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`h':int^2^2`; `h:int^2^2`] THEN
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_RING);;

let MODULAR_SLASH_ATKIN_LEHNER_CUSP_OLDFORMS = prove
 (`!n q k g f.
        ~(n = 0) /\ prime q /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN cusp_oldforms k n
        ==> modular_slash k g f IN cusp_oldforms k n`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `~(q = 0) /\ &0 < ring_matrix_det integer_ring (g:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC CUSP_OLDFORMS_OPERATOR THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MODULAR_SLASH_ADD];
    SIMP_TAC[MODULAR_SLASH_VSUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `u:complex->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l:num. n = l * p` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * p) DIV p = l`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  ASM_CASES_TAC `p:num = q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`k:int`; `l:num`; `u:complex->complex`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(num->complex)->complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "u"))) THEN
    SUBGOAL_THEN
     `!c. c IN {c | dirichlet_character l c}
          ==> dirichlet_character l c /\
              (v:(num->complex)->complex->complex) c IN
              modular_forms_character k l c /\
              v c IN cusp_forms k (congruence_subgroup_1 l)`
    (LABEL_TAC "c") THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "v" (ASSUME_TAC o C MATCH_MP
       (ASSUME `dirichlet_character l c`)) THEN
      ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
      ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_EQ THENL
     [EXISTS_TAC
       `\z. vsum {c | dirichlet_character l c}
                 (\c. (\z. c(num_of_int((g:int^2^2)$2$2 rem &l)) *
                           (\z. (v:(num->complex)->complex->complex) c
                                  (Cx(&q) * z)) z) z)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CUSP_OLDFORMS_VSUM THEN
        ASM_REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS] THEN
        X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC CUSP_OLDFORMS_CMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN
        ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides l * q`] THEN
        USE_THEN "c" (MP_TAC o C MATCH_MP
         (ASSUME `(c:num->complex) IN {c | dirichlet_character l c}`)) THEN
        SIMP_TAC[];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS
         `modular_slash k g
           (\z. vsum {c | dirichlet_character l c}
                     (\c. (v:(num->complex)->complex->complex) c z)) z` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "u" ACCEPT_TAC;
          ALL_TAC] THEN
        SIMP_TAC[MODULAR_SLASH_VSUM; FINITE_DIRICHLET_CHARACTERS] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_LEVEL_COPRIME THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "c" (MP_TAC o C MATCH_MP
         (ASSUME `(c:num->complex) IN {c | dirichlet_character l c}`)) THEN
        SIMP_TAC[]];
      EXISTS_TAC
       `\z. vsum {c | dirichlet_character l c}
                 (\c. (\z. (cnj(c(num_of_int((g:int^2^2)$1$1 rem &l))) /
                            complex_zpow (Cx(&q)) k) *
                           (v:(num->complex)->complex->complex) c z) z)` THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`k:int`; `l * q:num`; `q:num`]
          CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
        ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides l * q`; SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
        REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS] THEN
        X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC CUSP_FORMS_CMUL THEN
        USE_THEN "c" (MP_TAC o C MATCH_MP
         (ASSUME `(c:num->complex) IN {c | dirichlet_character l c}`)) THEN
        SIMP_TAC[ETA_AX];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS
         `modular_slash k g
           (\z. vsum {c | dirichlet_character l c}
                     (\c. (\z. (v:(num->complex)->complex->complex) c
                                 (Cx(&q) * z)) z)) z` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
          USE_THEN "u" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE];
          ALL_TAC] THEN
        SIMP_TAC[MODULAR_SLASH_VSUM; FINITE_DIRICHLET_CHARACTERS] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(SPECL
         [`l * q:num`; `q:num`; `k:int`; `c:num->complex`; `g:int^2^2`;
          `(v:(num->complex)->complex->complex) c`; `z:complex`]
         MODULAR_SLASH_ATKIN_LEHNER_DILATION) THEN
        ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides l * q`] THEN
        ANTS_TAC THENL
         [USE_THEN "c" (MP_TAC o C MATCH_MP
           (ASSUME `(c:num->complex) IN {c | dirichlet_character l c}`)) THEN
          SIMP_TAC[];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[complex_div] THEN
          CONV_TAC COMPLEX_RING]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `q divides l /\ (&l:int) divides (g:int^2^2)$2$1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`q:num`; `p:num`] DISTINCT_PRIME_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `q divides l * p` THEN
      CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `&(l * p):int divides (g:int^2^2)$2$1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `l * p:num`; `p:num`]
      CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_1 THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`l * p:num`; `p:num`; `q:num`; `g:int^2^2`]
      MODULAR_SLASH_ATKIN_LEHNER_DILATION_COPRIME) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`] THEN
    DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CUSP_OLDFORMS_EQ THEN
    EXISTS_TAC `\z. modular_slash k g' u (Cx(&p) * z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN
      ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides l * p`] THEN
      MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_1 THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;
