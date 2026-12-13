(* ========================================================================= *)
(* Hecke operators on modular forms of level n.                              *)
(*                                                                           *)
(* For natural numbers n (the level) and m, an integer weight k and          *)
(* f:complex->complex,                                                       *)
(*                                                                           *)
(*   hecke_operator_level n m k f =                                          *)
(*     \z. m^(k-1) * (sum over g in hecke_matrices m                         *)
(*                     of modular_slash k g (<a> f) z),   a = g$1$1,         *)
(*                                                                           *)
(* where hecke_matrices m is the set of the matrices with the rows (a,b),    *)
(* (0,d), a d = m, 0 <= b < d, of Modular/hecke.ml, and <a> is the diamond   *)
(* operator diamond_operator n k a of Modular/congruence_forms.ml, which is  *)
(* zero if a is not coprime to n. So (HECKE_OPERATOR_LEVEL_EXPLICIT)         *)
(*                                                                           *)
(*   (T_m f)(z) = m^(k-1) sum over a d = m, 0 <= b < d of                    *)
(*                d^-k (<a> f)((a z + b) / d).                               *)
(*                                                                           *)
(* This is the operator T_m on the forms on Gamma_1(n), the functions in     *)
(* modular_forms k (congruence_subgroup_1 n). Equations between functions    *)
(* hold on the upper half-plane; "f is invariant under Gamma_1(n)" means     *)
(* modular_slash k g f z = f z for g in Gamma_1(n) and z in upper_halfplane; *)
(* the level n is arbitrary unless ~(n = 0) is assumed, and the index m is   *)
(* assumed not to be 0 where this is needed. Dirichlet characters are those  *)
(* of 100/dirichlet.ml, and a(l) stands for the q-coefficient                *)
(* qcoefficient (&1) f l.                                                    *)
(*                                                                           *)
(* Basics:                                                                   *)
(*   HECKE_OPERATOR_LEVEL_ADD, _SUB, _CMUL, _NEG, _VSUM, _0, _EQ: T_m is     *)
(*     linear, and T_m f depends only on the values of f on the upper        *)
(*     half-plane (for all functions f).                                     *)
(*   HECKE_OPERATOR_LEVEL_1, HECKE_OPERATOR_LEVEL_LEVEL_ONE: T_1 f = f for f *)
(*     invariant under Gamma_1(n), and for n = 1 the operator is             *)
(*     hecke_operator m k on functions invariant under the modular group.    *)
(*   HECKE_OPERATOR_LEVEL_PRIME, _PRIME_DIVIDES: for a prime p,              *)
(*     (T_p f)(z) = (1/p) sum over b < p of f((z + b) / p)                   *)
(*                  + p^(k-1) (<p> f)(p z),                                  *)
(*     where the second term vanishes if p divides n (the operator U_p).     *)
(*                                                                           *)
(* The matrices behind T_m are the integer matrices x of determinant m with  *)
(* n dividing x$2$1 and x$1$1 == 1 (mod n):                                  *)
(*   HECKE_MATRICES_LEVEL_MUL, _EXISTS, _DECOMPOSITION: these are the        *)
(*     products h g of an element h of Gamma_0(n) and a matrix g of          *)
(*     hecke_matrices m with h$2$2 == g$1$1 (mod n), and g is unique (as h   *)
(*     is, by HECKE_MATRICES_UNIQUE).                                        *)
(*   HECKE_MATRICES_LEVEL_COSETS: so for any choice of s g in Gamma_0(n)     *)
(*     with lower right entry congruent to g$1$1, every such x is in the     *)
(*     coset under Gamma_1(n) of (s g) g for exactly one g with g$1$1        *)
(*     coprime to n.                                                         *)
(*   HECKE_MATRICES_LEVEL_LMUL, _RMUL, _CONJUGATION: the set of these x is   *)
(*     mapped to itself by multiplication with elements of Gamma_1(n) on     *)
(*     either side and by conjugation with elements of Gamma_0(n).           *)
(*   HECKE_MATRICES_LEVEL_PERMUTES: for x in Gamma_0(n) there is a           *)
(*     permutation p of the g in hecke_matrices m with g$1$1 coprime to n    *)
(*     such that g x = h (p g) with h in Gamma_0(n) and                      *)
(*     h$2$2 g$1$1 == (p g)$1$1 x$2$2 (mod n).                               *)
(*   HECKE_OPERATOR_LEVEL_SLASH, HECKE_OPERATOR_LEVEL_REPRESENTATIVES: for f *)
(*     invariant under Gamma_1(n), T_m f is m^(k-1) times the sum of the     *)
(*     slashes of f by the matrices (s g) g, and by the matrices of any set  *)
(*     of representatives of the cosets of the x under Gamma_1(n).           *)
(*                                                                           *)
(* The operators on the spaces:                                              *)
(*   MODULAR_SLASH_HECKE_OPERATOR_LEVEL: for x in Gamma_0(n) and f invariant *)
(*     under Gamma_1(n), the slash by x of T_m f is T_m of the slash of f.   *)
(*   HECKE_OPERATOR_LEVEL_INVARIANT, DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL:  *)
(*     so T_m f is invariant under Gamma_1(n), and T_m commutes with the     *)
(*     diamond operators.                                                    *)
(*   HECKE_OPERATOR_LEVEL_MODULAR_FORMS, _CUSP_FORMS,                        *)
(*   HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER, _CUSP_FORMS_CHARACTER,    *)
(*   HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CONGRUENCE_SUBGROUP_0 (and _CUSP_):  *)
(*     T_m maps the modular forms and the cusp forms on Gamma_1(n) to        *)
(*     themselves, and also the forms with a character c (any function c)    *)
(*     and the forms on Gamma_0(n).                                          *)
(*   HECKE_OPERATOR_LEVEL_CHARACTER, _CHARACTER_EXPLICIT,                    *)
(*   HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0: on forms with a Dirichlet   *)
(*     character c mod n, n > 0, the operator <a> in the definition is the   *)
(*     multiplication by c a, and on functions invariant under Gamma_0(n)    *)
(*     it is the identity for a coprime to n.                                *)
(*                                                                           *)
(* The q-expansion:                                                          *)
(*   HECKE_OPERATOR_LEVEL_QSERIES, QCOEFFICIENT_HECKE_OPERATOR_LEVEL: for a  *)
(*     form f on Gamma_1(n) the coefficient of index l of T_m f is the sum   *)
(*     over the common divisors d of m and l of d^(k-1) times the            *)
(*     coefficient of index (m DIV d) * (l DIV d) of <d> f.                  *)
(*   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER: for a form with a          *)
(*     Dirichlet character c this is general_hecke_coefficient of            *)
(*     Multivariate/hecke_sequences.ml with the weight \d. c d * d^(k-1),    *)
(*     which is completely multiplicative                                    *)
(*     (DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE); for the weight \d. d^(k-1) *)
(*     it is hecke_coefficient of level one (HECKE_COEFFICIENT_GENERAL).     *)
(*   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_AT_1, _PRIME, _PRIME_DIVIDES,         *)
(*   _PRIME_CHARACTER: the coefficient of index 1 of T_m f is a(m); that of  *)
(*     index l of T_p f is a(p l), plus c(p) p^(k-1) a(l DIV p) if p divides *)
(*     l, where the second term vanishes if p divides n.                     *)
(*                                                                           *)
(* Relations, on the forms on Gamma_1(n), n > 0 (the theorems named          *)
(* _CHARACTER are the same for forms with a Dirichlet character c, with the  *)
(* factor c d in place of the operator <d>):                                 *)
(*   HECKE_OPERATOR_LEVEL_MUL_COPRIME: T_m T_m' = T_(m m') for coprime m     *)
(*     and m';                                                               *)
(*   HECKE_OPERATOR_LEVEL_PRIME_POWER: T_p T_(p^r) = T_(p^(r+1)) +           *)
(*     p^(k-1) <p> T_(p^(r-1)) for a prime p and r >= 1, hence               *)
(*     T_(p^(r+1)) = T_p T_(p^r) and T_(p^r) = (T_p)^r for p dividing n      *)
(*     (HECKE_OPERATOR_LEVEL_PRIME_POWER_DIVIDES, _PRIME_POWER_ITER);        *)
(*   HECKE_OPERATOR_LEVEL_COMMUTE: T_m T_m' = T_m' T_m;                      *)
(*   HECKE_OPERATOR_LEVEL_MUL: T_m T_m' is the sum over the common divisors  *)
(*     d of m and m' of d^(k-1) <d> T_((m DIV d) * (m' DIV d)).              *)
(*                                                                           *)
(* Eigenforms, for a form f with a Dirichlet character c mod n, n > 0:       *)
(*   HECKE_EIGENFORM_LEVEL_QCOEFFICIENT, _QCOEFFICIENT_MUL: if a(1) = 1 and  *)
(*     T_m f = lam m f for all m, then lam m = a(m), a(m m') = a(m) a(m')    *)
(*     for coprime m and m', a(p^(r+2)) = a(p) a(p^(r+1)) -                  *)
(*     c(p) p^(k-1) a(p^r) for primes p, and a(m) a(m') is the sum over the  *)
(*     common divisors d of c(d) d^(k-1) a((m DIV d) * (m' DIV d)).          *)
(*   HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_COPRIME: the same for the indices    *)
(*     coprime to n if this is only assumed for the m coprime to n.          *)
(*   HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_PRIME_DIVIDES: for a prime p         *)
(*     dividing n and an eigenfunction f of T_p on Gamma_1(n) with a(1) = 1, *)
(*     a(p l) = a(p) a(l) for all l and a(p^r) = a(p)^r.                     *)
(*   HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT_EQ_0,                            *)
(*   HECKE_EIGENFUNCTION_LEVEL_EQ_0: an eigenfunction of all T_m on          *)
(*     Gamma_1(n) with a(1) = 0 has a(m) = 0 for all m > 0, so it is         *)
(*     constant, and it is 0 if it is a cusp form, or if the weight is not 0 *)
(*     and n > 0 (a constant is a form on Gamma_1(n) only if it is 0 or the  *)
(*     weight is 0: Modular/congruence_forms.ml).                            *)
(*                                                                           *)
(* Change of level, for f invariant under Gamma_1(n):                        *)
(*   HECKE_OPERATOR_LEVEL_MULTIPLE: the operator T_m of level n e agrees     *)
(*     with that of level n on f, for m coprime to e (as the operators <d>   *)
(*     of the two levels do for d coprime to n e:                            *)
(*     Modular/congruence_forms.ml).                                         *)
(*   HECKE_OPERATOR_LEVEL_DILATION: for m coprime to d, T_m of level n d     *)
(*     applied to f(d z) is (T_m f)(d z) with T_m of level n.                *)
(*   HECKE_OPERATOR_LEVEL_PRIME_MULTIPLE, _PRIME_DILATION: for a prime p and *)
(*     a multiple m of n and of p, T_p of level n is the sum of T_p of level *)
(*     m (the operator U_p) and of p^(k-1) (<p> f)(p z); and T_p of a level  *)
(*     divisible by n p takes f(p z) to f.                                   *)
(*                                                                           *)
(* The Euler product and the modules of forms:                               *)
(*   HECKE_EIGENFORM_LEVEL_EULER_PRODUCT, _COPRIME, _BOUND: for an eigenform *)
(*     as above, where the Dirichlet series of the a(m) converges absolutely *)
(*     (for Re s > j + 1 if the a(m) are O(m^j)), its sum is the limit of    *)
(*     the products over the primes p <= i of                                *)
(*     1 / (1 - a(p) / p^s + c(p) p^(k-1) / p^(2 s)); the same for the       *)
(*     primes not dividing n and the indices coprime to n.                   *)
(*   MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL (and _CUSP_FORMS): the map     *)
(*     that takes f to the restriction of T_m f to the upper half-plane is   *)
(*     an endomorphism of the modules of forms on Gamma_1(n) of              *)
(*     Modular/modular_spaces.ml.                                            *)
(*                                                                           *)
(* Representatives:                                                          *)
(*   HECKE_MATRICES_LEVEL_REPRESENTATIVES: for m > 0 the cosets under        *)
(*     Gamma_1(n) of the matrices x behind T_m (determinant m, n dividing    *)
(*     x$2$1, x$1$1 == 1 (mod n)) have a finite set of representatives.      *)
(*                                                                           *)
(* The operators U_q = T_q of level n for q dividing n, and descent, for     *)
(* forms with a Dirichlet character c mod n, n > 0 (c' induces c if c' is a  *)
(* character mod n DIV q that agrees with c on the numbers coprime to n):    *)
(*   HECKE_OPERATOR_LEVEL_LOWER_MODULAR_FORMS_CHARACTER,                     *)
(*   HECKE_OPERATOR_LEVEL_LOWER_CUSP_FORMS_CHARACTER: if q^2 divides n and c *)
(*     is induced by c' mod n DIV q, then U_q maps the forms of level n with *)
(*     character c to forms of level n DIV q with character c'.              *)
(*   HECKE_OPERATOR_LEVEL_PRIME_DIVIDES_SLASH: for a prime p dividing n and  *)
(*     f invariant under Gamma_1(n), U_p f is p^(k-1) times the sum over     *)
(*     b < p of the slashes of f by the matrices with the rows (1,b), (0,p). *)
(*   CONGRUENCE_SUBGROUP_0_UPPER_TRIANGULAR_MUL,                             *)
(*   CONGRUENCE_SUBGROUP_0_UPPER_TRIANGULAR_MUL_ALT: for a prime q and x in  *)
(*     Gamma_0(l), (1,b; 0,q) x = h (1,b'; 0,q) with h in Gamma_0(l q) and   *)
(*     h$2$2 == x$2$2 (mod l), for suitable b and b'; and if x$2$1 = l, then *)
(*     h$2$2 can be any number coprime to q and congruent to x$2$2 mod l.    *)
(*   HECKE_OPERATOR_LEVEL_DESCENT_EQ,                                        *)
(*   HECKE_OPERATOR_LEVEL_DESCENT_MODULAR_FORMS_CHARACTER,                   *)
(*   HECKE_OPERATOR_LEVEL_DESCENT_CUSP_FORMS_CHARACTER: if q is a prime      *)
(*     dividing n and a(m) = 0 for all m not divisible by q, then            *)
(*     f(z) = (U_q f)(q z) (for every form f on Gamma_1(n)), U_q f is a form *)
(*     of level n DIV q with character c' if c' induces c, and U_q f         *)
(*     vanishes if c is induced by no character mod n DIV q.                 *)
(*   MODULAR_FORMS_CHARACTER_COPRIME_PART,                                   *)
(*   CUSP_FORMS_CHARACTER_COPRIME_PART:                                      *)
(*     for a finite set s of primes dividing n there is a form of level n    *)
(*     times the product of s, with character c, whose coefficients are      *)
(*     a(m) at the m divisible by no prime of s and 0 elsewhere.             *)
(*   HECKE_OPERATOR_LEVEL_MUL_PRIME_DIVIDES,                                 *)
(*   HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT: for a prime p dividing n,       *)
(*     T_p T_m = T_(p m) for all m > 0, on the forms on Gamma_1(n); and if   *)
(*     T_m f = lam f for such a form, then a(m) = lam a(1).                  *)
(*                                                                           *)
(* Method. An element h of Gamma_0(n) acts on a function invariant under     *)
(* Gamma_1(n) as the diamond operator of its lower right entry, so the term  *)
(* of g in T_m f is the slash of f by h g for any such h with                *)
(* h$2$2 == g$1$1 (mod n). Right multiplication by x in Gamma_0(n) permutes  *)
(* the matrices g up to such factors on the left (the permutation is that of *)
(* HECKE_MATRICES_PERMUTES for level one, and the congruences are checked    *)
(* on the entries), which gives the invariance of T_m f and the commutation  *)
(* with the diamond operators. The conditions at the cusps hold for each     *)
(* term by the general slash MODULAR_SLASH_MODULAR_FORMS of                  *)
(* Modular/subgroup_forms.ml. The q-expansion is computed as in level one    *)
(* (QSERIES_HECKE_ROW of Modular/hecke.ml). The relations are proved first   *)
(* on the forms with a Dirichlet character, where they are the relations of  *)
(* Multivariate/hecke_sequences.ml for the q-coefficients and a series has   *)
(* only one sum, and then on all forms on Gamma_1(n) by the decomposition    *)
(* into forms with characters of Modular/congruence_forms.ml                 *)
(* (MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CHARACTER_INDUCT). The statements on *)
(* eigenforms are those on eigen-sequences of hecke_sequences.ml. The        *)
(* statements and proofs here follow Diamond and Shurman, A First Course in  *)
(* Modular Forms, sections 5.2 and 5.3.                                      *)
(* ========================================================================= *)

needs "Modular/congruence_forms.ml";;
needs "Multivariate/hecke_sequences.ml";;
needs "100/dirichlet_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The operator T_m of level n and weight k. In the sum over the matrices    *)
(* with the rows (a,b), (0,d) of hecke_matrices m the terms with a not       *)
(* coprime to n vanish.                                                      *)
(* ------------------------------------------------------------------------- *)

let hecke_operator_level = new_definition
 `hecke_operator_level n m (k:int) (f:complex->complex) =
        \z. complex_zpow (Cx(&m)) (k - &1) *
            vsum (hecke_matrices m)
                 (\g. modular_slash k g
                        (diamond_operator n k (num_of_int(g$1$1)) f) z)`;;

let HECKE_OPERATOR_LEVEL = prove
 (`!n m k f z.
        hecke_operator_level n m k f z =
        complex_zpow (Cx(&m)) (k - &1) *
        vsum (hecke_matrices m)
             (\g. modular_slash k g
                    (diamond_operator n k (num_of_int(g$1$1)) f) z)`,
  REWRITE_TAC[hecke_operator_level]);;

let HECKE_OPERATOR_LEVEL_COPRIME = prove
 (`!n m k f z.
        hecke_operator_level n m k f z =
        complex_zpow (Cx(&m)) (k - &1) *
        vsum {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)}
             (\g. modular_slash k g
                    (diamond_operator n k (num_of_int(g$1$1)) f) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_operator_level] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [GSYM(CONJUNCT2(MATCH_MP HECKE_MATRICES_NUM_OF_INT th))]) THEN
  SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; MODULAR_SLASH_0; COMPLEX_VEC_0]);;

let HECKE_OPERATOR_LEVEL_EXPLICIT = prove
 (`!n m k f z.
        ~(m = 0)
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum {a | a divides m}
                 (\a. vsum {b | b < m DIV a}
                           (\b. diamond_operator n k a f
                                  ((Cx(&a) * z + Cx(&b)) / Cx(&(m DIV a)))) /
                      complex_zpow (Cx(&(m DIV a))) k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[hecke_operator_level; VSUM_HECKE_MATRICES] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM;
              MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th; complex_div] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Linearity, and dependence only on the values on the upper half-plane (no  *)
(* invariance of f is needed for this, since the diamond operator is the     *)
(* slash by one fixed matrix).                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_0 = prove
 (`!n m k. hecke_operator_level n m k (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[hecke_operator_level; DIAMOND_OPERATOR_0; MODULAR_SLASH_0] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

let HECKE_OPERATOR_LEVEL_ADD = prove
 (`!n m k f1 f2.
        ~(m = 0)
        ==> hecke_operator_level n m k (\z. f1 z + f2 z) =
            \z. hecke_operator_level n m k f1 z +
                hecke_operator_level n m k f2 z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_operator_level; DIAMOND_OPERATOR_ADD; MODULAR_SLASH_ADD;
              FUN_EQ_THM] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_HECKE_MATRICES; COMPLEX_ADD_LDISTRIB]);;

let HECKE_OPERATOR_LEVEL_SUB = prove
 (`!n m k f1 f2.
        ~(m = 0)
        ==> hecke_operator_level n m k (\z. f1 z - f2 z) =
            \z. hecke_operator_level n m k f1 z -
                hecke_operator_level n m k f2 z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_operator_level; DIAMOND_OPERATOR_SUB; MODULAR_SLASH_SUB;
              FUN_EQ_THM] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[VSUM_SUB; FINITE_HECKE_MATRICES; COMPLEX_SUB_LDISTRIB]);;

let HECKE_OPERATOR_LEVEL_CMUL = prove
 (`!n m k c f.
        ~(m = 0)
        ==> hecke_operator_level n m k (\z. c * f z) =
            \z. c * hecke_operator_level n m k f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_operator_level; DIAMOND_OPERATOR_CMUL; MODULAR_SLASH_CMUL;
              FUN_EQ_THM] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKE_OPERATOR_LEVEL_NEG = prove
 (`!n m k f.
        hecke_operator_level n m k (\z. --(f z)) =
        \z. --(hecke_operator_level n m k f z)`,
  REWRITE_TAC[hecke_operator_level; DIAMOND_OPERATOR_NEG;
              MODULAR_SLASH_NEGATION; FUN_EQ_THM] THEN
  REWRITE_TAC[ETA_AX; VSUM_NEG; COMPLEX_MUL_RNEG]);;

let HECKE_OPERATOR_LEVEL_VSUM = prove
 (`!n m k (f:A->complex->complex) s.
        ~(m = 0) /\ FINITE s
        ==> hecke_operator_level n m k (\z. vsum s (\i. f i z)) =
            \z. vsum s (\i. hecke_operator_level n m k (f i) z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[hecke_operator_level; DIAMOND_OPERATOR_VSUM;
               MODULAR_SLASH_VSUM; FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES]);;

let HECKE_OPERATOR_LEVEL_EQ = prove
 (`!n m k f f' z.
        ~(m = 0) /\ (!w. w IN upper_halfplane ==> f' w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k f' z = hecke_operator_level n m k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator_level] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[modular_slash] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

let HOLOMORPHIC_ON_HECKE_OPERATOR_LEVEL = prove
 (`!n m k f.
        ~(m = 0) /\ f holomorphic_on upper_halfplane
        ==> hecke_operator_level n m k f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator_level] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_DIAMOND_OPERATOR] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* T_1 is the identity on functions invariant under Gamma_1(n); for n = 1    *)
(* the operators are those of level one; and the formula for a prime index   *)
(* p: T_p f is the sum of U_p f and p^(k-1) (<p> f)(p z), where the second   *)
(* term vanishes if p divides n.                                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_1 = prove
 (`!n k f z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n 1 k f z = f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_operator_level; HECKE_MATRICES_1; VSUM_SING;
              MODULAR_SLASH_ID; COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT;
              NUM_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_1 THEN ASM_REWRITE_TAC[]);;

let HECKE_OPERATOR_LEVEL_LEVEL_ONE = prove
 (`!m k f z.
        ~(m = 0) /\
        (!g w. g IN group_carrier modular_group /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level 1 m k f z = hecke_operator m k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator_level; hecke_operator] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN
  DISCH_TAC THEN REWRITE_TAC[modular_slash] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0 THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUPS_LEVEL_ONE; COPRIME_1] THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

let HECKE_OPERATOR_LEVEL_PRIME = prove
 (`!n p k f z.
        prime p /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n p k f z =
            vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))) / Cx(&p) +
            complex_zpow (Cx(&p)) (k - &1) *
            diamond_operator n k p f (Cx(&p) * z)`,
  let lemma = prove
   (`!p k s. ~(p = 0)
             ==> complex_zpow (Cx(&p)) (k - &1) *
                 s / complex_zpow (Cx(&p)) k =
                 s / Cx(&p)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; CX_INJ; REAL_OF_NUM_EQ;
                 COMPLEX_ZPOW_1] THEN
    SUBGOAL_THEN
     `~(Cx(&p) = Cx(&0)) /\ ~(complex_zpow (Cx(&p)) k = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_EXPLICIT] THEN
  SUBGOAL_THEN `{a | a divides p} = {1,p}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[prime; DIVIDES_1; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `{b:num | b < 1} = {0}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
               NOT_IN_EMPTY; DIV_1; DIV_REFL; VSUM_SING] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_RID; COMPLEX_ZPOW_ONE;
              COMPLEX_DIV_1; COMPLEX_MUL_LID; COMPLEX_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[lemma] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC DIAMOND_OPERATOR_1 THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_CX;
                  REAL_ADD_RID] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE]);;

let HECKE_OPERATOR_LEVEL_PRIME_DIVIDES = prove
 (`!n p k f z.
        prime p /\ p divides n /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n p k f z =
            vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))) / Cx(&p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_PRIME] THEN
  SUBGOAL_THEN `~coprime(p:num,n)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `p = 1` (fun th -> ASM_MESON_TAC[th; PRIME_1]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(p:num,n)`; `(p:num) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; COMPLEX_MUL_RZERO;
                 COMPLEX_ADD_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The matrices behind T_m: the integer matrices x of determinant m with     *)
(* n dividing x$2$1 and x$1$1 == 1 (mod n). A product h g of an element h of *)
(* the modular group and a matrix g of hecke_matrices m is of this kind iff  *)
(* h is in Gamma_0(n) with lower right entry congruent to g$1$1 mod n; every *)
(* such x is such a product, with unique h and g; so for any choice of       *)
(* elements s g of Gamma_0(n) with lower right entry congruent to g$1$1, the *)
(* matrices (s g) g, for the g with g$1$1 coprime to n, represent the cosets *)
(* of these matrices under Gamma_1(n).                                       *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_LEVEL_MUL = prove
 (`!n m h g.
        ~(m = 0) /\ h IN group_carrier modular_group /\ g IN hecke_matrices m
        ==> (&n divides (ring_matrix_mul integer_ring h g)$2$1 /\
             ((ring_matrix_mul integer_ring h g)$1$1 == &1) (mod &n) <=>
             h IN congruence_subgroup_0 n /\ (h$2$2 == g$1$1) (mod &n))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`;
    `a:int`; `b:int`; `c:int`; `d:int`] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IN_MODULAR_GROUP_MAT2; IN_HECKE_MATRICES_MAT2;
               INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT;
               IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
  UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INTEGER_RULE);;

let HECKE_MATRICES_LEVEL_EXISTS = prove
 (`!n m x.
        ~(m = 0) /\ ring_matrix_det integer_ring x = &m /\
        &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
        ==> ?h g. h IN congruence_subgroup_0 n /\ g IN hecke_matrices m /\
                  (h$2$2 == g$1$1) (mod &n) /\
                  x = ring_matrix_mul integer_ring h g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `x:int^2^2`] HECKE_MATRICES_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:int^2^2` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:int^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `h:int^2^2`; `g:int^2^2`]
    HECKE_MATRICES_LEVEL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let HECKE_MATRICES_LEVEL_DECOMPOSITION = prove
 (`!n m x.
        ~(m = 0) /\ ring_matrix_det integer_ring x = &m /\
        &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
        ==> ?!g. g IN hecke_matrices m /\
                 ?h. h IN congruence_subgroup_0 n /\
                     (h$2$2 == g$1$1) (mod &n) /\
                     x = ring_matrix_mul integer_ring h g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`n:num`; `m:num`; `x:int^2^2`]
      HECKE_MATRICES_LEVEL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `g':int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL
     [`m:num`; `h:int^2^2`; `h':int^2^2`; `g:int^2^2`; `g':int^2^2`]
     HECKE_MATRICES_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; SIMP_TAC[]]]);;

let HECKE_MATRICES_LEVEL_COSETS = prove
 (`!n m s x.
        ~(m = 0) /\
        (!g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
             ==> s g IN congruence_subgroup_0 n /\
                 ((s g)$2$2 == g$1$1) (mod &n)) /\
        ring_matrix_det integer_ring x = &m /\
        &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
        ==> ?!g. g IN hecke_matrices m /\ coprime(g$1$1,&n) /\
                 ?h. h IN congruence_subgroup_1 n /\
                     x = ring_matrix_mul integer_ring h
                           (ring_matrix_mul integer_ring (s g) g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`n:num`; `m:num`; `x:int^2^2`]
      HECKE_MATRICES_LEVEL_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:int^2^2`; `g:int^2^2`] THEN STRIP_TAC THEN
    EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime((g:int^2^2)$1$1,&n)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`n:num`; `h:int^2^2`] CONGRUENCE_SUBGROUP_0_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((h:int^2^2)$2$2 == (g:int^2^2)$1$1) (mod &n)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    EXISTS_TAC `group_div modular_group h ((s:int^2^2->int^2^2) g)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1] THEN
      MAP_EVERY UNDISCH_TAC
       [`((h:int^2^2)$2$2 == (g:int^2^2)$1$1) (mod &n)`;
        `(((s:int^2^2->int^2^2) g)$2$2 == (g:int^2^2)$1$1) (mod &n)`] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM MODULAR_GROUP_MUL; group_div] THEN
      SUBGOAL_THEN
       `h IN group_carrier modular_group /\
        (s:int^2^2->int^2^2) g IN group_carrier modular_group`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID]];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `g':int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC)))) THEN
    MP_TAC(SPECL
     [`m:num`;
      `group_mul modular_group h ((s:int^2^2->int^2^2) g)`;
      `group_mul modular_group h' ((s:int^2^2->int^2^2) g')`;
      `g:int^2^2`; `g':int^2^2`]
     HECKE_MATRICES_UNIQUE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_MUL; GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_CONGRUENCE_SUBGROUP_1];
      REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_CONGRUENCE_SUBGROUP_1];
      ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The set of these matrices is mapped to itself by multiplication with the  *)
(* elements of Gamma_1(n) on either side and by conjugation with the         *)
(* elements of Gamma_0(n).                                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_LEVEL_LMUL = prove
 (`!n m h x.
        h IN congruence_subgroup_1 n /\
        ring_matrix_det integer_ring x = &m /\
        &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
        ==> ring_matrix_det integer_ring
              (ring_matrix_mul integer_ring h x) = &m /\
            &n divides (ring_matrix_mul integer_ring h x)$2$1 /\
            ((ring_matrix_mul integer_ring h x)$1$1 == &1) (mod &n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; INTEGER_MATRIX_DET_MUL;
              INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[INT_MUL_LID] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let HECKE_MATRICES_LEVEL_RMUL = prove
 (`!n m h x.
        h IN congruence_subgroup_1 n /\
        ring_matrix_det integer_ring x = &m /\
        &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
        ==> ring_matrix_det integer_ring
              (ring_matrix_mul integer_ring x h) = &m /\
            &n divides (ring_matrix_mul integer_ring x h)$2$1 /\
            ((ring_matrix_mul integer_ring x h)$1$1 == &1) (mod &n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; INTEGER_MATRIX_DET_MUL;
              INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[INT_MUL_RID] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let HECKE_MATRICES_LEVEL_CONJUGATION = prove
 (`!n m h x.
        h IN congruence_subgroup_0 n /\
        ring_matrix_det integer_ring x = &m /\
        &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
        ==> ?x'. ring_matrix_det integer_ring x' = &m /\
                 &n divides x'$2$1 /\ (x'$1$1 == &1) (mod &n) /\
                 ring_matrix_mul integer_ring x h =
                 ring_matrix_mul integer_ring h x'`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`;
    `a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `ring_mat2 (s * (a * p + b * r) - q * (c * p + d * r))
              (s * (a * q + b * s) - q * (c * q + d * s))
              (p * (c * p + d * r) - r * (a * p + b * r))
              (p * (c * q + d * s) - r * (a * q + b * s)):int^2^2` THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`p * s - q * r:int = &1`; `a * d - b * c:int = &m`] THEN
    CONV_TAC INT_RING;
    MAP_EVERY UNDISCH_TAC
     [`(&n:int) divides r`; `(&n:int) divides c`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`p * s - q * r:int = &1`; `(&n:int) divides r`; `(&n:int) divides c`;
      `(a:int == &1) (mod &n)`] THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Right multiplication by an element x of Gamma_0(n) permutes the matrices  *)
(* g of hecke_matrices m with g$1$1 coprime to n, up to left multiplication  *)
(* by elements h of Gamma_0(n), with control of the lower right entry of h.  *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_LEVEL_PERMUTES = prove
 (`!n m x.
        ~(m = 0) /\ x IN congruence_subgroup_0 n
        ==> ?p. p permutes {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)} /\
                !g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
                    ==> ?h. h IN congruence_subgroup_0 n /\
                            (h$2$2 * g$1$1 == (p g)$1$1 * x$2$2) (mod &n) /\
                            ring_matrix_mul integer_ring g x =
                            ring_matrix_mul integer_ring h (p g)`,
  let lemma = prove
   (`!n m x g h g'.
          ~(m = 0) /\ x IN congruence_subgroup_0 n /\
          g IN hecke_matrices m /\ h IN group_carrier modular_group /\
          g' IN hecke_matrices m /\
          ring_matrix_mul integer_ring g x = ring_matrix_mul integer_ring h g'
          ==> (coprime(g'$1$1,&n) <=> coprime(g$1$1,&n)) /\
              (coprime(g$1$1,&n)
               ==> h IN congruence_subgroup_0 n /\
                   (h$2$2 * g$1$1 == g'$1$1 * x$2$2) (mod &n))`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_HECKE_MATRICES_MAT2;
                 IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ;
                 RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`x1:int`; `x2:int`; `x3:int`; `x4:int`;
      `a:int`; `b:int`; `c:int`; `d:int`;
      `h1:int`; `h2:int`; `h3:int`; `h4:int`;
      `a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN
    UNDISCH_THEN `c:int = &0` SUBST_ALL_TAC THEN
    UNDISCH_THEN `c':int = &0` SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID]) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`x1 * x4 - x2 * x3:int = &1`; `(&n:int) divides x3`;
      `h1 * h4 - h2 * h3:int = &1`;
      `a * x1 + b * x3:int = h1 * a'`; `d * x3:int = h3 * a'`] THEN
    CONV_TAC INTEGER_RULE) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `x:int^2^2`] HECKE_MATRICES_PERMUTES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g. g IN hecke_matrices m
        ==> (p:int^2^2->int^2^2) g IN hecke_matrices m /\
            (coprime((p g)$1$1,&n) <=> coprime(g$1$1,&n)) /\
            (coprime(g$1$1,&n)
             ==> ?h. h IN congruence_subgroup_0 n /\
                     (h$2$2 * g$1$1 == (p g)$1$1 * x$2$2) (mod &n) /\
                     ring_matrix_mul integer_ring g x =
                     ring_matrix_mul integer_ring h (p g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `x:int^2^2`; `g:int^2^2`; `h:int^2^2`;
      `(p:int^2^2->int^2^2) g`] lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN EXISTS_TAC `h:int^2^2` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\g. if g IN hecke_matrices m /\ coprime(g$1$1,&n)
        then (p:int^2^2->int^2^2) g else g` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) PERMUTES_FINITE_INJECTIVE o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `hecke_matrices m` THEN
      ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`g:int^2^2`; `g':int^2^2`] THEN
      STRIP_TAC THEN UNDISCH_TAC
       `(if g IN hecke_matrices m /\ coprime(g$1$1,&n)
         then (p:int^2^2->int^2^2) g else g) =
        (if g' IN hecke_matrices m /\ coprime(g'$1$1,&n)
         then p g' else g')` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[PERMUTES_INJECTIVE]];
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slash by an element x of Gamma_0(n) commutes with T_m on functions    *)
(* invariant under Gamma_1(n): the terms of T_m f are permuted. Hence T_m f  *)
(* is again invariant under Gamma_1(n), T_m commutes with the diamond        *)
(* operators, and T_m f is a sum over representatives of the cosets.         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_HECKE_OPERATOR_LEVEL = prove
 (`!n m k f x z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        x IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> modular_slash k x (hecke_operator_level n m k f) z =
            hecke_operator_level n m k (modular_slash k x f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {g:int^2^2 | g IN hecke_matrices m /\ coprime(g$1$1,&n)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_HECKE_MATRICES]; ALL_TAC] THEN
  ABBREV_TAC
   `s = {g:int^2^2 | g IN hecke_matrices m /\ coprime(g$1$1,&n)}` THEN
  SUBGOAL_THEN
   `!g. g IN s <=> g IN hecke_matrices m /\ coprime((g:int^2^2)$1$1,&n)`
  ASSUME_TAC THENL [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. hecke_operator_level n m k f =
        \z. complex_zpow (Cx(&m)) (k - &1) *
            vsum s (\g. modular_slash k g
                         (diamond_operator n k (num_of_int(g$1$1)) f) z)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[FUN_EQ_THM; HECKE_OPERATOR_LEVEL_COPRIME];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_CMUL; MODULAR_SLASH_VSUM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ETA_AX] THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `x:int^2^2`]
    HECKE_MATRICES_LEVEL_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `vsum s ((\g. modular_slash k g
                  (diamond_operator n k (num_of_int(g$1$1))
                     (modular_slash k x f)) z) o
            (p:int^2^2->int^2^2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_INJECTION THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(p:int^2^2->int^2^2) g IN s` MP_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  UNDISCH_TAC `(g:int^2^2) IN s` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `g' = (p:int^2^2->int^2^2) g` THEN
  SUBGOAL_THEN
   `coprime(num_of_int((g:int^2^2)$1$1),n) /\
    coprime(num_of_int((g':int^2^2)$1$1),n) /\
    &(num_of_int((g:int^2^2)$1$1)):int = g$1$1 /\
    &(num_of_int((g':int^2^2)$1$1)):int = g'$1$1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HECKE_MATRICES_NUM_OF_INT]; ALL_TAC] THEN
  ABBREV_TAC `a = num_of_int((g:int^2^2)$1$1)` THEN
  ABBREV_TAC `a' = num_of_int((g':int^2^2)$1$1)` THEN
  MP_TAC(SPECL [`n:num`; `a':num`] DIAMOND_OPERATOR) THEN
  MP_TAC(SPECL [`n:num`; `a:num`] DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:int^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\ h IN group_carrier modular_group /\
    s1 IN group_carrier modular_group /\ s2 IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (g:int^2^2) /\
    &0 < ring_matrix_det integer_ring (g':int^2^2) /\
    &0 < ring_matrix_det integer_ring (x:int^2^2) /\
    &0 < ring_matrix_det integer_ring (h:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `g IN hecke_matrices m` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      UNDISCH_TAC `g' IN hecke_matrices m` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      UNDISCH_TAC `x IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
      UNDISCH_TAC `h IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `x:int^2^2`; `modular_slash k s1 f`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`k:int`; `h:int^2^2`; `g':int^2^2`; `modular_slash k s1 f`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC `w = fractional_linear g' z` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `s1:int^2^2`; `h:int^2^2`; `f:complex->complex`; `w:complex`]
   MODULAR_SLASH_MUL_MODULAR) THEN
  MP_TAC(SPECL
   [`k:int`; `x:int^2^2`; `s2:int^2^2`; `f:complex->complex`; `w:complex`]
   MODULAR_SLASH_MUL_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MODULAR_SLASH_CONGRUENCE_SUBGROUP_0_EQ THEN
  EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[IN_SUBGROUP_MUL; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  MP_TAC(SPECL [`n:num`; `s1:int^2^2`; `h:int^2^2`]
    CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
  MP_TAC(SPECL [`n:num`; `x:int^2^2`; `s2:int^2^2`]
    CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC I [IMP_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o CONJUNCT2)) THEN
  MAP_EVERY UNDISCH_TAC
   [`((s1:int^2^2)$2$2 == (g:int^2^2)$1$1) (mod &n)`;
    `((s2:int^2^2)$2$2 == (g':int^2^2)$1$1) (mod &n)`;
    `((h:int^2^2)$2$2 * (g:int^2^2)$1$1 == (g':int^2^2)$1$1 * (x:int^2^2)$2$2)
     (mod &n)`] THEN
  CONV_TAC INTEGER_RULE);;

let HECKE_OPERATOR_LEVEL_INVARIANT = prove
 (`!n m k f.
        ~(m = 0) /\
        (!g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
                  ==> modular_slash k g (hecke_operator_level n m k f) z =
                      hecke_operator_level n m k f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `g:int^2^2`;
    `z:complex`] MODULAR_SLASH_HECKE_OPERATOR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[]);;

let DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL = prove
 (`!n m k d f z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator n k d (hecke_operator_level n m k f) z =
            hecke_operator_level n m k (diamond_operator n k d f) z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC o
      MATCH_MP DIAMOND_OPERATOR) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_SLASH_HECKE_OPERATOR_LEVEL THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; HECKE_OPERATOR_LEVEL_0]]);;

let HECKE_OPERATOR_LEVEL_SLASH = prove
 (`!n m k s f z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        (!g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
             ==> s g IN congruence_subgroup_0 n /\
                 ((s g)$2$2 == g$1$1) (mod &n)) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)}
                 (\g. modular_slash k
                        (ring_matrix_mul integer_ring (s g) g) f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HECKE_OPERATOR_LEVEL_COPRIME] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (g:int^2^2) /\
    &0 < ring_matrix_det integer_ring ((s:int^2^2->int^2^2) g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `g IN hecke_matrices m` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      SUBGOAL_THEN
       `ring_matrix_det integer_ring ((s:int^2^2->int^2^2) g) = &1`
      SUBST1_TAC THENL
       [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP];
        CONV_TAC INT_REDUCE_CONV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL] THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [CONJUNCT1(MATCH_MP HECKE_MATRICES_NUM_OF_INT th)]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T_m as a sum over any set r of representatives of the cosets under        *)
(* Gamma_1(n) of the matrices x of determinant m with n dividing x$2$1 and   *)
(* x$1$1 == 1 (mod n).                                                       *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_REPRESENTATIVES = prove
 (`!n m k r f z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        (!x. x IN r
             ==> ring_matrix_det integer_ring x = &m /\
                 &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)) /\
        (!x. ring_matrix_det integer_ring x = &m /\
             &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
             ==> ?!y. y IN r /\
                      ?h. h IN congruence_subgroup_1 n /\
                          x = ring_matrix_mul integer_ring h y) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum r (\x. modular_slash k x f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (CONJUNCTS_THEN2 (LABEL_TAC "*")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!h y. h IN congruence_subgroup_1 n /\ y IN r
          ==> modular_slash k (ring_matrix_mul integer_ring h y) f z =
              modular_slash k y f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 < ring_matrix_det integer_ring (h:int^2^2) /\
      &0 < ring_matrix_det integer_ring (y:int^2^2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `ring_matrix_det integer_ring (h:int^2^2) = &1`
        SUBST1_TAC THENL
         [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_1; IN_MODULAR_GROUP];
          CONV_TAC INT_REDUCE_CONV];
        USE_THEN "r" (MP_TAC o SPEC `y:int^2^2`) THEN
        ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_SLASH_MUL] THEN
    GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. !g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
            ==> s g IN congruence_subgroup_0 n /\
                ((s g)$2$2 == g$1$1) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `(g:int^2^2)$1$1`]
      CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    SIMP_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `s:int^2^2->int^2^2`; `f:complex->complex`;
    `z:complex`] HECKE_OPERATOR_LEVEL_SLASH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
        ==> (s:int^2^2->int^2^2) g IN group_carrier modular_group /\
            ring_matrix_det integer_ring
              (ring_matrix_mul integer_ring (s g) g) = &m /\
            &n divides (ring_matrix_mul integer_ring (s g) g)$2$1 /\
            ((ring_matrix_mul integer_ring (s g) g)$1$1 == &1) (mod &n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(s:int^2^2->int^2^2) g IN group_carrier modular_group`
    ASSUME_TAC THENL [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[HECKE_MATRICES_LEVEL_MUL; INTEGER_MATRIX_DET_MUL] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    UNDISCH_TAC `(s:int^2^2->int^2^2) g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. !g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
            ==> q g IN r /\
                ?h. h IN congruence_subgroup_1 n /\
                    ring_matrix_mul integer_ring (s g) g =
                    ring_matrix_mul integer_ring h (q g)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "*" (MP_TAC o SPEC
     `ring_matrix_mul integer_ring ((s:int^2^2->int^2^2) g) g`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y h. g IN hecke_matrices m /\ coprime(g$1$1,&n) /\ y IN r /\
            h IN congruence_subgroup_1 n /\
            ring_matrix_mul integer_ring (s g) g =
            ring_matrix_mul integer_ring h y
            ==> (q:int^2^2->int^2^2) g = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "*" (MP_TAC o SPEC
     `ring_matrix_mul integer_ring ((s:int^2^2->int^2^2) g) g`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `h':int^2^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `h:int^2^2` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL THEN EXISTS_TAC `q:int^2^2->int^2^2` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `!g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
          ==> (q:int^2^2->int^2^2) g IN r /\
              ?h. h IN congruence_subgroup_1 n /\
                  ring_matrix_mul integer_ring (s g) g =
                  ring_matrix_mul integer_ring h (q g)` THEN
    DISCH_THEN(MP_TAC o SPEC `g:int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [USE_THEN "r" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`n:num`; `m:num`; `y:int^2^2`]
      HECKE_MATRICES_LEVEL_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:int^2^2`; `g:int^2^2`] THEN STRIP_TAC THEN
    EXISTS_TAC `g:int^2^2` THEN
    SUBGOAL_THEN `coprime((g:int^2^2)$1$1,&n)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`n:num`; `h:int^2^2`] CONGRUENCE_SUBGROUP_0_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((h:int^2^2)$2$2 == (g:int^2^2)$1$1) (mod &n)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `group_div modular_group ((s:int^2^2->int^2^2) g) h` THEN
    UNDISCH_TAC
     `!g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
          ==> (s:int^2^2->int^2^2) g IN congruence_subgroup_0 n /\
              ((s g)$2$2 == g$1$1) (mod &n)` THEN
    DISCH_THEN(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `h IN group_carrier modular_group /\
      (s:int^2^2->int^2^2) g IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1] THEN
      MAP_EVERY UNDISCH_TAC
       [`((h:int^2^2)$2$2 == (g:int^2^2)$1$1) (mod &n)`;
        `(((s:int^2^2->int^2^2) g)$2$2 == (g:int^2^2)$1$1) (mod &n)`] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM MODULAR_GROUP_MUL; group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID]];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `g':int^2^2`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `!g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
          ==> (q:int^2^2->int^2^2) g IN r /\
              ?h. h IN congruence_subgroup_1 n /\
                  ring_matrix_mul integer_ring (s g) g =
                  ring_matrix_mul integer_ring h (q g)` THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `g':int^2^2` th) THEN MP_TAC(SPEC `g:int^2^2` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `!g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
          ==> (s:int^2^2->int^2^2) g IN group_carrier modular_group /\
              ring_matrix_det integer_ring
                (ring_matrix_mul integer_ring (s g) g) = &m /\
              &n divides (ring_matrix_mul integer_ring (s g) g)$2$1 /\
              ((ring_matrix_mul integer_ring (s g) g)$1$1 == &1) (mod &n)` THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `g':int^2^2` th) THEN MP_TAC(SPEC `g:int^2^2` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `h IN group_carrier modular_group /\
      h' IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_1]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`m:num`; `(s:int^2^2->int^2^2) g`;
      `group_mul modular_group h
         (group_mul modular_group (group_inv modular_group h')
                                  ((s:int^2^2->int^2^2) g'))`;
      `g:int^2^2`; `g':int^2^2`] HECKE_MATRICES_UNIQUE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_MUL; GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC; GSYM MODULAR_GROUP_MUL] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV; MODULAR_GROUP_ID] THEN
    REWRITE_TAC[MODULAR_GROUP_MUL; INTEGER_MATRIX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* T_m maps the modular forms and the cusp forms on Gamma_1(n) to            *)
(* themselves: the conditions at the cusps hold for each term, a slash by a  *)
(* matrix of positive determinant.                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MODULAR_FORMS = prove
 (`!n m k f.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> hecke_operator_level n m k f IN
            modular_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_operator_level n m k f IN modular_forms k {}`
  MP_TAC THENL
   [REWRITE_TAC[hecke_operator_level] THEN
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS; EMPTY_SUBSET;
                 NOT_IN_EMPTY] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    REWRITE_TAC[IN_MODULAR_FORMS; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN
    ASM_REWRITE_TAC[]]);;

let HECKE_OPERATOR_LEVEL_CUSP_FORMS = prove
 (`!n m k f.
        ~(m = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> hecke_operator_level n m k f IN
            cusp_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_operator_level n m k f IN cusp_forms k {}`
  MP_TAC THENL
   [REWRITE_TAC[hecke_operator_level] THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS; EMPTY_SUBSET;
                 NOT_IN_EMPTY] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    REWRITE_TAC[IN_CUSP_FORMS; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CUSP_FORMS]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* T_m maps the forms with character c to themselves (for all n and all      *)
(* functions c), in particular the forms on Gamma_0(n). On forms with a      *)
(* Dirichlet character c mod n, n > 0, the diamond operators in the          *)
(* definition are the multiplications by the values of c.                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER = prove
 (`!n m k c f.
        ~(m = 0) /\ f IN modular_forms_character k n c
        ==> hecke_operator_level n m k f IN modular_forms_character k n c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `g:int^2^2`;
    `z:complex`] MODULAR_SLASH_HECKE_OPERATOR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `hecke_operator_level n m k
      (\w. c(num_of_int((g:int^2^2)$2$2 rem &n)) * f w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL]]);;

let HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER = prove
 (`!n m k c f.
        ~(m = 0) /\ f IN cusp_forms_character k n c
        ==> hecke_operator_level n m k f IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER;
           HECKE_OPERATOR_LEVEL_CUSP_FORMS]);;

let HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CONGRUENCE_SUBGROUP_0 = prove
 (`!n m k f.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_0 n)
        ==> hecke_operator_level n m k f IN
            modular_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `f IN modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CONGRUENCE_SUBGROUPS_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`]
    HECKE_OPERATOR_LEVEL_MODULAR_FORMS) THEN
  ASM_REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `g:int^2^2`;
    `z:complex`] MODULAR_SLASH_HECKE_OPERATOR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[]);;

let HECKE_OPERATOR_LEVEL_CUSP_FORMS_CONGRUENCE_SUBGROUP_0 = prove
 (`!n m k f.
        ~(m = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n)
        ==> hecke_operator_level n m k f IN
            cusp_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN cusp_forms k (congruence_subgroup_1 n) /\
    f IN modular_forms k (congruence_subgroup_0 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET; SUBSET;
                  CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`]
    HECKE_OPERATOR_LEVEL_CUSP_FORMS) THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`]
    HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CONGRUENCE_SUBGROUP_0) THEN
  ASM_REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN SIMP_TAC[]);;

let HECKE_OPERATOR_LEVEL_CHARACTER = prove
 (`!n m k c f z.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum (hecke_matrices m)
                 (\g. c(num_of_int(g$1$1)) * modular_slash k g f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator_level] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN
  DISCH_TAC THEN
  REWRITE_TAC[modular_slash; complex_div; COMPLEX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

let HECKE_OPERATOR_LEVEL_CHARACTER_EXPLICIT = prove
 (`!n m k c f z.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum {a | a divides m}
                 (\a. c a *
                      vsum {b | b < m DIV a}
                           (\b. f((Cx(&a) * z + Cx(&b)) / Cx(&(m DIV a)))) /
                      complex_zpow (Cx(&(m DIV a))) k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_EXPLICIT] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(m DIV a = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a divides m` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    UNDISCH_TAC `~(m = 0)` THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `m DIV a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (BINOP_CONV o TOP_DEPTH_CONV) [complex_div] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN
  ASM_REWRITE_TAC[GSYM complex_div] THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
              REAL_ADD_RID] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE]);;

let HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0 = prove
 (`!n m k f z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_0 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)}
                 (\g. modular_slash k g f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HECKE_OPERATOR_LEVEL_COPRIME] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[modular_slash] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0 THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_REWRITE_TAC
     [CONJUNCT2(MATCH_MP HECKE_MATRICES_NUM_OF_INT th)]);
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of T_m f. If for every divisor a of m the function <a> f  *)
(* is the sum of the series with the coefficients u a j on the upper         *)
(* half-plane, then T_m f is the sum of the series with the coefficients     *)
(*                                                                           *)
(*   sum over the common divisors d of m and l of                            *)
(*   d^(k-1) u d ((m DIV d) * (l DIV d)).                                    *)
(*                                                                           *)
(* For forms with a Dirichlet character c this is general_hecke_coefficient  *)
(* with the weight \d. c d * d^(k-1) applied to the coefficients of f.       *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_QSERIES = prove
 (`!n m k f (u:num->num->complex).
        ~(m = 0) /\
        (!a w. a divides m /\ w IN upper_halfplane
               ==> ((\j. u a j * nome (&1) w pow j) sums
                    diamond_operator n k a f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\l. vsum {d | d divides m /\ d divides l}
                               (\d. complex_zpow (Cx(&d)) (k - &1) *
                                    u d ((m DIV d) * (l DIV d))) *
                          nome (&1) z pow l) sums
                     hecke_operator_level n m k f z) (from 0)`,
  let lemma = prove
   (`!a d k. ~(d = 0)
             ==> complex_zpow (Cx(&(a * d))) (k - &1) *
                 inv(complex_zpow (Cx(&d)) k) * Cx(&d) =
                 complex_zpow (Cx(&a)) (k - &1)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_ZPOW_MUL] THEN
    SUBGOAL_THEN
     `complex_zpow (Cx(&d)) k = complex_zpow (Cx(&d)) (k - &1) * Cx(&d)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [INT_ARITH `k:int = (k - &1) + &1`] THEN
      ASM_SIMP_TAC[COMPLEX_ZPOW_ADD; CX_INJ; REAL_OF_NUM_EQ;
                   COMPLEX_ZPOW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(Cx(&d) = Cx(&0)) /\
      ~(complex_zpow (Cx(&d)) (k - &1) = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_EXPLICIT; GSYM VSUM_COMPLEX_LMUL;
               FINITE_DIVISORS] THEN
  SUBGOAL_THEN
   `!l. vsum {d | d divides m /\ d divides l}
             (\d. complex_zpow (Cx(&d)) (k - &1) *
                  (u:num->num->complex) d ((m DIV d) * (l DIV d))) *
        nome (&1) z pow l =
        vsum {a | a divides m}
             (\a. if a divides l
                  then complex_zpow (Cx(&a)) (k - &1) *
                       u a ((m DIV a) * (l DIV a)) * nome (&1) z pow l
                  else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM VSUM_RESTRICT_SET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_VSUM_FINITE THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(m DIV a = 0) /\ a * m DIV a = m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a divides m` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    UNDISCH_TAC `~(m = 0)` THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `m DIV a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\l. if a divides l
        then (\j. complex_zpow (Cx(&a)) (k - &1) *
                  (u:num->num->complex) a (m DIV a * j) *
                  nome (&1) z pow (a * j)) (l DIV a)
        else vec 0` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:num) divides l` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    DISCH_THEN(SUBST1_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [MATCH_MP SERIES_DILATION (ASSUME `~(a = 0)`)] THEN
  MP_TAC(ISPECL
   [`a:num`; `m DIV a`; `diamond_operator n k a f`;
    `(u:num->num->complex) a`; `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `complex_zpow (Cx(&m)) (k - &1) *
    inv(complex_zpow (Cx(&(m DIV a))) k)` o
   MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(SPECL [`a:num`; `m DIV a`; `k:int`] lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC]]);;

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL = prove
 (`!n m k f l.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (hecke_operator_level n m k f) l =
            vsum {d | d divides m /\ d divides l}
                 (\d. complex_zpow (Cx(&d)) (k - &1) *
                      qcoefficient (&1) (diamond_operator n k d f)
                                   ((m DIV d) * (l DIV d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `hecke_operator_level n m k f`;
    `\l. vsum {d | d divides m /\ d divides l}
              (\d. complex_zpow (Cx(&d)) (k - &1) *
                   qcoefficient (&1) (diamond_operator n k d f)
                                ((m DIV d) * (l DIV d)))`;
    `&0`] QCOEFFICIENT_UNIQUE) THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[]
     (ISPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`;
              `\a. qcoefficient (&1) (diamond_operator n k a f)`]
       HECKE_OPERATOR_LEVEL_QSERIES)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES) THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER = prove
 (`!n m k c f.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\
        f IN modular_forms_character k n c
        ==> qcoefficient (&1) (hecke_operator_level n m k f) =
            general_hecke_coefficient
              (\d. c d * complex_zpow (Cx(&d)) (k - &1)) m
              (qcoefficient (&1) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:num` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL;
               general_hecke_coefficient] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `d:num`; `f:complex->complex`;
    `m DIV d * l DIV d`] QCOEFFICIENT_DIAMOND_OPERATOR_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Particular coefficients: the coefficient of index 1 of T_m f is that of   *)
(* index m of f, and the coefficients of T_p f for a prime p.                *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL_AT_1 = prove
 (`!n m k f.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (hecke_operator_level n m k f) 1 =
            qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL] THEN
  SUBGOAL_THEN `{d | d divides m /\ d divides 1} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; DIVIDES_ONE] THEN
    MESON_TAC[DIVIDES_1];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES; COMPLEX_ZPOW_ONE;
              COMPLEX_MUL_LID] THEN
  AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_1 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN ASM_REWRITE_TAC[]);;

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME = prove
 (`!n p k f l.
        prime p /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (hecke_operator_level n p k f) l =
            qcoefficient (&1) f (p * l) +
            (if p divides l
             then complex_zpow (Cx(&p)) (k - &1) *
                  qcoefficient (&1) (diamond_operator n k p f) (l DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL] THEN
  SUBGOAL_THEN
   `{d | d divides p /\ d divides l} = if p divides l then {1,p} else {1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[prime; DIVIDES_1; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (diamond_operator n k 1 f) = qcoefficient (&1) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
           NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[DIV_1; DIV_REFL] THEN
  REWRITE_TAC[MULT_CLAUSES; COMPLEX_VEC_0; COMPLEX_ADD_RID;
              COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]);;

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES = prove
 (`!n p k f l.
        prime p /\ p divides n /\
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (hecke_operator_level n p k f) l =
            qcoefficient (&1) f (p * l)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME] THEN
  SUBGOAL_THEN `~coprime(p:num,n)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `p = 1` (fun th -> ASM_MESON_TAC[th; PRIME_1]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(p:num,n)`; `(p:num) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; QCOEFFICIENT_CONST;
               REAL_LT_01] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COND_ID; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The weight \d. c d * d^(k-1) is completely multiplicative for a Dirichlet *)
(* character c (the statement is the hypothesis on the weight in             *)
(* Multivariate/hecke_sequences.ml with the weight written out), and for the *)
(* trivial weight general_hecke_coefficient is hecke_coefficient of level    *)
(* one.                                                                      *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE = prove
 (`!n c k.
        dirichlet_character n c
        ==> c 1 * complex_zpow (Cx(&1)) k = Cx(&1) /\
            (!a b. c(a * b) * complex_zpow (Cx(&(a * b))) k =
                   (c a * complex_zpow (Cx(&a)) k) *
                   (c b * complex_zpow (Cx(&b)) k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th;
                MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
  REWRITE_TAC[COMPLEX_ZPOW_ONE; GSYM REAL_OF_NUM_MUL; CX_MUL;
              COMPLEX_ZPOW_MUL; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKE_COEFFICIENT_GENERAL = prove
 (`!m k c. hecke_coefficient m k c =
           general_hecke_coefficient
             (\d. complex_zpow (Cx(&d)) (k - &1)) m c`,
  REWRITE_TAC[FUN_EQ_THM; hecke_coefficient; general_hecke_coefficient]);;

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_CHARACTER = prove
 (`!n p k c f l.
        ~(n = 0) /\ dirichlet_character n c /\ prime p /\
        f IN modular_forms_character k n c
        ==> qcoefficient (&1) (hecke_operator_level n p k f) l =
            qcoefficient (&1) f (p * l) +
            (if p divides l
             then c p * complex_zpow (Cx(&p)) (k - &1) *
                  qcoefficient (&1) f (l DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `p:num`; `qcoefficient (&1) f`; `l:num`]
   GENERAL_HECKE_COEFFICIENT_PRIME) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Relations on forms with a Dirichlet character c mod n, n > 0. There T_m   *)
(* acts on the q-coefficients by general_hecke_coefficient with the weight   *)
(* \d. c d * d^(k-1), so the relations between these operators on sequences  *)
(* give relations between the T_m, since a series has only one sum.          *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES = prove
 (`!n m k c f.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\
        f IN modular_forms_character k n c
        ==> !z. z IN upper_halfplane
                ==> ((\l. general_hecke_coefficient
                            (\d. c d * complex_zpow (Cx(&d)) (k - &1)) m
                            (qcoefficient (&1) f) l *
                          nome (&1) z pow l) sums
                     hecke_operator_level n m k f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `c:num->complex`; `f:complex->complex`]
   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS THEN
  ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]);;

let HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES_COMPOSE = prove
 (`!n m m' k c f.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\ ~(m' = 0) /\
        f IN modular_forms_character k n c
        ==> !z. z IN upper_halfplane
                ==> ((\l. general_hecke_coefficient
                            (\d. c d * complex_zpow (Cx(&d)) (k - &1)) m
                            (general_hecke_coefficient
                              (\d. c d * complex_zpow (Cx(&d)) (k - &1)) m'
                              (qcoefficient (&1) f)) l *
                          nome (&1) z pow l) sums
                     hecke_operator_level n m k
                       (hecke_operator_level n m' k f) z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m':num`; `k:int`; `c:num->complex`; `f:complex->complex`]
   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER]);;

let HECKE_OPERATOR_LEVEL_MUL_COPRIME_CHARACTER = prove
 (`!n m m' k c f z.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\ ~(m' = 0) /\
        coprime(m,m') /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (hecke_operator_level n m' k f) z =
            hecke_operator_level n (m * m') k f z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `m':num`; `k:int`; `c:num->complex`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `m:num`; `m':num`; `qcoefficient (&1) f`]
   GENERAL_HECKE_COEFFICIENT_MUL_COPRIME) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m * m':num`; `k:int`; `c:num->complex`; `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES) THEN
  ASM_SIMP_TAC[MULT_EQ_0]);;

let HECKE_OPERATOR_LEVEL_PRIME_POWER_CHARACTER = prove
 (`!n p r k c f z.
        ~(n = 0) /\ dirichlet_character n c /\ prime p /\ 1 <= r /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> hecke_operator_level n p k
              (hecke_operator_level n (p EXP r) k f) z =
            hecke_operator_level n (p EXP (r + 1)) k f z +
            c p * complex_zpow (Cx(&p)) (k - &1) *
            hecke_operator_level n (p EXP (r - 1)) k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(SPECL
   [`n:num`; `p:num`; `p EXP r`; `k:int`; `c:num->complex`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES_COMPOSE) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `p:num`; `r:num`; `qcoefficient (&1) f`]
   GENERAL_HECKE_COEFFICIENT_PRIME_POWER_RECURSION) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES) THEN
  ASM_REWRITE_TAC[EXP_EQ_0]);;

let HECKE_OPERATOR_LEVEL_COMMUTE_CHARACTER = prove
 (`!n m m' k c f z.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\ ~(m' = 0) /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (hecke_operator_level n m' k f) z =
            hecke_operator_level n m' k (hecke_operator_level n m k f) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `m':num`; `k:int`; `c:num->complex`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `m:num`; `m':num`; `qcoefficient (&1) f`]
   GENERAL_HECKE_COEFFICIENT_COMMUTE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m':num`; `m:num`; `k:int`; `c:num->complex`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES_COMPOSE) THEN
  ASM_SIMP_TAC[]);;

let HECKE_OPERATOR_LEVEL_MUL_CHARACTER = prove
 (`!n m m' k c f z.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\ ~(m' = 0) /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (hecke_operator_level n m' k f) z =
            vsum {d | d divides m /\ d divides m'}
                 (\d. c d * complex_zpow (Cx(&d)) (k - &1) *
                      hecke_operator_level n ((m DIV d) * (m' DIV d)) k f z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `m':num`; `k:int`; `c:num->complex`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `m:num`; `m':num`; `qcoefficient (&1) f`]
   GENERAL_HECKE_COEFFICIENT_MUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  MATCH_MP_TAC SERIES_VSUM_FINITE THEN
  ASM_REWRITE_TAC[FINITE_COMMON_DIVISORS_EQ; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    HECKE_OPERATOR_LEVEL_CHARACTER_QSERIES) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(d:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(d:num) divides m'` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The relations on all forms on Gamma_1(n), n > 0, by the decomposition     *)
(* into forms with characters: T_m T_m' = T_(m m') for coprime m and m',     *)
(* the recursion for the powers of a prime, commutativity, and the product   *)
(* formula. The value c d of the character becomes the diamond operator <d>. *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MUL_COPRIME = prove
 (`!n m m' k f z.
        ~(n = 0) /\ ~(m = 0) /\ ~(m' = 0) /\ coprime(m,m') /\
        f IN modular_forms k (congruence_subgroup_1 n) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (hecke_operator_level n m' k f) z =
            hecke_operator_level n (m * m') k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN
  SPEC_TAC(`z:complex`,`z:complex`) THEN
  UNDISCH_TAC `f IN modular_forms k (congruence_subgroup_1 n)` THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CHARACTER_INDUCT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:(num->complex)->complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM; FINITE_DIRICHLET_CHARACTERS;
                 MULT_EQ_0] THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MUL_COPRIME_CHARACTER THEN
    EXISTS_TAC `c:num->complex` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f':complex->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `hecke_operator_level n m k (hecke_operator_level n m' k f) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
      ASM_SIMP_TAC[MULT_EQ_0]]]);;

let HECKE_OPERATOR_LEVEL_PRIME_POWER = prove
 (`!n p r k f z.
        ~(n = 0) /\ prime p /\ 1 <= r /\
        f IN modular_forms k (congruence_subgroup_1 n) /\ z IN upper_halfplane
        ==> hecke_operator_level n p k
              (hecke_operator_level n (p EXP r) k f) z =
            hecke_operator_level n (p EXP (r + 1)) k f z +
            complex_zpow (Cx(&p)) (k - &1) *
            diamond_operator n k p
              (hecke_operator_level n (p EXP (r - 1)) k f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN
  SPEC_TAC(`z:complex`,`z:complex`) THEN
  UNDISCH_TAC `f IN modular_forms k (congruence_subgroup_1 n)` THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CHARACTER_INDUCT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:(num->complex)->complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM; DIAMOND_OPERATOR_VSUM;
                 FINITE_DIRICHLET_CHARACTERS; EXP_EQ_0] THEN
    REWRITE_TAC[ETA_AX] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
             FINITE_DIRICHLET_CHARACTERS] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`n:num`; `p:num`; `r:num`; `k:int`; `c:num->complex`;
      `(u:(num->complex)->complex->complex) c`; `z:complex`]
     HECKE_OPERATOR_LEVEL_PRIME_POWER_CHARACTER) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `c:num->complex`; `p:num`;
      `hecke_operator_level n (p EXP (r - 1)) k
         ((u:(num->complex)->complex->complex) c)`; `z:complex`]
     DIAMOND_OPERATOR_CHARACTER) THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER; EXP_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f':complex->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `hecke_operator_level n p k
        (hecke_operator_level n (p EXP r) k f) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
      ASM_SIMP_TAC[EXP_EQ_0];
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN BINOP_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[EXP_EQ_0];
        AP_TERM_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
        ASM_SIMP_TAC[EXP_EQ_0]]]]);;

let HECKE_OPERATOR_LEVEL_COMMUTE = prove
 (`!n m m' k f z.
        ~(n = 0) /\ ~(m = 0) /\ ~(m' = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (hecke_operator_level n m' k f) z =
            hecke_operator_level n m' k (hecke_operator_level n m k f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN
  SPEC_TAC(`z:complex`,`z:complex`) THEN
  UNDISCH_TAC `f IN modular_forms k (congruence_subgroup_1 n)` THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CHARACTER_INDUCT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:(num->complex)->complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM; FINITE_DIRICHLET_CHARACTERS] THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_COMMUTE_CHARACTER THEN
    EXISTS_TAC `c:num->complex` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f':complex->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `hecke_operator_level n m k (hecke_operator_level n m' k f) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
      ASM_SIMP_TAC[]]]);;

let HECKE_OPERATOR_LEVEL_MUL = prove
 (`!n m m' k f z.
        ~(n = 0) /\ ~(m = 0) /\ ~(m' = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (hecke_operator_level n m' k f) z =
            vsum {d | d divides m /\ d divides m'}
                 (\d. complex_zpow (Cx(&d)) (k - &1) *
                      diamond_operator n k d
                        (hecke_operator_level n
                           ((m DIV d) * (m' DIV d)) k f) z)`,
  let lemma = prove
   (`!m m' d. ~(m = 0) /\ ~(m' = 0) /\ d divides m /\ d divides m'
              ==> ~(m DIV d * m' DIV d = 0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q:num` SUBST1_TAC o REWRITE_RULE[divides])
       (X_CHOOSE_THEN `r:num` SUBST1_TAC o REWRITE_RULE[divides])))) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
    ASM_SIMP_TAC[DIV_MULT]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN
  SPEC_TAC(`z:complex`,`z:complex`) THEN
  UNDISCH_TAC `f IN modular_forms k (congruence_subgroup_1 n)` THEN
  SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
  MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CHARACTER_INDUCT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:(num->complex)->complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM; FINITE_DIRICHLET_CHARACTERS] THEN
    REWRITE_TAC[ETA_AX] THEN
    TRANS_TAC EQ_TRANS
     `vsum {d | d divides m /\ d divides m'}
           (\d. vsum {c | dirichlet_character n c}
                     (\c. complex_zpow (Cx(&d)) (k - &1) *
                          diamond_operator n k d
                            (hecke_operator_level n
                               ((m DIV d) * (m' DIV d)) k
                               ((u:(num->complex)->complex->complex) c))
                            z))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o rand o snd) THEN
      ASM_REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS;
                      FINITE_COMMON_DIVISORS_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL
       [`n:num`; `m:num`; `m':num`; `k:int`; `c:num->complex`;
        `(u:(num->complex)->complex->complex) c`; `z:complex`]
       HECKE_OPERATOR_LEVEL_MUL_CHARACTER) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL
       [`k:int`; `n:num`; `c:num->complex`; `d:num`;
        `hecke_operator_level n ((m DIV d) * (m' DIV d)) k
           ((u:(num->complex)->complex->complex) c)`; `z:complex`]
       DIAMOND_OPERATOR_CHARACTER) THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER; lemma] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM; DIAMOND_OPERATOR_VSUM;
                   FINITE_DIRICHLET_CHARACTERS; lemma] THEN
      REWRITE_TAC[ETA_AX] THEN
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS]];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `f':complex->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `hecke_operator_level n m k (hecke_operator_level n m' k f) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[lemma]]]);;

(* ------------------------------------------------------------------------- *)
(* For a prime p dividing n the diamond operator <p> is zero, so             *)
(* T_(p^(r+1)) = T_p T_(p^r), and T_(p^r) is the r-th power of T_p (the      *)
(* operator U_p).                                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_PRIME_POWER_DIVIDES = prove
 (`!n p r k f z.
        ~(n = 0) /\ prime p /\ p divides n /\
        f IN modular_forms k (congruence_subgroup_1 n) /\ z IN upper_halfplane
        ==> hecke_operator_level n (p EXP (r + 1)) k f z =
            hecke_operator_level n p k
              (hecke_operator_level n (p EXP r) k f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_CASES_TAC `r = 0` THENL
   [ASM_REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `p:num`; `r:num`; `k:int`; `f:complex->complex`; `z:complex`]
   HECKE_OPERATOR_LEVEL_PRIME_POWER) THEN
  ASM_SIMP_TAC[LE_1] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~coprime(p:num,n)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `p = 1` (fun th -> ASM_MESON_TAC[th; PRIME_1]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(p:num,n)`; `(p:num) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; COMPLEX_MUL_RZERO;
                 COMPLEX_ADD_RID]]);;

let HECKE_OPERATOR_LEVEL_PRIME_POWER_ITER = prove
 (`!n p r k f z.
        ~(n = 0) /\ prime p /\ p divides n /\
        f IN modular_forms k (congruence_subgroup_1 n) /\ z IN upper_halfplane
        ==> hecke_operator_level n (p EXP r) k f z =
            ITER r (hecke_operator_level n p k) f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`z:complex`; `r:num`] THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [REWRITE_TAC[EXP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ADD1] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_PRIME_POWER_DIVIDES] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Eigenforms. If T_m f = lam f for a form f with a Dirichlet character c    *)
(* mod n, then the operator of index m on sequences multiplies the sequence  *)
(* of the q-coefficients of f by lam. For a form that is an eigenfunction of *)
(* all T_m, with the coefficient 1 at the index 1, the eigenvalues are the   *)
(* coefficients, these are multiplicative and satisfy the recursion          *)
(* a(p^(r+2)) = a(p) a(p^(r+1)) - c(p) p^(k-1) a(p^r) and the product        *)
(* formula. The same holds for the indices coprime to n if f is only an      *)
(* eigenfunction of the T_m with m coprime to n. (For n = 1 these are the    *)
(* statements of Modular/hecke.ml.)                                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_EIGENFUNCTION_QCOEFFICIENT = prove
 (`!n m k c f lam.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\
        f IN modular_forms_character k n c /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n m k f z = lam * f z)
        ==> !l. general_hecke_coefficient
                  (\d. c d * complex_zpow (Cx(&d)) (k - &1)) m
                  (qcoefficient (&1) f) l =
                lam * qcoefficient (&1) f l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `c:num->complex`; `f:complex->complex`]
   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (hecke_operator_level n m k f) =
    qcoefficient (&1) (\z. lam * f z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]]);;

let HECKE_EIGENFORM_LEVEL_QCOEFFICIENT = prove
 (`!n k c f lam.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z)
        ==> (!m. ~(m = 0) ==> lam m = qcoefficient (&1) f m) /\
            (!m m'. coprime(m,m')
                    ==> qcoefficient (&1) f (m * m') =
                        qcoefficient (&1) f m * qcoefficient (&1) f m') /\
            (!p r. prime p
                   ==> qcoefficient (&1) f (p EXP (r + 2)) =
                       qcoefficient (&1) f p *
                       qcoefficient (&1) f (p EXP (r + 1)) -
                       c p * complex_zpow (Cx(&p)) (k - &1) *
                       qcoefficient (&1) f (p EXP r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `qcoefficient (&1) f`; `lam:num->complex`]
   GENERAL_HECKE_COEFFICIENT_EIGEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SPEC_TAC(`j:num`,`j:num`) THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EIGENFUNCTION_QCOEFFICIENT THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;

let HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_MUL = prove
 (`!n k c f lam.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z)
        ==> !m m'. ~(m = 0)
                   ==> qcoefficient (&1) f m * qcoefficient (&1) f m' =
                       vsum {d | d divides m /\ d divides m'}
                            (\d. c d * complex_zpow (Cx(&d)) (k - &1) *
                                 qcoefficient (&1) f
                                   ((m DIV d) * (m' DIV d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `lam:num->complex`] HECKE_EIGENFORM_LEVEL_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `(lam:num->complex) m`]
   HECKE_OPERATOR_LEVEL_EIGENFUNCTION_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o SPEC `m':num`) THEN
  REWRITE_TAC[general_hecke_coefficient; COMPLEX_MUL_ASSOC]);;

let HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_COPRIME = prove
 (`!n k c f lam.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z)
        ==> (!m. ~(m = 0) /\ coprime(m,n)
                 ==> lam m = qcoefficient (&1) f m) /\
            (!m m'. coprime(m,m') /\ coprime(m,n)
                    ==> qcoefficient (&1) f (m * m') =
                        qcoefficient (&1) f m * qcoefficient (&1) f m') /\
            (!p r. prime p /\ coprime(p,n)
                   ==> qcoefficient (&1) f (p EXP (r + 2)) =
                       qcoefficient (&1) f p *
                       qcoefficient (&1) f (p EXP (r + 1)) -
                       c p * complex_zpow (Cx(&p)) (k - &1) *
                       qcoefficient (&1) f (p EXP r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `n:num`; `qcoefficient (&1) f`; `lam:num->complex`]
   GENERAL_HECKE_COEFFICIENT_EIGEN_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SPEC_TAC(`j:num`,`j:num`) THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EIGENFUNCTION_QCOEFFICIENT THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* For a prime p dividing n the coefficients of T_p f are those of f of the  *)
(* indices p l, without a second term. So for an eigenfunction f of T_p on   *)
(* Gamma_1(n) with the coefficient 1 at the index 1, the eigenvalue is the   *)
(* coefficient a(p), a(p l) = a(p) a(l) for all l, and a(p^r) = a(p)^r.      *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_PRIME_DIVIDES = prove
 (`!n p k f lam.
        prime p /\ p divides n /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n p k f z = lam * f z)
        ==> lam = qcoefficient (&1) f p /\
            (!l. qcoefficient (&1) f (p * l) =
                 qcoefficient (&1) f p * qcoefficient (&1) f l) /\
            (!r. qcoefficient (&1) f (p EXP r) = qcoefficient (&1) f p pow r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. qcoefficient (&1) f (p * l) = lam * qcoefficient (&1) f l`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN
    MP_TAC(SPECL
     [`n:num`; `p:num`; `k:int`; `f:complex->complex`; `l:num`]
     QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (hecke_operator_level n p k f) =
      qcoefficient (&1) (\z. lam * f z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[EXP; complex_pow]]);;

(* ------------------------------------------------------------------------- *)
(* A constant function is a form on Gamma_1(n), n > 0, only for the weight 0 *)
(* or if it is 0. Hence an eigenfunction of all T_m whose coefficient at the *)
(* index 1 vanishes has no coefficients of positive index, is constant on    *)
(* the upper half-plane, and vanishes there if the weight is not 0 or if it  *)
(* is a cusp form.                                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT_EQ_0 = prove
 (`!n k f lam.
        f IN modular_forms k (congruence_subgroup_1 n) /\
        qcoefficient (&1) f 1 = Cx(&0) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z)
        ==> (!m. ~(m = 0) ==> qcoefficient (&1) f m = Cx(&0)) /\
            (!z. z IN upper_halfplane ==> f z = qcoefficient (&1) f 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`]
      QCOEFFICIENT_HECKE_OPERATOR_LEVEL_AT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (hecke_operator_level n m k f) =
      qcoefficient (&1) (\z. lam m * f z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 n`; `(lam:num->complex) m`;
        `f:complex->complex`; `1`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_MUL_RZERO]];
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    EXISTS_TAC `\j. qcoefficient (&1) f j * nome (&1) z pow j` THEN
    EXISTS_TAC `from 0` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\j. qcoefficient (&1) f j * nome (&1) z pow j) =
      (\j. (if j = 0 then qcoefficient (&1) f 0 else Cx(&0)) *
           nome (&1) z pow j)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[QSERIES_CONST]]]);;

let HECKE_EIGENFUNCTION_LEVEL_EQ_0 = prove
 (`!n k f lam.
        f IN modular_forms k (congruence_subgroup_1 n) /\
        (~(n = 0) /\ ~(k = &0) \/
         f IN cusp_forms k (congruence_subgroup_1 n)) /\
        qcoefficient (&1) f 1 = Cx(&0) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z)
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`; `lam:num->complex`]
    HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)`
   (fun th -> ASM_MESON_TAC[th]) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL [`k:int`; `n:num`; `qcoefficient (&1) f 0`]
      MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULAR_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]]);;

(* ------------------------------------------------------------------------- *)
(* Change of level. On functions invariant under Gamma_1(n) the diamond      *)
(* operators <d> of the level n e, for d coprime to n e, and the operators   *)
(* T_m of the level n e, for m coprime to e, agree with those of level n.    *)
(* For m coprime to d the operator T_m of level n d applied to f(d z) is     *)
(* (T_m f)(d z) with T_m of level n: in the sums over b the residues are     *)
(* permuted. For a prime p and a multiple m of n and of p, T_p of level n is *)
(* the sum of T_p of level m (the operator U_p) and of p^(k-1) (<p> f)(p z), *)
(* and T_p of a level divisible by n p takes f(p z) back to f.               *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MULTIPLE = prove
 (`!n e m k f z.
        ~(m = 0) /\ coprime(m,e) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level (n * e) m k f z =
            hecke_operator_level n m k f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_EXPLICIT] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(m DIV a = 0) /\ a * m DIV a = m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a divides m` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    UNDISCH_TAC `~(m = 0)` THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `m DIV a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a:num,e)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(m:num,e)` THEN UNDISCH_TAC `(a:num) divides m` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `coprime(a:num,n)` THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_MULTIPLE THEN
    ASM_REWRITE_TAC[COPRIME_RMUL] THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
                REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ;
                 GSYM IN_UPPER_HALFPLANE];
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; COPRIME_RMUL]]);;

let HECKE_OPERATOR_LEVEL_DILATION = prove
 (`!n d m k f z.
        ~(m = 0) /\ ~(d = 0) /\ coprime(m,d) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level (n * d) m k (\z. f(Cx(&d) * z)) z =
            hecke_operator_level n m k f (Cx(&d) * z)`,
  let lemma = prove
   (`!n k f d e y.
          (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
                 ==> modular_slash k g f w = f w) /\
          ~(e = 0) /\ coprime(d,e) /\ y IN upper_halfplane
          ==> vsum {b | b < e} (\b. f(y + Cx(&(d * b)) / Cx(&e))) =
              vsum {b | b < e} (\b. f(y + Cx(&b) / Cx(&e)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\b. (f:complex->complex)(y + Cx(&b) / Cx(&e))`;
      `\b. (d * b) MOD e`; `{b:num | b < e}`] VSUM_INJECTION) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF] THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`b:num`; `b':num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `e:num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(d * b) MOD e = (d * b') MOD e` THEN
      REWRITE_TAC[GSYM CONG] THEN UNDISCH_TAC `coprime(d:num,e)` THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_mat2 (&1) (&((d * b) DIV e)) (&0) (&1):int^2^2`;
      `y + Cx(&((d * b) MOD e)) / Cx(&e)`]) THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION;
                MODULAR_SLASH_TRANSLATION; int_of_num_th] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `y IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_DIV_CX; IM_CX] THEN
      REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_ADD_RID];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL [`d * b:num`; `e:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:num. Cx(&x)` o CONJUNCT1) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; CX_ADD;
                CX_MUL] THEN
    UNDISCH_TAC `~(e = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD) in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_EXPLICIT] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(m DIV a = 0) /\ a * m DIV a = m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a divides m` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    UNDISCH_TAC `~(m = 0)` THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `m DIV a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = m DIV a` THEN
  SUBGOAL_THEN `coprime(a:num,d) /\ coprime(d:num,e)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(m:num,d)` THEN EXPAND_TAC "m" THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. (Cx(&a) * z + Cx(&b)) / Cx(&e) IN upper_halfplane`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
                REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ;
                 GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_CASES_TAC `coprime(a:num,n)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~coprime(a:num,n * d)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_RMUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME]] THEN
  SUBGOAL_THEN `coprime(a:num,n * d)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_RMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_DILATION] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `diamond_operator n k a f`; `d:num`; `e:num`;
    `(Cx(&a) * Cx(&d) * z) / Cx(&e)`] lemma) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIAMOND_OPERATOR_INVARIANT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_MUL_CX] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ;
                   GSYM IN_UPPER_HALFPLANE]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `b:num` THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let HECKE_OPERATOR_LEVEL_PRIME_MULTIPLE = prove
 (`!n m p k f z.
        prime p /\ n divides m /\ p divides m /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n p k f z =
            hecke_operator_level m p k f z +
            complex_zpow (Cx(&p)) (k - &1) *
            diamond_operator n k p f (Cx(&p) * z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `p:num`; `k:int`; `f:complex->complex`; `z:complex`]
    HECKE_OPERATOR_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_PRIME_DIVIDES THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `n:num`] CONGRUENCE_SUBGROUP_1_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let HECKE_OPERATOR_LEVEL_PRIME_DILATION = prove
 (`!n m p k f z.
        prime p /\ n * p divides m /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level m p k (\z. f(Cx(&p) * z)) z = f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!b. (f:complex->complex)(z + Cx(&b)) = f z` ASSUME_TAC THENL
   [X_GEN_TAC `b:num` THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`ring_mat2 (&1) (&b) (&0) (&1):int^2^2`; `z:complex`]) THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION;
                MODULAR_SLASH_TRANSLATION; int_of_num_th] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `congruence_subgroup_1 (n * p)`;
    `ring_mat2 (&p) (&0) (&0) (&1):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_INVARIANT_SLASH) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2] THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ] THEN
  ANTS_TAC THENL [MESON_TAC[CONGRUENCE_SUBGROUP_1_DILATION]; DISCH_TAC] THEN
  MP_TAC(SPECL
   [`m:num`; `p:num`; `k:int`; `\z. (f:complex->complex)(Cx(&p) * z)`;
    `z:complex`] HECKE_OPERATOR_LEVEL_PRIME_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `n * p divides m` THEN CONV_TAC NUMBER_RULE;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`m:num`; `n * p:num`] CONGRUENCE_SUBGROUP_1_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_DIV_LMUL; CX_INJ; REAL_OF_NUM_EQ] THEN
  SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; COMPLEX_CMUL] THEN
  UNDISCH_TAC `~(p = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Euler product. If the Dirichlet series of the q-coefficients a(m) of  *)
(* a normalized eigenform with character c converges absolutely at s (as it  *)
(* does for Re s > j + 1 if the a(m) are O(m^j)), its sum is the limit of    *)
(* the products over the primes p <= i of                                    *)
(* 1 / (1 - a(p) / p^s + c(p) p^(k-1) / p^(2 s)).                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORM_LEVEL_EULER_PRODUCT = prove
 (`!n k c f lam s.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z) /\
        real_summable (from 1)
          (\m. norm(qcoefficient (&1) f m / Cx(&m) cpow s))
        ==> ((\i. cproduct {p | prime p /\ p <= i}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             (c p * complex_zpow (Cx(&p)) (k - &1)) /
                             Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1) (\m. qcoefficient (&1) f m / Cx(&m) cpow s))
            sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `qcoefficient (&1) f`; `lam:num->complex`; `s:complex`]
   GENERAL_HECKE_COEFFICIENT_EIGEN_EULER_PRODUCT) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SPEC_TAC(`j:num`,`j:num`) THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EIGENFUNCTION_QCOEFFICIENT THEN
  EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]);;

let HECKE_EIGENFORM_LEVEL_EULER_PRODUCT_COPRIME = prove
 (`!n k c f lam s.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z) /\
        real_summable (from 1)
          (\m. norm(qcoefficient (&1) f m / Cx(&m) cpow s))
        ==> ((\i. cproduct {p | prime p /\ p <= i /\ coprime(p,n)}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             (c p * complex_zpow (Cx(&p)) (k - &1)) /
                             Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1)
                   (\m. if coprime(m,n)
                        then qcoefficient (&1) f m / Cx(&m) cpow s
                        else Cx(&0)))
            sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_ZPOW_MULTIPLICATIVE) THEN
  MP_TAC(ISPECL
   [`\d. (c:num->complex) d * complex_zpow (Cx(&d)) (k - &1)`;
    `n:num`; `qcoefficient (&1) f`; `lam:num->complex`; `s:complex`]
   GENERAL_HECKE_COEFFICIENT_EIGEN_EULER_PRODUCT_COPRIME) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SPEC_TAC(`j:num`,`j:num`) THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EIGENFUNCTION_QCOEFFICIENT THEN
  EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]);;

let HECKE_EIGENFORM_LEVEL_EULER_PRODUCT_BOUND = prove
 (`!n k c f lam b j s.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z) /\
        (!m. 1 <= m ==> norm(qcoefficient (&1) f m) <= b * &m rpow j) /\
        j + &1 < Re s
        ==> ((\i. cproduct {p | prime p /\ p <= i}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             (c p * complex_zpow (Cx(&p)) (k - &1)) /
                             Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1) (\m. qcoefficient (&1) f m / Cx(&m) cpow s))
            sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_EIGENFORM_LEVEL_EULER_PRODUCT THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `lam:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC [`b:real`; `j:real`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operators as endomorphisms of the modules of forms on Gamma_1(n) of   *)
(* Modular/modular_spaces.ml: the map that takes f to the restriction of     *)
(* T_m f to the upper half-plane.                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_RESTRICTION = prove
 (`!n m k f z.
        ~(m = 0) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (RESTRICTION upper_halfplane f) z =
            hecke_operator_level n m k f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL = prove
 (`!n m k.
        ~(m = 0)
        ==> module_homomorphism complex_ring
             (modular_forms_module k (congruence_subgroup_1 n),
              modular_forms_module k (congruence_subgroup_1 n))
             (\f. RESTRICTION upper_halfplane (hecke_operator_level n m k f))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              MODULAR_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `hecke_operator_level n m k (f:complex->complex)` THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS; RESTRICTION_EXTENSION;
                 HECKE_OPERATOR_LEVEL_RESTRICTION];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_LEVEL_RESTRICTION;
                 HECKE_OPERATOR_LEVEL_ADD; ETA_AX];
    X_GEN_TAC `c:complex` THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_LEVEL_RESTRICTION;
                 HECKE_OPERATOR_LEVEL_CMUL; ETA_AX]]);;

let MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL_CUSP_FORMS = prove
 (`!n m k.
        ~(m = 0)
        ==> module_homomorphism complex_ring
             (cusp_forms_module k (congruence_subgroup_1 n),
              cusp_forms_module k (congruence_subgroup_1 n))
             (\f. RESTRICTION upper_halfplane (hecke_operator_level n m k f))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `hecke_operator_level n m k (f:complex->complex)` THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS; RESTRICTION_EXTENSION;
                 HECKE_OPERATOR_LEVEL_RESTRICTION];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_LEVEL_RESTRICTION;
                 HECKE_OPERATOR_LEVEL_ADD; ETA_AX];
    X_GEN_TAC `c:complex` THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_LEVEL_RESTRICTION;
                 HECKE_OPERATOR_LEVEL_CMUL; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The cosets under Gamma_1(n) of the matrices of determinant m with n       *)
(* dividing x$2$1 and x$1$1 == 1 (mod n), the matrices behind T_m, have a    *)
(* finite set of representatives.                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_LEVEL_REPRESENTATIVES = prove
 (`!n m. ~(m = 0)
         ==> ?r. FINITE r /\
                 (!x. x IN r
                      ==> ring_matrix_det integer_ring x = &m /\
                          &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)) /\
                 (!x. ring_matrix_det integer_ring x = &m /\
                      &n divides x$2$1 /\ (x$1$1 == &1) (mod &n)
                      ==> ?!y. y IN r /\
                               ?h. h IN congruence_subgroup_1 n /\
                                   x = ring_matrix_mul integer_ring h y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?s. !g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
            ==> s g IN congruence_subgroup_0 n /\
                ((s g)$2$2 == g$1$1) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `(g:int^2^2)$1$1`]
      CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    SIMP_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\g. ring_matrix_mul integer_ring ((s:int^2^2->int^2^2) g) g)
          {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; FINITE_HECKE_MATRICES] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(s:int^2^2->int^2^2) g IN group_carrier modular_group`
    ASSUME_TAC THENL [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[HECKE_MATRICES_LEVEL_MUL; INTEGER_MATRIX_DET_MUL] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    UNDISCH_TAC `(s:int^2^2->int^2^2) g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `s:int^2^2->int^2^2`; `x:int^2^2`]
    HECKE_MATRICES_LEVEL_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) (LABEL_TAC "u")) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_matrix_mul integer_ring ((s:int^2^2->int^2^2) g) g` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `g:int^2^2` THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`y1:int^2^2`; `y2:int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g1:int^2^2` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `h1:int^2^2` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g2:int^2^2` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `h2:int^2^2` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `g1:int^2^2 = g2` (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "u" MATCH_MP_TAC THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The operator U_q = hecke_operator_level n q k for q dividing n, on forms  *)
(* with character. If q^2 divides n and c agrees on the numbers coprime to n *)
(* with a character c' mod n DIV q, then U_q maps the forms of level n with  *)
(* character c to forms of level n DIV q with character c': for x in         *)
(* Gamma_0(n DIV q) the matrices g of hecke_matrices q with g$1$1 = 1 are    *)
(* permuted, g x = h (p g), with h in Gamma_0(n) and h$2$2 == x$2$2          *)
(* (mod n DIV q).                                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_LOWER_MODULAR_FORMS_CHARACTER = prove
 (`!k n q c c' f.
        ~(n = 0) /\ q * q divides n /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN modular_forms_character k n c
        ==> hecke_operator_level n q k f IN
            modular_forms_character k (n DIV q) c'`,
  let lemma0 = prove
   (`!l q g. ~(q = 0) /\ q divides l /\
             g IN hecke_matrices q /\ coprime(g$1$1,&l)
             ==> g$1$1 = &1`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_HECKE_MATRICES_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REWRITE_TAC[num_divides] THEN STRIP_TAC THEN
    MATCH_MP_TAC(INT_ARITH
     `&0 < a /\ (a = &1 \/ a = -- &1) ==> a:int = &1`) THEN
    ASM_REWRITE_TAC[GSYM INT_DIVIDES_ONE] THEN
    MAP_EVERY UNDISCH_TAC
     [`a * d:int = &q`; `(&q:int) divides &l`; `coprime(a:int,&l)`] THEN
    CONV_TAC INTEGER_RULE) in
  let lemma1 = prove
   (`!l q x g h g'.
        ~(q = 0) /\ x IN congruence_subgroup_0 l /\
        g IN hecke_matrices q /\ g$1$1 = &1 /\
        g' IN hecke_matrices q /\ g'$1$1 = &1 /\
        h IN congruence_subgroup_0 l /\
        (h$2$2 * g$1$1 == g'$1$1 * x$2$2) (mod &l) /\
        ring_matrix_mul integer_ring g x = ring_matrix_mul integer_ring h g'
        ==> h IN congruence_subgroup_0 (l * q) /\
            (h$2$2 == x$2$2) (mod &l)`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_HECKE_MATRICES_MAT2;
                 INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ;
                 RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`x1:int`; `x2:int`; `x3:int`; `x4:int`;
      `a:int`; `b:int`; `c:int`; `d:int`;
      `h1:int`; `h2:int`; `h3:int`; `h4:int`;
      `a':int`; `b':int`; `c':int`; `d':int`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`a:int = &1`; `a':int = &1`; `c:int = &0`; `c':int = &0`;
      `a * d:int = &q`; `(&l:int) divides x3`;
      `(h4 * a:int == a' * x4) (mod &l)`;
      `c * x1 + d * x3:int = h3 * a' + h4 * c'`] THEN
    CONV_TAC INTEGER_RULE) in
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?l. n = l * q /\ q divides l`
   (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THENL
   [UNDISCH_TAC `q * q divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
    EXISTS_TAC `q * e:num` THEN CONJ_TAC THENL [ARITH_TAC; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(l * q) DIV q = l` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms k (congruence_subgroup_1 (l * q))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 (l * q) /\ w IN upper_halfplane
          ==> modular_slash k g f w = f w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `f IN modular_forms k (congruence_subgroup_1 (l * q))` THEN
    SIMP_TAC[IN_MODULAR_FORMS];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_CHARACTER_FROM_SLASH THEN
  EXISTS_TAC `congruence_subgroup_1 (l * q)` THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `q:num`; `x:int^2^2`]
    HECKE_MATRICES_LEVEL_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `s = {g:int^2^2 | g IN hecke_matrices q /\ coprime(g$1$1,&l)}` THEN
  SUBGOAL_THEN
   `!g. g IN s <=> g IN hecke_matrices q /\ coprime((g:int^2^2)$1$1,&l)`
  ASSUME_TAC THENL [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:int^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_HECKE_MATRICES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> hecke_operator_level (l * q) q k f w =
            complex_zpow (Cx(&q)) (k - &1) *
            vsum s (\g. modular_slash k g f w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[HECKE_OPERATOR_LEVEL_COPRIME] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `{g:int^2^2 | g IN hecke_matrices q /\ coprime(g$1$1,&(l * q))} = s`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:int^2^2` THEN
      AP_TERM_TAC THEN UNDISCH_TAC `q divides l` THEN
      REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL] THEN
      SPEC_TAC(`(g:int^2^2)$1$1`,`a:int`) THEN GEN_TAC THEN DISCH_TAC THEN
      EQ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:num`; `q:num`; `g:int^2^2`] lemma0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[modular_slash; NUM_OF_INT_OF_NUM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_1 THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k x
      (\w. complex_zpow (Cx(&q)) (k - &1) *
           vsum s (\g. modular_slash k g f w)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_CMUL; MODULAR_SLASH_VSUM] THEN
  REWRITE_TAC[ETA_AX] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `a * b * c:complex = b * a * c`] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  TRANS_TAC EQ_TRANS
   `vsum s ((\g. c'(num_of_int((x:int^2^2)$2$2 rem &l)) *
                 modular_slash k g f z) o (p:int^2^2->int^2^2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_INJECTION THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(p:int^2^2->int^2^2) g IN s` MP_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  UNDISCH_TAC `(g:int^2^2) IN s` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o
    check (is_imp o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`l:num`; `q:num`; `g:int^2^2`] lemma0) THEN
  MP_TAC(SPECL [`l:num`; `q:num`; `(p:int^2^2->int^2^2) g`] lemma0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL
   [`l:num`; `q:num`; `x:int^2^2`; `g:int^2^2`; `h:int^2^2`;
    `(p:int^2^2->int^2^2) g`] lemma1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (g:int^2^2) /\
    &0 < ring_matrix_det integer_ring ((p:int^2^2->int^2^2) g) /\
    &0 < ring_matrix_det integer_ring (x:int^2^2) /\
    &0 < ring_matrix_det integer_ring (h:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `g IN hecke_matrices q` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      UNDISCH_TAC `(p:int^2^2->int^2^2) g IN hecke_matrices q` THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      UNDISCH_TAC `x IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
      SUBGOAL_THEN `h IN group_carrier modular_group` MP_TAC THENL
       [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0];
        SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `x:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`k:int`; `h:int^2^2`; `(p:int^2^2->int^2^2) g`; `f:complex->complex`;
    `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k ((p:int^2^2->int^2^2) g)
      (\w. c'(num_of_int((x:int^2^2)$2$2 rem &l)) * f w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CHARACTER_SLASH_INDUCED THEN
    MAP_EVERY EXISTS_TAC [`l * q:num`; `c:num->complex`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[MODULAR_SLASH_CMUL]]);;

let HECKE_OPERATOR_LEVEL_LOWER_CUSP_FORMS_CHARACTER = prove
 (`!k n q c c' f.
        ~(n = 0) /\ q * q divides n /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN cusp_forms_character k n c
        ==> hecke_operator_level n q k f IN
            cusp_forms_character k (n DIV q) c'`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `c:num->complex`; `c':num->complex`;
    `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_LOWER_MODULAR_FORMS_CHARACTER) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `hecke_operator_level n q k f IN cusp_forms k (congruence_subgroup_1 n)`
  MP_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS THEN
    ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Descent. For a prime p dividing n, U_p f is p^(k-1) times the sum over    *)
(* b < p of the slashes of f by the matrices with the rows (1,b), (0,p). If  *)
(* f is a form for Gamma_1(n) with a(m) = 0 for all m not divisible by q,    *)
(* then f(z) = (U_q f)(q z), and all these slashes of f are equal, also for  *)
(* arbitrary integers b. For x in Gamma_0(l), n = l q, the matrix            *)
(* (1,b; 0,q) x is h (1,b'; 0,q) with h in Gamma_0(n) and h$2$2 == x$2$2     *)
(* (mod l), for suitable b and b'; and if x$2$1 = l, then h$2$2 can be any   *)
(* number coprime to q and congruent to x$2$2 mod l. So U_q f transforms     *)
(* under x with c d for all d coprime to n and congruent to x$2$2 mod l.     *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_PRIME_DIVIDES_SLASH = prove
 (`!n p k f z.
        prime p /\ p divides n /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n p k f z =
            complex_zpow (Cx(&p)) (k - &1) *
            vsum {b | b < p}
                 (\b. modular_slash k (ring_mat2 (&1) (&b) (&0) (&p)) f z)`,
  let lemma = prove
   (`!p k s. ~(p = 0)
             ==> complex_zpow (Cx(&p)) (k - &1) *
                 s / complex_zpow (Cx(&p)) k =
                 s / Cx(&p)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; CX_INJ; REAL_OF_NUM_EQ;
                 COMPLEX_ZPOW_1] THEN
    SUBGOAL_THEN
     `~(Cx(&p) = Cx(&0)) /\ ~(complex_zpow (Cx(&p)) k = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_PRIME_DIVIDES] THEN
  REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
              COMPLEX_MUL_LID] THEN
  REWRITE_TAC[complex_div] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[GSYM complex_div] THEN ASM_SIMP_TAC[lemma]);;

let CONGRUENCE_SUBGROUP_0_UPPER_TRIANGULAR_MUL = prove
 (`!l q x.
        prime q /\ x IN congruence_subgroup_0 l
        ==> ?b b' h. h IN congruence_subgroup_0 (l * q) /\
                     (h$2$2 == x$2$2) (mod &l) /\
                     ring_matrix_mul integer_ring
                       (ring_mat2 (&1) b (&0) (&q)) x =
                     ring_matrix_mul integer_ring
                       h (ring_mat2 (&1) b' (&0) (&q))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`x1:int`; `x2:int`; `x3:int`; `x4:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?b:int. coprime(&q,x1 + b * x3)` (X_CHOOSE_TAC `b:int`)
  THENL
   [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME] THEN
    ASM_CASES_TAC `(&q:int) divides x1` THENL
     [EXISTS_TAC `&1:int` THEN REWRITE_TAC[INT_MUL_LID] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&q:int) divides &1` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(&q:int) divides x1`; `(&q:int) divides x1 + x3`;
          `x1 * x4 - x2 * x3:int = &1`] THEN
        CONV_TAC INTEGER_RULE;
        REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
        ASM_MESON_TAC[PRIME_1]];
      EXISTS_TAC `&0:int` THEN
      ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b':int. (&q:int) divides (x2 + b * x4) - (x1 + b * x3) * b'`
  MP_TAC THENL
   [UNDISCH_TAC `coprime(&q:int,x1 + b * x3)` THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`b':int`; `h2:int`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`b:int`; `b':int`;
    `ring_mat2 (x1 + b * x3) h2 (&q * x3) (x4 - x3 * b'):int^2^2`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN
  W(fun (_,w) ->
      if is_eq w then
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        CONV_TAC INT_RING
      else UNDISCH_TAC `(&l:int) divides x3` THEN CONV_TAC INTEGER_RULE));;

let CONGRUENCE_SUBGROUP_0_UPPER_TRIANGULAR_MUL_ALT = prove
 (`!l q x e.
        coprime(e,&q) /\ x IN congruence_subgroup_0 l /\ x$2$1 = &l /\
        (e == x$2$2) (mod &l)
        ==> ?b b' h. h IN congruence_subgroup_0 (l * q) /\ h$2$2 = e /\
                     ring_matrix_mul integer_ring
                       (ring_mat2 (&1) b (&0) (&q)) x =
                     ring_matrix_mul integer_ring
                       h (ring_mat2 (&1) b' (&0) (&q))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`x1:int`; `x2:int`; `x3:int`; `x4:int`; `e:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN UNDISCH_THEN `x3:int = &l` SUBST_ALL_TAC THEN
  SUBGOAL_THEN `?t:int. x4 - e = &l * t` (X_CHOOSE_TAC `t:int`) THENL
   [UNDISCH_TAC `(e:int == x4) (mod &l)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?b:int. (&q:int) divides (x2 - x1 * t) + b * e` MP_TAC THENL
   [UNDISCH_TAC `coprime(e:int,&q)` THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `h2:int`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`b:int`; `t:int`; `ring_mat2 (x1 + b * &l) h2 (&q * &l) e:int^2^2`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN
  W(fun (_,w) ->
      if is_eq w then
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        CONV_TAC INT_RING
      else CONV_TAC INTEGER_RULE));;

let HECKE_OPERATOR_LEVEL_DESCENT_EQ = prove
 (`!k n q f.
        prime q /\ q divides n /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        (!m. ~(q divides m) ==> qcoefficient (&1) f m = Cx(&0))
        ==> !z. z IN upper_halfplane
                ==> f z = hecke_operator_level n q k f (Cx(&q) * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 (n * q)`; `f:complex->complex`;
    `\z. hecke_operator_level n q k f (Cx(&q) * z)`]
   MODULAR_FORMS_EQ_QCOEFFICIENT) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `n * q:num`; `n:num`]
      MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    REWRITE_TAC[NUMBER_RULE `(n:num) divides n * q`] THEN ASM SET_TAC[];
    MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS];
    X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `q:num`;
      `hecke_operator_level n q k f`; `m:num`]
     QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 HECKE_OPERATOR_LEVEL_MODULAR_FORMS] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]]);;

let HECKE_OPERATOR_LEVEL_DESCENT_MODULAR_FORMS_CHARACTER = prove
 (`!k n q c f.
        ~(n = 0) /\ dirichlet_character n c /\ prime q /\ q divides n /\
        f IN modular_forms_character k n c /\
        (!m. ~(q divides m) ==> qcoefficient (&1) f m = Cx(&0))
        ==> (!c'. dirichlet_character (n DIV q) c' /\
                  (!j. coprime(j,n) ==> c j = c' j)
                  ==> hecke_operator_level n q k f IN
                      modular_forms_character k (n DIV q) c') /\
            (~(?c'. dirichlet_character (n DIV q) c' /\
                    !j. coprime(j,n) ==> c j = c' j)
             ==> !z. z IN upper_halfplane
                     ==> hecke_operator_level n q k f z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?l:num. n = l * q` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * q) DIV q = l` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms k (congruence_subgroup_1 (l * q))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> f z = hecke_operator_level (l * q) q k f (Cx(&q) * z)`
  MP_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_DESCENT_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_operator_level (l * q) q k f IN
    modular_forms_character k (l * q) c`
  MP_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`hecke_operator_level (l * q) q k f`,`u:complex->complex`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `u IN modular_forms k (congruence_subgroup_1 (l * q))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b w. w IN upper_halfplane
          ==> u w = complex_zpow (Cx(&q)) k *
                    modular_slash k (ring_mat2 (&1) b (&0) (&q)) f w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
                COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN `(w + Cx(real_of_int b)) / Cx(&q) IN upper_halfplane`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_CX;
                  REAL_ADD_RID] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; REAL_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `(w + Cx(real_of_int b)) / Cx(&q)` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COMPLEX_DIV_LMUL; CX_INJ; REAL_OF_NUM_EQ] THEN
    SUBGOAL_THEN `u(w + Cx(real_of_int b)) = (u:complex->complex) w`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`k:int`; `b:int`; `u:complex->complex`; `w:complex`]
        MODULAR_SLASH_TRANSLATION) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `u IN modular_forms k (congruence_subgroup_1 (l * q))` THEN
      REWRITE_TAC[IN_MODULAR_FORMS] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(complex_zpow (Cx(&q)) k = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x h b b' z.
        x IN congruence_subgroup_0 l /\
        h IN congruence_subgroup_0 (l * q) /\
        ring_matrix_mul integer_ring (ring_mat2 (&1) b (&0) (&q)) x =
        ring_matrix_mul integer_ring h (ring_mat2 (&1) b' (&0) (&q)) /\
        z IN upper_halfplane
        ==> modular_slash k x u z =
            c(num_of_int(h$2$2 rem &(l * q))) * u z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `x IN group_carrier modular_group /\ h IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < ring_matrix_det integer_ring (x:int^2^2) /\
      &0 < ring_matrix_det integer_ring (h:int^2^2) /\
      (!b. &0 < ring_matrix_det integer_ring
                  (ring_mat2 (&1) b (&0) (&q):int^2^2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `x IN group_carrier modular_group` THEN
        SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
        UNDISCH_TAC `h IN group_carrier modular_group` THEN
        SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
        REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_LID; INT_MUL_RZERO;
                    INT_SUB_RZERO; INT_OF_NUM_LT] THEN
        ASM_REWRITE_TAC[LT_NZ]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `modular_slash k x
        (\w. complex_zpow (Cx(&q)) k *
             modular_slash k (ring_mat2 (&1) b (&0) (&q)) f w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN
    MP_TAC(SPECL
     [`k:int`; `ring_mat2 (&1) b (&0) (&q):int^2^2`; `x:int^2^2`;
      `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL
     [`k:int`; `h:int^2^2`; `ring_mat2 (&1) b' (&0) (&q):int^2^2`;
      `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `complex_zpow (Cx(&q)) k *
      modular_slash k (ring_mat2 (&1) b' (&0) (&q))
        (\w. c(num_of_int((h:int^2^2)$2$2 rem &(l * q))) * f w) z` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC `f IN modular_forms_character k (l * q) c` THEN
      REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MODULAR_SLASH_CMUL] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`b':int`; `z:complex`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_CHARACTER_INDUCED THEN
  EXISTS_TAC `congruence_subgroup_1 (l * q)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`; `d:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `q:num`; `x:int^2^2`]
    CONGRUENCE_SUBGROUP_0_UPPER_TRIANGULAR_MUL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `b':int`; `h:int^2^2`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`x:int^2^2`; `h:int^2^2`; `b:int`; `b':int`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`l * q:num`; `h:int^2^2`] CONGRUENCE_SUBGROUP_0_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d1 = num_of_int((h:int^2^2)$2$2 rem &(l * q))` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `&d1:int`] CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN
    UNDISCH_TAC `coprime(d1:num,l * q)` THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!e. coprime(e,l * q) /\ (&e:int == &d1) (mod &l)
        ==> modular_slash k y u z = c e * u z`
   (fun th -> MP_TAC(SPEC `d:num` th) THEN MP_TAC(SPEC `d1:num` th))
  THENL
   [X_GEN_TAC `e:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:num`; `q:num`; `y:int^2^2`; `&e:int`]
      CONGRUENCE_SUBGROUP_0_UPPER_TRIANGULAR_MUL_ALT) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN ANTS_TAC THENL
     [UNDISCH_TAC `coprime(e:num,l * q)` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`b1:int`; `b2:int`; `h1:int^2^2`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`y:int^2^2`; `h1:int^2^2`; `b1:int`; `b2:int`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(&d:int == (x:int^2^2)$2$2) (mod &l)`;
    `((h:int^2^2)$2$2 == (x:int^2^2)$2$2) (mod &l)`;
    `((h:int^2^2)$2$2 == &d1) (mod &(l * q))`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

let HECKE_OPERATOR_LEVEL_DESCENT_CUSP_FORMS_CHARACTER = prove
 (`!k n q c f.
        ~(n = 0) /\ dirichlet_character n c /\ prime q /\ q divides n /\
        f IN cusp_forms_character k n c /\
        (!m. ~(q divides m) ==> qcoefficient (&1) f m = Cx(&0))
        ==> (!c'. dirichlet_character (n DIV q) c' /\
                  (!j. coprime(j,n) ==> c j = c' j)
                  ==> hecke_operator_level n q k f IN
                      cusp_forms_character k (n DIV q) c') /\
            (~(?c'. dirichlet_character (n DIV q) c' /\
                    !j. coprime(j,n) ==> c j = c' j)
             ==> !z. z IN upper_halfplane
                     ==> hecke_operator_level n q k f z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `c:num->complex`; `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_DESCENT_MODULAR_FORMS_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `c':num->complex` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `hecke_operator_level n q k f IN cusp_forms k (congruence_subgroup_1 n)`
  MP_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS THEN
    ASM_MESON_TAC[PRIME_0; CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The part of a form supported on the indices coprime to a finite set s of  *)
(* primes dividing the level n: it is a form of the level n times the        *)
(* product of the primes in s, with the same character. In each step f is    *)
(* replaced by f(z) - (U_p f)(p z). (The character c is also a character     *)
(* modulo the new level, which has the same prime divisors as n:             *)
(* DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES.)                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_COPRIME_PART = prove
 (`!k c s.
        FINITE s
        ==> !n f. ~(n = 0) /\ dirichlet_character n c /\
                  (!p. p IN s ==> prime p /\ p divides n) /\
                  f IN modular_forms_character k n c
                  ==> ?g. g IN modular_forms_character k
                               (n * nproduct s (\p. p)) c /\
                          !m. qcoefficient (&1) g m =
                              if !p. p IN s ==> ~(p divides m)
                              then qcoefficient (&1) f m else Cx(&0)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_REWRITE_TAC[NPRODUCT_CLAUSES; MULT_CLAUSES; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `s:num->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:complex->complex`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `s:num->bool`]
    DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `~(nproduct s (\p:num. p) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC `l = n * nproduct s (\p:num. p)` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `n * p * nproduct s (\p:num. p) = l * p` SUBST1_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(l = 0) /\ p divides l` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      EXPAND_TAC "l" THEN ASM_REWRITE_TAC[MULT_EQ_0];
      EXPAND_TAC "l" THEN ASM_SIMP_TAC[DIVIDES_RMUL]];
    ALL_TAC] THEN
  ABBREV_TAC `u = hecke_operator_level l p k g` THEN
  SUBGOAL_THEN `u IN modular_forms_character k l c` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g IN modular_forms_character k (l * p) c /\
    (\z. u(Cx(&p) * z)) IN modular_forms_character k (l * p) c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL
       [`k:int`; `l:num`; `l * p:num`; `c:num->complex`; `c:num->complex`]
       MODULAR_FORMS_CHARACTER_MONO) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; NUMBER_RULE `(l:num) divides l * p`] THEN
      ASM SET_TAC[];
      MATCH_MP_TAC MODULAR_FORMS_CHARACTER_DILATION THEN
      MAP_EVERY EXISTS_TAC [`l:num`; `c:num->complex`] THEN
      ASM_REWRITE_TAC[MULT_EQ_0; DIVIDES_REFL]];
    ALL_TAC] THEN
  EXISTS_TAC `\z. (g:complex->complex) z - u(Cx(&p) * z)` THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_SUB] THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN
   `g IN modular_forms k (congruence_subgroup_1 l) /\
    u IN modular_forms k (congruence_subgroup_1 l) /\
    g IN modular_forms k (congruence_subgroup_1 (l * p)) /\
    (\z. u(Cx(&p) * z)) IN modular_forms k (congruence_subgroup_1 (l * p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 (l * p)`; `g:complex->complex`;
    `\z. (u:complex->complex)(Cx(&p) * z)`; `m:num`]
   QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 l`; `p:num`; `u:complex->complex`;
    `m:num`] QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "u" THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES] THEN
  ASM_CASES_TAC `p divides m` THEN ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN `p * m DIV p = m` SUBST1_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL]);;

let CUSP_FORMS_CHARACTER_COPRIME_PART = prove
 (`!k c s.
        FINITE s
        ==> !n f. ~(n = 0) /\ dirichlet_character n c /\
                  (!p. p IN s ==> prime p /\ p divides n) /\
                  f IN cusp_forms_character k n c
                  ==> ?g. g IN cusp_forms_character k
                               (n * nproduct s (\p. p)) c /\
                          !m. qcoefficient (&1) g m =
                              if !p. p IN s ==> ~(p divides m)
                              then qcoefficient (&1) f m else Cx(&0)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_REWRITE_TAC[NPRODUCT_CLAUSES; MULT_CLAUSES; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `s:num->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:complex->complex`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `s:num->bool`]
    DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `~(nproduct s (\p:num. p) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC `l = n * nproduct s (\p:num. p)` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `n * p * nproduct s (\p:num. p) = l * p` SUBST1_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(l = 0) /\ p divides l` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      EXPAND_TAC "l" THEN ASM_REWRITE_TAC[MULT_EQ_0];
      EXPAND_TAC "l" THEN ASM_SIMP_TAC[DIVIDES_RMUL]];
    ALL_TAC] THEN
  ABBREV_TAC `u = hecke_operator_level l p k g` THEN
  SUBGOAL_THEN `u IN cusp_forms_character k l c` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g IN cusp_forms_character k (l * p) c /\
    (\z. u(Cx(&p) * z)) IN cusp_forms_character k (l * p) c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL
       [`k:int`; `l:num`; `l * p:num`; `c:num->complex`; `c:num->complex`]
       CUSP_FORMS_CHARACTER_MONO) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; NUMBER_RULE `(l:num) divides l * p`] THEN
      ASM SET_TAC[];
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
      MAP_EVERY EXISTS_TAC [`l:num`; `c:num->complex`] THEN
      ASM_REWRITE_TAC[MULT_EQ_0; DIVIDES_REFL]];
    ALL_TAC] THEN
  EXISTS_TAC `\z. (g:complex->complex) z - u(Cx(&p) * z)` THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_SUB] THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN
   `g IN modular_forms k (congruence_subgroup_1 l) /\
    u IN modular_forms k (congruence_subgroup_1 l) /\
    g IN modular_forms k (congruence_subgroup_1 (l * p)) /\
    (\z. u(Cx(&p) * z)) IN modular_forms k (congruence_subgroup_1 (l * p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                  CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 (l * p)`; `g:complex->complex`;
    `\z. (u:complex->complex)(Cx(&p) * z)`; `m:num`]
   QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 l`; `p:num`; `u:complex->complex`;
    `m:num`] QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "u" THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES] THEN
  ASM_CASES_TAC `p divides m` THEN ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN `p * m DIV p = m` SUBST1_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* For a prime p dividing n, T_p T_m = T_(p m) for all m > 0; and if         *)
(* T_m f = a f then the coefficient a_m(f) is a a_1(f).                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MUL_PRIME_DIVIDES = prove
 (`!n p m k f z.
        ~(n = 0) /\ prime p /\ p divides n /\ ~(m = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        z IN upper_halfplane
        ==> hecke_operator_level n p k (hecke_operator_level n m k f) z =
            hecke_operator_level n (p * m) k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MUL] THEN
  TRANS_TAC EQ_TRANS
   `vsum {1}
         (\d. complex_zpow (Cx(&d)) (k - &1) *
              diamond_operator n k d
                (hecke_operator_level n ((p DIV d) * (m DIV d)) k f) z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; DIVIDES_1; IN_SING] THEN
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~coprime(d:num,n)` ASSUME_TAC THENL
     [ASM_SMT_TAC[prime; coprime; DIVIDES_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; COMPLEX_MUL_RZERO;
                 COMPLEX_VEC_0];
    REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[IN_MODULAR_FORMS]]);;

let HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT = prove
 (`!n m k f a.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_1 n) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n m k f z = a * f z)
        ==> qcoefficient (&1) f m = a * qcoefficient (&1) f 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`]
    QCOEFFICIENT_HECKE_OPERATOR_LEVEL_AT_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&1) (\z. a * (f:complex->complex) z) 1` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]]);;
