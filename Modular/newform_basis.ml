(* ========================================================================= *)
(* The basis of the cusp forms for Gamma_1(n) by the dilations of newforms,  *)
(* systems of eigenvalues, and multiplicity one.                             *)
(*                                                                           *)
(* For an integer weight k and a level n > 0, the dilated newforms of level  *)
(* n are the functions f(d z) with f a newform of some level l, that is,     *)
(* f IN hecke_newforms k l (Modular/newforms.ml), and l * d dividing n. No   *)
(* constant is defined for them: in the statements they are the set          *)
(*                                                                           *)
(*   {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |                      *)
(*    ?l. l * d divides n /\ f IN hecke_newforms k l}                        *)
(*                                                                           *)
(* of functions that take the value ARB off the upper half-plane, like the   *)
(* elements of the modules of Modular/modular_spaces.ml. The main result is  *)
(* that this finite set is a basis of the cusp forms for Gamma_1(n). Below,  *)
(* S(n) is cusp_forms k (congruence_subgroup_1 n), T_m is                    *)
(* hecke_operator_level n m k of Modular/hecke_level.ml, <d> is              *)
(* diamond_operator n k d, a_j(f) is qcoefficient (&1) f j, and equations    *)
(* between functions hold on the upper half-plane. The weight k is an        *)
(* arbitrary integer, and the levels are not 0.                              *)
(*                                                                           *)
(* Newforms of different levels:                                             *)
(*   HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE, HECKE_NEWFORMS_LEVEL_UNIQUE:    *)
(*     two newforms f and g, of the levels m and n, with a_j(f) = a_j(g) for *)
(*     all j > 0 coprime to some d > 0 agree, and m = n.                     *)
(*   HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE_PRIMES, _EIGENVALUES: the same   *)
(*     if a_p(f) = a_p(g) and the characters of f and g agree at p for all   *)
(*     primes p not dividing d, or if f and g have the same eigenvalues of   *)
(*     T_p and <p> for these primes (HECKE_NEWFORMS_QCOEFFICIENT_PRIMES,     *)
(*     from the recursion a(p l) = a(p) a(l) - c(p) p^(k-1) a(l / p), the    *)
(*     last term only if p divides l, of Modular/newforms.ml).               *)
(*   HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION (and _GEN, _MULTIPLE): for *)
(*     a newform f of level l with l * d dividing n, T_m of level n maps     *)
(*     f(d z) to a_m(f) f(d z), for every m > 0 coprime to n DIV l, in       *)
(*     particular for m coprime to n.                                        *)
(*   HECKE_NEWFORMS_QCOEFFICIENT_INDEPENDENT (and _GEN for a family indexed  *)
(*     by a finite set): the systems of coefficients (a_j(f)), j > 0 coprime *)
(*     to d, of finitely many newforms f of any levels, no two of which      *)
(*     agree, are linearly independent.                                      *)
(*                                                                           *)
(* The basis:                                                                *)
(*   HECKE_NEWFORMS_DILATION_CUSP_FORMS, _CUSP_OLDFORMS, _EQ: f(d z) is in   *)
(*     S(n), and it is an old form unless l = n; the function f(d z)         *)
(*     determines d, l and f.                                                *)
(*   HECKE_NEWFORMS_DILATIONS_INDEPENDENT_GEN, _PAIRS: a linear combination  *)
(*     of finitely many functions f(d z), with newforms f of any levels,     *)
(*     that vanishes has the coefficients 0 (for a family indexed by a       *)
(*     finite set, and for a finite set of pairs (d,f)).                     *)
(*   FINITE_HECKE_NEWFORMS_DILATIONS, HECKE_NEWFORMS_DILATIONS_EXPANSION,    *)
(*     _EXPANSION_UNIQUE, _INDEPENDENT: the dilated newforms of level n are  *)
(*     finite in number, every f in S(n) is a linear combination of them,    *)
(*     and the coefficients are unique.                                      *)
(*   HECKE_NEWFORMS_DILATIONS_BASIS, HAS_SIZE_HECKE_NEWFORMS_DILATIONS: they *)
(*     are a module_basis of cusp_forms_module k (congruence_subgroup_1 n),  *)
(*     and their number is its dimension.                                    *)
(*   CUSP_FORMS_MODULE_DIMENSION_HECKE_NEWFORMS, _CUSP_NEWFORMS: this        *)
(*     dimension is the sum over the divisors l of n of tau(n DIV l), the    *)
(*     number of divisors of n DIV l, times the number of newforms of level  *)
(*     l, which is the dimension of the new subspace of level l.             *)
(*   CUSP_OLDFORMS_HECKE_NEWFORMS_DILATIONS_EXPANSION, _BASIS: the dilated   *)
(*     newforms with l other than n are a basis of the old subspace (those   *)
(*     with l = n are the newforms of level n, a basis of the new subspace:  *)
(*     HECKE_NEWFORMS_BASIS of Modular/newforms.ml).                         *)
(*                                                                           *)
(* Systems of eigenvalues:                                                   *)
(*   CUSP_FORMS_EIGENFUNCTION_HECKE_NEWFORMS: if g in S(n), not 0, is an     *)
(*     eigenfunction of T_m with the eigenvalue lam m for all m > 0 coprime  *)
(*     to d, there is exactly one newform f, of a level l dividing n, with   *)
(*     lam m = a_m(f) for all m > 0 coprime to d * n, and g is a linear      *)
(*     combination of the f(e z), e dividing n DIV l.                        *)
(*   CUSP_FORMS_EIGENVALUES_HECKE_NEWFORMS,                                  *)
(*     HECKE_OPERATOR_LEVEL_VSUM_HECKE_NEWFORMS_DILATIONS,                   *)
(*     HECKE_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE: if f is a newform of      *)
(*     level l and g in S(n), not 0, has the eigenvalues a_m(f) for the m    *)
(*     coprime to d, then l divides n and g is a linear combination of the   *)
(*     f(e z), e dividing n DIV l; these combinations are eigenfunctions of  *)
(*     T_m for m coprime to n DIV l; and for n = l, g is a multiple of f     *)
(*     (multiplicity one in S(l), not only in the new subspace).             *)
(*   HECKE_EIGENFORM_LEVEL_HECKE_NEWFORMS: a common eigenfunction g in S(n)  *)
(*     of all T_m, m > 0, with a_1(g) = 1 has, at the indices coprime to n,  *)
(*     the coefficients of exactly one newform, and it is a combination of   *)
(*     the dilations of this newform.                                        *)
(*                                                                           *)
(* Characters, Gamma_0(n), orthogonality, and the number of newforms:        *)
(*   HECKE_NEWFORMS_DILATION_CUSP_FORMS_CHARACTER,                           *)
(*     HECKE_NEWFORMS_DILATION_CUSP_FORMS_CONGRUENCE_SUBGROUP_0: for a       *)
(*     newform f of level l with the character c' mod l and l * d dividing   *)
(*     n, f(d z) has the character c mod n iff c' induces c (c j = c' j for  *)
(*     all j coprime to n), and it is a form for Gamma_0(n) iff f is a form  *)
(*     for Gamma_0(l).                                                       *)
(*   CUSP_FORMS_CHARACTER_HECKE_NEWFORMS_DILATIONS_EXPANSION (and            *)
(*     _INDEPENDENT): the cusp forms with the character c mod n are spanned  *)
(*     by the dilated newforms of level n that have the character c.         *)
(*   CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_EXPANSION     *)
(*     (and _INDEPENDENT),                                                   *)
(*     HECKE_NEWFORMS_DILATIONS_BASIS_CONGRUENCE_SUBGROUP_0,                 *)
(*     HAS_SIZE_HECKE_NEWFORMS_DILATIONS_CONGRUENCE_SUBGROUP_0: the          *)
(*     dilations f(d z) of the newforms f for Gamma_0(l), l * d dividing n,  *)
(*     are a basis of the cusp forms for Gamma_0(n).                         *)
(*     (HECKE_NEWFORMS_DILATIONS_INDEPENDENT_SUBSET: every set of dilated    *)
(*     newforms of level n is linearly independent.)                         *)
(*   CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS,                      *)
(*     CUSP_FORMS_CONGRUENCE_SUBGROUP_0_EIGENFUNCTION_HECKE_NEWFORMS: if the *)
(*     eigenfunction g has the character c mod n, the character of its       *)
(*     newform f induces c; if g is a form for Gamma_0(n), f is a form for   *)
(*     Gamma_0(l).                                                           *)
(*   CUSP_NEWFORMS_ORTHOGONAL_HECKE_NEWFORMS_DILATIONS,                      *)
(*     IN_HECKE_NEWFORMS_ORTHOGONAL: a cusp form for Gamma_1(n) is in the    *)
(*     new subspace iff it is orthogonal, for the Petersson product, to the  *)
(*     dilated newforms f(d z) of level n with l other than n; so the        *)
(*     newforms of level n are the normalized common eigenfunctions of all   *)
(*     T_m and <d> among the cusp forms that are orthogonal to them.         *)
(*   CARD_HECKE_NEWFORMS_MOBIUS: the number of newforms of level n is the    *)
(*     sum over the divisors d of n and e of n DIV d of mobius d * mobius e  *)
(*     times the dimension of the cusp forms for Gamma_1((n DIV d) DIV e),   *)
(*     by Moebius inversion of the dimension formula (the inversion of sums  *)
(*     over the divisors l of n with the factor tau(n DIV l) is in           *)
(*     Library/multiplicative.ml).                                           *)
(*                                                                           *)
(* Method. The statements follow Diamond and Shurman, A First Course in      *)
(* Modular Forms, section 5.8. Strong multiplicity one for newforms is       *)
(* CUSP_NEWFORMS_STRONG_MULTIPLICITY_ONE of                                  *)
(* Modular/strong_multiplicity_one.ml. The independence of the systems of    *)
(* coefficients is proved like the independence of characters. Let h be a    *)
(* linear combination, with the coefficients c i, of newforms f i of levels  *)
(* dividing N whose a_j(h) vanish for all j coprime to N. By the main lemma  *)
(* for Gamma_1(N) (MAIN_LEMMA_CONGRUENCE_SUBGROUP_1), h is a sum of          *)
(* dilations v_p(p z) from the levels N DIV p, and T_m of level N commutes   *)
(* with these dilations for m coprime to N (HECKE_OPERATOR_LEVEL_DILATION),  *)
(* so the coefficients of T_m h vanish at the same indices (this step is     *)
(* QCOEFFICIENT_HECKE_OPERATOR_LEVEL_COPRIME_EQ_0 of                         *)
(* Modular/strong_multiplicity_one.ml). Since T_m h is                       *)
(* the combination with the coefficients c i a_m(f i), a relation between    *)
(* the systems of coefficients can be multiplied by the a_m(f i); so it can  *)
(* be shortened, by induction on the number of newforms, and the index j = 1 *)
(* gives the last coefficient. For the independence of the f(d z), take the  *)
(* least d that occurs with a coefficient other than 0: the coefficients of  *)
(* index d * j, j coprime to all levels and all d, give a relation between   *)
(* the systems of coefficients of the newforms that occur with this d. The   *)
(* dilated newforms span S(n) by induction on n: a form is the sum of an old *)
(* and a new form, the new form is a combination of the newforms of level n  *)
(* (HECKE_NEWFORMS_EXPANSION), and the old form is a sum of functions        *)
(* u(z) + v(p z) with u and v in S(n DIV p). The statements about modules    *)
(* use the description of spans and of linear independence in                *)
(* cusp_forms_module k G by functions, which is in                           *)
(* Modular/modular_spaces.ml. For a common eigenfunction g,                  *)
(* T_m is applied to the expansion of g: by the uniqueness of the            *)
(* coefficients every dilated newform that occurs in it has the eigenvalues  *)
(* of g, so by strong multiplicity one all of them are dilations of one      *)
(* newform. With a character c the diamond operators are applied to the      *)
(* expansion in the same way: every dilated newform that occurs in it has    *)
(* the character c.                                                          *)
(* ========================================================================= *)

needs "Modular/newforms.ml";;
needs "Modular/strong_multiplicity_one.ml";;
needs "100/dirichlet_lemmas.ml";;
needs "Library/multiplicative_lemmas.ml";;
needs "Library/prime_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Newforms of different levels: strong multiplicity one. Two newforms with  *)
(* the same coefficients at the indices coprime to some d have the same      *)
(* level and agree on the upper half-plane.                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE = prove
 (`!k m n d f g.
        ~(m = 0) /\ ~(n = 0) /\ ~(d = 0) /\
        f IN hecke_newforms k m /\ g IN hecke_newforms k n /\
        (!j. ~(j = 0) /\ coprime(j,d)
             ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> m = n /\ !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `m:num`; `n:num`; `d:num`; `f:complex->complex`;
    `g:complex->complex`] CUSP_NEWFORMS_STRONG_MULTIPLICITY_ONE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_NEWFORMS] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j = 0` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`k:int`; `m:num`; `f:complex->complex`]
        HECKE_NEWFORMS_QCOEFFICIENT_0) THEN
      MP_TAC(SPECL [`k:int`; `n:num`; `g:complex->complex`]
        HECKE_NEWFORMS_QCOEFFICIENT_0) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

let HECKE_NEWFORMS_LEVEL_UNIQUE = prove
 (`!k m n f g.
        ~(m = 0) /\ ~(n = 0) /\
        f IN hecke_newforms k m /\ g IN hecke_newforms k n /\
        (!z. z IN upper_halfplane ==> f z = g z)
        ==> m = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `m:num`; `n:num`; `1`; `f:complex->complex`;
    `g:complex->complex`] HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT STRIP_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a newform at the indices coprime to d are determined  *)
(* by the coefficients and the values of the character at the primes that    *)
(* do not divide d (by the recursion HECKE_NEWFORMS_QCOEFFICIENT_PRIME_MUL   *)
(* of Modular/newforms.ml); so strong multiplicity one holds with the        *)
(* primes, and with the eigenvalues of the operators T_p and <p>, in place   *)
(* of all indices coprime to d.                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_QCOEFFICIENT_PRIMES = prove
 (`!k m n d c c' f g.
        ~(m = 0) /\ ~(n = 0) /\
        dirichlet_character m c /\ dirichlet_character n c' /\
        f IN hecke_newforms k m /\ f IN modular_forms_character k m c /\
        g IN hecke_newforms k n /\ g IN modular_forms_character k n c' /\
        (!p. prime p /\ ~(p divides d)
             ==> qcoefficient (&1) f p = qcoefficient (&1) g p /\
                 c p = c' p)
        ==> !j. ~(j = 0) /\ coprime(j,d)
                ==> qcoefficient (&1) f j = qcoefficient (&1) g j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IMP_IMP] THEN STRIP_TAC THEN ASM_CASES_TAC `j = 1` THENL
   [ASM_MESON_TAC[HECKE_NEWFORMS_QCOEFFICIENT_1]; ALL_TAC] THEN
  MP_TAC(SPEC `j:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p:num,d) /\ coprime(l:num,d)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p * l:num,d)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) divides d)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`coprime(p:num,d)`; `(p:num) divides d`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_REWRITE_TAC[DIVIDES_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(l:num) < p * l` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `l = 1 * l`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`m:num`; `k:int`; `c:num->complex`; `f:complex->complex`; `p:num`;
    `l:num`] HECKE_NEWFORMS_QCOEFFICIENT_PRIME_MUL) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c':num->complex`; `g:complex->complex`; `p:num`;
    `l:num`] HECKE_NEWFORMS_QCOEFFICIENT_PRIME_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f p = qcoefficient (&1) g p /\
    (c:num->complex) p = c' p`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) f l = qcoefficient (&1) g l`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `l':num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `(p * l') DIV p = l'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(l' = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p * l' = 0)` THEN SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `p * l':num` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `l' = 1 * l'`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL];
    UNDISCH_TAC `coprime(p * l':num,d)` THEN CONV_TAC NUMBER_RULE]);;

let HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE_PRIMES = prove
 (`!k m n d c c' f g.
        ~(m = 0) /\ ~(n = 0) /\ ~(d = 0) /\
        dirichlet_character m c /\ dirichlet_character n c' /\
        f IN hecke_newforms k m /\ f IN modular_forms_character k m c /\
        g IN hecke_newforms k n /\ g IN modular_forms_character k n c' /\
        (!p. prime p /\ ~(p divides d)
             ==> qcoefficient (&1) f p = qcoefficient (&1) g p /\
                 c p = c' p)
        ==> m = n /\ !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `d:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC HECKE_NEWFORMS_QCOEFFICIENT_PRIMES THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `m:num`; `n:num`; `c:num->complex`; `c':num->complex`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE_EIGENVALUES = prove
 (`!k m n d f g lam mu.
        ~(m = 0) /\ ~(n = 0) /\ ~(d = 0) /\
        f IN hecke_newforms k m /\ g IN hecke_newforms k n /\
        (!p z. prime p /\ ~(p divides d) /\ z IN upper_halfplane
               ==> hecke_operator_level m p k f z = lam p * f z /\
                   hecke_operator_level n p k g z = lam p * g z /\
                   diamond_operator m k p f z = mu p * f z /\
                   diamond_operator n k p g z = mu p * g z)
        ==> m = n /\ !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `k:int`; `f:complex->complex`]
    HECKE_NEWFORMS_CHARACTER) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    HECKE_NEWFORMS_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE_PRIMES THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `d:num`; `c:num->complex`; `c':num->complex`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`m:num`; `p:num`; `k:int`; `f:complex->complex`; `(lam:num->complex) p`]
     HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    MP_TAC(SPECL
     [`n:num`; `p:num`; `k:int`; `g:complex->complex`; `(lam:num->complex) p`]
     HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_MODULAR_FORMS] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(SPECL [`k:int`; `m:num`; `f:complex->complex`]
      HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
    MP_TAC(SPECL [`k:int`; `n:num`; `g:complex->complex`]
      HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
    ASM_SIMP_TAC[];
    TRANS_TAC EQ_TRANS `(mu:num->complex) p` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV; ALL_TAC] THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_EIGENVALUE_CHARACTER THENL
     [MAP_EVERY EXISTS_TAC [`m:num`; `k:int`; `f:complex->complex`];
      MAP_EVERY EXISTS_TAC [`n:num`; `k:int`; `g:complex->complex`]] THEN
    ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
    MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THENL
     [MAP_EVERY EXISTS_TAC [`k:int`; `m:num`];
      MAP_EVERY EXISTS_TAC [`k:int`; `n:num`]] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators of level n on the dilations of a newform of a level   *)
(* l with l * d dividing n: T_m multiplies f(d z) by the coefficient a_m(f), *)
(* for every m coprime to n DIV l, in particular for m coprime to n.         *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION_GEN = prove
 (`!n l d m k f z.
        ~(n = 0) /\ l * d divides n /\ f IN hecke_newforms k l /\
        ~(m = 0) /\ coprime(m,n DIV l) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (\z. f(Cx(&d) * z)) z =
            qcoefficient (&1) f m * f(Cx(&d) * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(d = 0) /\ ~(e = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((l * d) * e = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM; CONJ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((l * d) * e) DIV l = d * e` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [COPRIME_RMUL]) THEN
  SUBGOAL_THEN `f IN cusp_forms k (congruence_subgroup_1 l)` ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_NEWFORMS_IMP_CUSP_FORMS THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. f(Cx(&d) * z)) IN cusp_forms k (congruence_subgroup_1 (l * d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `hecke_operator_level (l * d) m k (\z. f(Cx(&d) * z)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MULTIPLE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(\z. f(Cx(&d) * z)) IN cusp_forms k (congruence_subgroup_1 (l * d))` THEN
    SIMP_TAC[IN_CUSP_FORMS];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `hecke_operator_level l m k f (Cx(&d) * z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_DILATION THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `f IN cusp_forms k (congruence_subgroup_1 l)` THEN
    SIMP_TAC[IN_CUSP_FORMS];
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS THEN
    ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]]);;

let HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION = prove
 (`!n l d m k f z.
        ~(n = 0) /\ l * d divides n /\ f IN hecke_newforms k l /\
        ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k (\z. f(Cx(&d) * z)) z =
            qcoefficient (&1) f m * f(Cx(&d) * z)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION_GEN THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((l * d) * e = 0)` THEN
    SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT] THEN
  UNDISCH_TAC `coprime(m:num,(l * d) * e)` THEN CONV_TAC NUMBER_RULE);;

let HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_MULTIPLE = prove
 (`!n l m k f z.
        ~(n = 0) /\ l divides n /\ f IN hecke_newforms k l /\
        ~(m = 0) /\ coprime(m,n DIV l) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k f z = qcoefficient (&1) f m * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `l:num`; `1`; `m:num`; `k:int`; `f:complex->complex`;
    `z:complex`] HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION_GEN) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_LID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The systems of coefficients of different newforms, of any levels, at the  *)
(* indices coprime to a number d are linearly independent. The proof is the  *)
(* one of the independence of characters: a relation between the systems of  *)
(* coefficients a_j(f i), i in s, gives the relation with the coefficients   *)
(* multiplied by a_m(f i), for every m coprime to a common multiple N of d   *)
(* and of the levels, because the linear combination h of the f i is a cusp  *)
(* form for Gamma_1(N) whose coefficients vanish at the indices coprime to   *)
(* N, and so is T_m h for T_m of level N.                                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_QCOEFFICIENT_INDEPENDENT_GEN = prove
 (`!k d (s:A->bool) (f:A->complex->complex) c.
        ~(d = 0) /\ FINITE s /\
        (!i. i IN s ==> ?l. ~(l = 0) /\ f i IN hecke_newforms k l) /\
        (!i i'. i IN s /\ i' IN s /\
                (!z. z IN upper_halfplane ==> f i z = f i' z)
                ==> i = i') /\
        (!j. ~(j = 0) /\ coprime(j,d)
             ==> vsum s (\i. c i * qcoefficient (&1) (f i) j) = Cx(&0))
        ==> !i. i IN s ==> c i = Cx(&0)`,
  let lemma0 = prove
   (`!k d (f:A->complex->complex) s.
          FINITE s /\ ~(d = 0) /\
          (!i. i IN s ==> ?l. ~(l = 0) /\ f i IN hecke_newforms k l)
          ==> ?N. ~(N = 0) /\ d divides N /\
                  !i. i IN s ==> ?l. l divides N /\ f i IN hecke_newforms k l`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN DISCH_TAC THEN EXISTS_TAC `d:num` THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY; DIVIDES_REFL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i0:A`; `t:A->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "N")))) THEN
    EXISTS_TAC `l0 * N:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(d:num) divides N` THEN CONV_TAC NUMBER_RULE;
      EXISTS_TAC `l0:num` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUMBER_RULE;
      X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      USE_THEN "N" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN t`)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(l:num) divides N` THEN CONV_TAC NUMBER_RULE])
  and lemma1 = prove
   (`!k N (s:A->bool) (f:A->complex->complex) c j.
          ~(N = 0) /\ FINITE s /\
          (!i. i IN s ==> ?l. l divides N /\ f i IN hecke_newforms k l)
          ==> (\z. vsum s (\i. c i * f i z)) IN
              cusp_forms k (congruence_subgroup_1 N) /\
              qcoefficient (&1) (\z. vsum s (\i. c i * f i z)) j =
              vsum s (\i. c i * qcoefficient (&1) (f i) j)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN s
          ==> (f:A->complex->complex) i IN
              cusp_forms k (congruence_subgroup_1 N)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`k:int`; `N:num`; `l:num`]
        CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HECKE_NEWFORMS_IMP_CUSP_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_VSUM THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_CMUL THEN
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 N`;
      `\(i:A) (z:complex). (c:A->complex) i * (f:A->complex->complex) i z`;
      `s:A->bool`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_VSUM) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
      ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 N`; `(c:A->complex) i`;
      `(f:A->complex->complex) i`; `j:num`]
     QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS]) in
  let lemma2 = prove
   (`!k N (s:A->bool) (f:A->complex->complex) c m.
          ~(N = 0) /\ FINITE s /\
          (!i. i IN s ==> ?l. l divides N /\ f i IN hecke_newforms k l) /\
          (!j. coprime(j,N)
               ==> vsum s (\i. c i * qcoefficient (&1) (f i) j) = Cx(&0)) /\
          ~(m = 0) /\ coprime(m,N)
          ==> !j. coprime(j,N)
                  ==> vsum s (\i. (c i * qcoefficient (&1) (f i) m) *
                                  qcoefficient (&1) (f i) j) = Cx(&0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lev") (CONJUNCTS_THEN2 (LABEL_TAC "rel")
       STRIP_ASSUME_TAC)))) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `N:num`; `s:A->bool`; `f:A->complex->complex`;
      `\i. (c:A->complex) i * qcoefficient (&1) ((f:A->complex->complex) i) m`;
      `j:num`] lemma1) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    MP_TAC(SPECL
     [`N:num`; `m:num`; `k:int`;
      `\z. vsum s (\i. (c:A->complex) i * (f:A->complex->complex) i z)`]
     QCOEFFICIENT_HECKE_OPERATOR_LEVEL_COPRIME_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:int`; `N:num`; `s:A->bool`; `f:A->complex->complex`;
          `c:A->complex`; `0`] lemma1) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`k:int`; `N:num`; `s:A->bool`; `f:A->complex->complex`;
          `c:A->complex`; `i:num`] lemma1) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
        USE_THEN "rel" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(MP_TAC o SPEC `j:num`)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`N:num`; `m:num`; `k:int`;
      `\(i:A) (z:complex). (c:A->complex) i * (f:A->complex->complex) i z`;
      `s:A->bool`] HECKE_OPERATOR_LEVEL_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; ETA_AX] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "lev" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN s`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_MULTIPLE THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(l * e = 0)` THEN SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    UNDISCH_TAC `coprime(m:num,l * e)` THEN CONV_TAC NUMBER_RULE) in
  let lemma_vs = prove
   (`!t (c:A->complex) a b a0.
          FINITE t
          ==> vsum t (\i. (c i * (a i - a0)) * b i) =
              vsum t (\i. (c i * a i) * b i) - a0 * vsum t (\i. c i * b i)`,
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING) in
  let lemma3 = prove
   (`!k N (f:A->complex->complex).
        ~(N = 0)
        ==> !s. FINITE s
                ==> (!i. i IN s
                         ==> ?l. l divides N /\ f i IN hecke_newforms k l) /\
                    (!i i'. i IN s /\ i' IN s /\
                            (!z. z IN upper_halfplane ==> f i z = f i' z)
                            ==> i = i')
                    ==> !c. (!j. coprime(j,N)
                                 ==> vsum s (\i. c i *
                                                 qcoefficient (&1) (f i) j) =
                                     Cx(&0))
                            ==> !i. i IN s ==> c i = Cx(&0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`i0:A`; `t:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun th ->
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lev") (LABEL_TAC "inj")) THEN
      MP_TAC th) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "lev" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[IN_INSERT];
        REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[IN_INSERT]];
      DISCH_THEN(LABEL_TAC "IH")] THEN
    X_GEN_TAC `c:A->complex` THEN DISCH_THEN(LABEL_TAC "rel") THEN
    SUBGOAL_THEN
     `!i. i IN i0 INSERT t
          ==> ?l. l divides N /\ ~(l = 0) /\
                  (f:A->complex->complex) i IN hecke_newforms k l`
    (LABEL_TAC "lev'") THENL
     [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      USE_THEN "lev" (MP_TAC o C MATCH_MP
       (ASSUME `(i:A) IN i0 INSERT t`)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 divides N` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    USE_THEN "lev'" (MP_TAC o SPEC `i0:A`) THEN REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!i:A. i IN t ==> c i = Cx(&0)` ASSUME_TAC THENL
     [X_GEN_TAC `i1:A` THEN DISCH_TAC THEN
      USE_THEN "lev'" (MP_TAC o SPEC `i1:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `l1:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `?m. ~(m = 0) /\ coprime(m,N) /\
            ~(qcoefficient (&1) ((f:A->complex->complex) i1) m =
              qcoefficient (&1) (f i0) m)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL
         [`k:int`; `l1:num`; `l0:num`; `N:num`;
          `(f:A->complex->complex) i1`; `(f:A->complex->complex) i0`]
         HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `(~q ==> p) /\ ~r ==> (p ==> r) ==> q`) THEN
        CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
        SUBGOAL_THEN `i1:A = i0` SUBST_ALL_TAC THENL
         [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
          UNDISCH_TAC `(i0:A) IN t` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      REMOVE_THEN "IH" (MP_TAC o SPEC
       `\i. (c:A->complex) i *
            (qcoefficient (&1) ((f:A->complex->complex) i) m -
             qcoefficient (&1) (f i0) m)`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`k:int`; `N:num`; `(i0:A) INSERT t`; `f:A->complex->complex`;
          `c:A->complex`; `m:num`] lemma2) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[FINITE_INSERT] THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(MP_TAC o SPEC `j:num`)] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REMOVE_THEN "rel" (MP_TAC o SPEC `j:num`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[VSUM_CLAUSES] THEN DISCH_TAC THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`t:A->bool`; `c:A->complex`;
          `\i:A. qcoefficient (&1) ((f:A->complex->complex) i) m`;
          `\i:A. qcoefficient (&1) ((f:A->complex->complex) i) j`;
          `qcoefficient (&1) ((f:A->complex->complex) i0) m`] lemma_vs) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(COMPLEX_RING
         `!c0 b0 a0 s1 s2.
              c0 * b0 + s2 = Cx(&0) /\ (c0 * a0) * b0 + s1 = Cx(&0)
              ==> s1 - a0 * s2 = Cx(&0)`) THEN
        MAP_EVERY EXISTS_TAC
         [`(c:A->complex) i0`;
          `qcoefficient (&1) ((f:A->complex->complex) i0) j`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPEC `i1:A`) THEN
        ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0]];
      ALL_TAC] THEN
    USE_THEN "rel" (MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[COPRIME_1] THEN
    REWRITE_TAC[MATCH_MP (CONJUNCT2 VSUM_CLAUSES)
     (ASSUME `FINITE(t:A->bool)`)] THEN
    REWRITE_TAC[ASSUME `~((i0:A) IN t)`] THEN
    SUBGOAL_THEN
     `vsum t (\i. (c:A->complex) i *
                  qcoefficient (&1) ((f:A->complex->complex) i) 1) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:int`; `l0:num`; `(f:A->complex->complex) i0`]
      HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_ADD_RID] THEN DISCH_TAC THEN
    REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `i:A` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lev") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "rel"))))) THEN
  MP_TAC(ISPECL
   [`k:int`; `d:num`; `f:A->complex->complex`; `s:A->bool`] lemma0) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:int`; `N:num`; `f:A->complex->complex`] lemma3) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = 0` THENL
   [UNDISCH_THEN `j = 0` SUBST_ALL_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    USE_THEN "lev" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN s`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HECKE_NEWFORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `l:num`] THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "rel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`coprime(j:num,N)`; `(d:num) divides N`] THEN
    CONV_TAC NUMBER_RULE]);;

let HECKE_NEWFORMS_QCOEFFICIENT_INDEPENDENT = prove
 (`!k d s c.
        ~(d = 0) /\ FINITE s /\
        (!f. f IN s ==> ?l. ~(l = 0) /\ f IN hecke_newforms k l) /\
        (!f g. f IN s /\ g IN s /\
               (!z. z IN upper_halfplane ==> f z = g z)
               ==> f = g) /\
        (!j. ~(j = 0) /\ coprime(j,d)
             ==> vsum s (\f. c f * qcoefficient (&1) f j) = Cx(&0))
        ==> !f. f IN s ==> c f = Cx(&0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `d:num`; `s:(complex->complex)->bool`;
    `\f:complex->complex. f`; `c:(complex->complex)->complex`]
   HECKE_NEWFORMS_QCOEFFICIENT_INDEPENDENT_GEN) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dilations f(d z) of a newform f of level l are cusp forms for         *)
(* Gamma_1(n) if l * d divides n, and old forms unless l = n. The function   *)
(* f(d z) determines d, the level l and the values of f on the upper         *)
(* half-plane.                                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_DILATION_CUSP_FORMS = prove
 (`!k n l d f.
        ~(n = 0) /\ l * d divides n /\ f IN hecke_newforms k l
        ==> (\z. f(Cx(&d) * z)) IN cusp_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `l * d:num`]
    CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
  ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `l * 0 divides n` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO]);;

let HECKE_NEWFORMS_DILATION_CUSP_OLDFORMS = prove
 (`!k n l d f.
        ~(n = 0) /\ l * d divides n /\ ~(l = n) /\ f IN hecke_newforms k l
        ==> (\z. f(Cx(&d) * z)) IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_DILATION THEN
  EXISTS_TAC `l:num` THEN ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS]);;

let HECKE_NEWFORMS_DILATION_EQ = prove
 (`!k l m d e f g.
        ~(l = 0) /\ ~(m = 0) /\ ~(d = 0) /\ ~(e = 0) /\
        f IN hecke_newforms k l /\ g IN hecke_newforms k m /\
        (!z. z IN upper_halfplane ==> f(Cx(&d) * z) = g(Cx(&e) * z))
        ==> d = e /\ l = m /\ !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (if d divides i then qcoefficient (&1) f (i DIV d) else Cx(&0)) =
        (if e divides i then qcoefficient (&1) g (i DIV e) else Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 l`; `d:num`; `f:complex->complex`;
      `i:num`] QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 m`; `e:num`; `g:complex->complex`;
      `i:num`] QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 HECKE_NEWFORMS_IMP_MODULAR_FORMS] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN AP_THM_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f 1 = Cx(&1) /\ qcoefficient (&1) g 1 = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HECKE_NEWFORMS_QCOEFFICIENT_1 THENL
     [MAP_EVERY EXISTS_TAC [`k:int`; `l:num`];
      MAP_EVERY EXISTS_TAC [`k:int`; `m:num`]] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d:num = e` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `e:num`);
      FIRST_X_ASSUM(MP_TAC o SPEC `d:num`)] THEN
    ASM_SIMP_TAC[DIVIDES_REFL; DIV_REFL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`e:num`; `f:complex->complex`; `g:complex->complex`]
      MODULAR_DILATION_EQ) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC HECKE_NEWFORMS_LEVEL_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:int`; `f:complex->complex`; `g:complex->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The dilations of newforms are linearly independent: a finite linear       *)
(* combination of functions f(d z), with newforms f of any levels, that      *)
(* vanishes on the upper half-plane has the coefficients 0. For the least d  *)
(* with a coefficient other than 0, the coefficients of index d * j, j       *)
(* coprime to all levels and all d, give a relation between the systems of   *)
(* coefficients of the newforms that occur with this d. The statement is     *)
(* for a family (d i,f i) indexed by a finite set, for a finite set of       *)
(* pairs (d,f), and (below) for the dilated newforms of level n.             *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_DILATIONS_INDEPENDENT_GEN = prove
 (`!k (s:A->bool) (d:A->num) (f:A->complex->complex) c.
        FINITE s /\
        (!i. i IN s
             ==> ~(d i = 0) /\ ?l. ~(l = 0) /\ f i IN hecke_newforms k l) /\
        (!i i'. i IN s /\ i' IN s /\ d i = d i' /\
                (!z. z IN upper_halfplane ==> f i z = f i' z)
                ==> i = i') /\
        (!z. z IN upper_halfplane
             ==> vsum s (\i. c i * f i (Cx(&(d i)) * z)) = Cx(&0))
        ==> !i. i IN s ==> c i = Cx(&0)`,
  let lemma0 = prove
   (`!k (d:A->num) (f:A->complex->complex) s.
        FINITE s /\
        (!i. i IN s
             ==> ~(d i = 0) /\ ?l. ~(l = 0) /\ f i IN hecke_newforms k l)
        ==> ?N. ~(N = 0) /\
                !i. i IN s
                    ==> ?l. l * d i divides N /\ f i IN hecke_newforms k l`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [EXISTS_TAC `1` THEN REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i0:A`; `t:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun th ->
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
      MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "N"))) THEN
    EXISTS_TAC `(l0 * (d:A->num) i0) * N` THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
     [EXISTS_TAC `l0:num` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      USE_THEN "N" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN t`)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `l * (d:A->num) i divides N` THEN
      CONV_TAC NUMBER_RULE]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "rel")))) THEN
  MP_TAC(ISPECL
   [`k:int`; `d:A->num`; `f:A->complex->complex`; `s:A->bool`] lemma0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `N:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "N")))] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ~((d:A->num) i = 0) /\ d i divides N /\
            (\z. (f:A->complex->complex) i (Cx(&(d i)) * z)) IN
            modular_forms k (congruence_subgroup_1 N) /\
            !j. qcoefficient (&1) (\z. f i (Cx(&(d i)) * z)) j =
                if d i divides j then qcoefficient (&1) (f i) (j DIV d i)
                else Cx(&0)`
  (LABEL_TAC "terms") THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    USE_THEN "N" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN s`)) THEN
    USE_THEN "lev" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN s`)) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `l * (d:A->num) i divides N` THEN CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      MATCH_MP_TAC HECKE_NEWFORMS_DILATION_CUSP_FORMS THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN
      MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_DILATION THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 l`] THEN
      ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                   HECKE_NEWFORMS_IMP_MODULAR_FORMS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. vsum s (\i. (c:A->complex) i *
                    (if (d:A->num) i divides j
                     then qcoefficient (&1) ((f:A->complex->complex) i)
                                       (j DIV d i)
                     else Cx(&0))) = Cx(&0)`
  (LABEL_TAC "coeff") THENL
   [X_GEN_TAC `j:num` THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1)
       (\z. vsum s (\i. (c:A->complex) i *
                        (f:A->complex->complex) i (Cx(&(d i)) * z))) j` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 N`;
        `\(i:A) (z:complex).
            (c:A->complex) i * (f:A->complex->complex) i (Cx(&(d i)) * z)`;
        `s:A->bool`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_VSUM) THEN
      REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC MODULAR_FORMS_CMUL THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 N`; `(c:A->complex) i`;
        `\z:complex. (f:A->complex->complex) i (Cx(&(d i)) * z)`; `j:num`]
       QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[];
      TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z:complex. Cx(&0)) j` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
        SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d0 i. i IN s /\ (d:A->num) i = d0 ==> (c:A->complex) i = Cx(&0)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d0:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN
  ASM_CASES_TAC `d0 = 0` THENL
   [X_GEN_TAC `i:A` THEN STRIP_TAC THEN
    USE_THEN "lev" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN s`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {i:A | i IN s /\ (d:A->num) i = d0}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `N:num`; `{i:A | i IN s /\ (d:A->num) i = d0}`;
    `f:A->complex->complex`; `c:A->complex`]
   HECKE_NEWFORMS_QCOEFFICIENT_INDEPENDENT_GEN) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:A` THEN STRIP_TAC THEN
    USE_THEN "lev" (MP_TAC o C MATCH_MP (ASSUME `(i:A) IN s`)) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:A`; `i':A`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  USE_THEN "coeff" (SUBST1_TAC o SYM o SPEC `d0 * j:num`) THEN
  REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "terms" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(i:A) IN s`)) THEN
  ASM_CASES_TAC `(d:A->num) i = d0` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(d:num) divides d * j`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN `(c:A->complex) i = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
  USE_THEN "IH" (MP_TAC o SPEC `(d:A->num) i`) THEN ANTS_TAC THENL
   [SUBGOAL_THEN `(d:A->num) i divides d0` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(d:A->num) i divides d0 * j`; `coprime(j:num,N)`;
        `(d:A->num) i divides N`] THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      MAP_EVERY UNDISCH_TAC [`~((d:A->num) i = d0)`; `~(d0 = 0)`] THEN
      ARITH_TAC];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let HECKE_NEWFORMS_DILATIONS_INDEPENDENT_PAIRS = prove
 (`!k s c.
        FINITE s /\
        (!d f. (d,f) IN s
               ==> ~(d = 0) /\ ?l. ~(l = 0) /\ f IN hecke_newforms k l) /\
        (!d f g. (d,f) IN s /\ (d,g) IN s /\
                 (!z. z IN upper_halfplane ==> f z = g z)
                 ==> f = g) /\
        (!z. z IN upper_halfplane
             ==> vsum s (\(d,f). c d f * f(Cx(&d) * z)) = Cx(&0))
        ==> !d f. (d,f) IN s ==> c d f = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAMBDA_PAIR] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `s:num#(complex->complex)->bool`;
    `FST:num#(complex->complex)->num`;
    `SND:num#(complex->complex)->complex->complex`;
    `\p:num#(complex->complex).
       (c:num->(complex->complex)->complex) (FST p) (SND p)`]
   HECKE_NEWFORMS_DILATIONS_INDEPENDENT_GEN) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`d:num`; `f:complex->complex`; `e:num`; `g:complex->complex`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `d:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dilated newforms of level n are the functions f(d z), restricted to   *)
(* the upper half-plane, with f a newform of a level l such that l * d       *)
(* divides n. They are finite in number.                                     *)
(* ------------------------------------------------------------------------- *)

let FINITE_HECKE_NEWFORMS_DILATIONS = prove
 (`!n k. ~(n = 0)
         ==> FINITE {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                     ?l. l * d divides n /\ f IN hecke_newforms k l}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\p. RESTRICTION upper_halfplane
                (\z. (SND p:complex->complex)(Cx(&(FST p)) * z)))
          ({d | d divides n} CROSS
           UNIONS (IMAGE (\l. {RESTRICTION upper_halfplane f |
                               f IN hecke_newforms k l})
                         {l | l divides n}))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_CROSS THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_UNIONS; FINITE_IMAGE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_HECKE_NEWFORMS THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `d:num`] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `l * 0 divides n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`; `RESTRICTION upper_halfplane (f:complex->complex)`] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION; DILATION_IN_UPPER_HALFPLANE];
    UNDISCH_TAC `l * d divides n` THEN CONV_TAC NUMBER_RULE;
    EXISTS_TAC `l:num` THEN CONJ_TAC THENL
     [UNDISCH_TAC `l * d divides n` THEN CONV_TAC NUMBER_RULE;
      EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* They span the cusp forms for Gamma_1(n), and those of them with l not n   *)
(* span the old subspace, by induction on n: a form is the sum of an old     *)
(* form and of a new form, the new form is a combination of the newforms of  *)
(* level n, and the old form is a sum of functions u(z) + v(p z) with u and  *)
(* v of the level n DIV p.                                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_DILATIONS_EXPANSION_LEMMA = prove
 (`!n k. ~(n = 0)
         ==> (!f. f IN cusp_oldforms k n
                  ==> ?c. !z. z IN upper_halfplane
                              ==> f z =
                                  vsum {RESTRICTION upper_halfplane
                                         (\z. g(Cx(&d) * z)) |
                                        ?l. l * d divides n /\ ~(l = n) /\
                                            g IN hecke_newforms k l}
                                       (\h. c h * h z)) /\
             (!f. f IN cusp_forms k (congruence_subgroup_1 n)
                  ==> ?c. !z. z IN upper_halfplane
                              ==> f z =
                                  vsum {RESTRICTION upper_halfplane
                                         (\z. g(Cx(&d) * z)) |
                                        ?l. l * d divides n /\
                                            g IN hecke_newforms k l}
                                       (\h. c h * h z))`,
  let lemma_add = prove
   (`!b f1 f2.
        FINITE b /\
        (?a. !z. z IN upper_halfplane
                 ==> f1 z = vsum b (\h:complex->complex. a h * h z)) /\
        (?a. !z. z IN upper_halfplane
                 ==> f2 z = vsum b (\h:complex->complex. a h * h z))
        ==> ?a. !z. z IN upper_halfplane
                    ==> f1 z + f2 z = vsum b (\h. a h * h z)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `a1:(complex->complex)->complex`)
     (X_CHOOSE_TAC `a2:(complex->complex)->complex`))) THEN
    EXISTS_TAC `\h:complex->complex. a1 h + a2 h:complex` THEN
    ASM_SIMP_TAC[COMPLEX_ADD_RDISTRIB; VSUM_ADD])
  and lemma_mem = prove
   (`!b g. FINITE b /\ RESTRICTION upper_halfplane g IN b
           ==> ?a. !z. z IN upper_halfplane
                       ==> g z = vsum b (\h:complex->complex. a h * h z)`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
     `\h:complex->complex.
        if h = RESTRICTION upper_halfplane g then Cx(&1) else Cx(&0)` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `vsum b (\h:complex->complex.
                if h = RESTRICTION upper_halfplane g
                then RESTRICTION upper_halfplane g z else vec 0)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[VSUM_DELTA] THEN ASM_SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]])
  and lemma_comb = prove
   (`!(s:A->bool) (u:A->complex->complex) c b f.
        FINITE s /\ FINITE b /\
        (!z. z IN upper_halfplane ==> f z = vsum s (\i. c i * u i z)) /\
        (!i. i IN s
             ==> ?a. !z. z IN upper_halfplane
                         ==> u i z = vsum b (\h:complex->complex. a h * h z))
        ==> ?a. !z. z IN upper_halfplane
                    ==> f z = vsum b (\h. a h * h z)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "f") MP_TAC))) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `a:A->(complex->complex)->complex` THEN
    DISCH_THEN(LABEL_TAC "u") THEN
    EXISTS_TAC `\h:complex->complex. vsum s (\i:A. c i * a i h)` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "f" (fun th -> GEN_REWRITE_TAC LAND_CONV
     [MATCH_MP th (ASSUME `z IN upper_halfplane`)]) THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "u" (fun th -> REWRITE_TAC[MATCH_MP (MATCH_MP th
      (ASSUME `(i:A) IN s`)) (ASSUME `z IN upper_halfplane`)]) THEN
    ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL]) in
  let lemma_gen = prove
   (`!k (b:num->(complex->complex)->bool) bo.
        (!n. ~(n = 0) ==> FINITE(b n) /\ FINITE(bo n) /\ bo n SUBSET b n) /\
        (!n h. h IN b n ==> RESTRICTION upper_halfplane h = h) /\
        (!n q h. ~(n = 0) /\ q divides n /\ ~(q = n) /\ h IN b q
                 ==> h IN bo n) /\
        (!n q p h. ~(n = 0) /\ ~(p = 0) /\ q * p divides n /\ ~(q = n) /\
                   h IN b q
                   ==> RESTRICTION upper_halfplane (\z. h(Cx(&p) * z)) IN
                       bo n) /\
        (!n h. ~(n = 0) /\
               h IN {RESTRICTION upper_halfplane f | f IN hecke_newforms k n}
               ==> h IN b n)
        ==> !n. ~(n = 0)
                ==> (!f. f IN cusp_oldforms k n
                         ==> ?a. !z. z IN upper_halfplane
                                     ==> f z = vsum (bo n) (\h. a h * h z)) /\
                    (!f. f IN cusp_forms k (congruence_subgroup_1 n)
                         ==> ?a. !z. z IN upper_halfplane
                                     ==> f z = vsum (b n) (\h. a h * h z))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
     (LABEL_TAC "ext") (CONJUNCTS_THEN2 (LABEL_TAC "mono")
       (CONJUNCTS_THEN2 (LABEL_TAC "dil") (LABEL_TAC "new"))))) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "IH") THEN DISCH_TAC THEN
    USE_THEN "fin" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `~(n = 0)`)) THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [X_GEN_TAC `g:complex->complex` THEN REWRITE_TAC[IN_CUSP_OLDFORMS] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:num->complex->complex`
         (X_CHOOSE_THEN `v:num->complex->complex`
           (CONJUNCTS_THEN2 (LABEL_TAC "uv") (LABEL_TAC "g"))))) THEN
      MATCH_MP_TAC(ISPECL
       [`{p | prime p /\ p divides n}`;
        `\(p:num) (z:complex).
            (u:num->complex->complex) p z + v p (Cx(&p) * z)`;
        `\p:num. Cx(&1)`] lemma_comb) THEN
      ASM_SIMP_TAC[FINITE_PRIME_FACTORS; COMPLEX_MUL_LID] THEN
      X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "uv" (MP_TAC o SPEC `p:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      SUBGOAL_THEN `~(p = 0) /\ ~(q = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~(p * q = 0)` THEN
        ASM_SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM; PRIME_GE_2];
        ALL_TAC] THEN
      SUBGOAL_THEN `(q:num) < p * q /\ ~(q = p * q)` STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `(q:num) < pq ==> q < pq /\ ~(q = pq)`) THEN
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `q = 1 * q`] THEN
        ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
        UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(p * q) DIV p = q` SUBST1_TAC THENL
       [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
      STRIP_TAC THEN
      USE_THEN "IH" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_THEN(fun th ->
        MP_TAC(MATCH_MP th (ASSUME
         `(u:num->complex->complex) p IN
          cusp_forms k (congruence_subgroup_1 q)`)) THEN
        MP_TAC(MATCH_MP th (ASSUME
         `(v:num->complex->complex) p IN
          cusp_forms k (congruence_subgroup_1 q)`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `av:(complex->complex)->complex`
       (LABEL_TAC "av")) THEN
      DISCH_THEN(X_CHOOSE_THEN `au:(complex->complex)->complex`
       (LABEL_TAC "au")) THEN
      USE_THEN "fin" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `~(q = 0)`)) THEN
      MATCH_MP_TAC lemma_add THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`(b:num->(complex->complex)->bool) q`;
          `\h:complex->complex. h`;
          `au:(complex->complex)->complex`] lemma_comb) THEN
        ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC lemma_mem THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "ext" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(h:complex->complex) IN b (q:num)`)]) THEN
        USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `q:num` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC(ISPECL
         [`(b:num->(complex->complex)->bool) q`;
          `\(h:complex->complex) (z:complex). h(Cx(&p) * z)`;
          `av:(complex->complex)->complex`] lemma_comb) THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
          USE_THEN "av" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE];
          X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
          MATCH_MP_TAC lemma_mem THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "dil" MATCH_MP_TAC THEN EXISTS_TAC `q:num` THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE]];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "old") THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
      CUSP_FORMS_OLDFORMS_NEWFORMS_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
     (X_CHOOSE_THEN `w:complex->complex` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `?a. !z. z IN upper_halfplane
              ==> g z + w z =
                  vsum ((b:num->(complex->complex)->bool) n)
                       (\h. a h * h z)`
    MP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC lemma_add THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "old" (MP_TAC o C MATCH_MP
       (ASSUME `g IN cusp_oldforms k n`)) THEN
      DISCH_THEN(X_CHOOSE_TAC `a:(complex->complex)->complex`) THEN
      MATCH_MP_TAC(ISPECL
       [`(bo:num->(complex->complex)->bool) n`;
        `\h:complex->complex. h`;
        `a:(complex->complex)->complex`] lemma_comb) THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC lemma_mem THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:complex->complex) IN b (n:num)` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "ext" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(h:complex->complex) IN b (n:num)`)]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC(ISPECL
       [`{RESTRICTION upper_halfplane f | f IN hecke_newforms k n}`;
        `\h:complex->complex. h`;
        `\h:complex->complex.
           petersson_product_on (congruence_subgroup_1 n) k w h /
           petersson_product_on (congruence_subgroup_1 n) k h h`]
       lemma_comb) THEN
      ASM_SIMP_TAC[FINITE_HECKE_NEWFORMS] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC HECKE_NEWFORMS_EXPANSION THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC lemma_mem THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(h:complex->complex) IN b (n:num)` ASSUME_TAC THENL
         [USE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "ext" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(h:complex->complex) IN b (n:num)`)]) THEN
        FIRST_ASSUM ACCEPT_TAC]]) in
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:int`;
    `\n. {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
          ?l. l * d divides n /\ g IN hecke_newforms k l}`;
    `\n. {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
          ?l. l * d divides n /\ ~(l = n) /\ g IN hecke_newforms k l}`]
   lemma_gen) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(ACCEPT_TAC o SPEC `n:num`)] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ c /\ (a /\ c ==> b) ==> a /\ b /\ c`) THEN
    ASM_SIMP_TAC[FINITE_HECKE_NEWFORMS_DILATIONS] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FINITE_SUBSET) THEN
      ASM_SIMP_TAC[FINITE_HECKE_NEWFORMS_DILATIONS]];
    REWRITE_TAC[FORALL_IN_GSPEC; RESTRICTION_IDEMP];
    MAP_EVERY X_GEN_TAC [`m:num`; `q:num`] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT DISCH_TAC THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `d:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `d:num`] THEN
    REWRITE_TAC[] THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`l * d divides q`; `(q:num) divides m`] THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(q:num = m)` THEN REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `m * d divides q` THEN CONV_TAC NUMBER_RULE];
    MAP_EVERY X_GEN_TAC [`m:num`; `q:num`; `p:num`] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT DISCH_TAC THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `d:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `d * p:num`] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`l * d divides q`; `q * p divides m`] THEN
        CONV_TAC NUMBER_RULE;
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(q:num = m)` THEN REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
         [UNDISCH_TAC `q * p divides m` THEN CONV_TAC NUMBER_RULE;
          UNDISCH_TAC `m * d divides q` THEN CONV_TAC NUMBER_RULE]];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; DILATION_IN_UPPER_HALFPLANE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_MUL_ASSOC]];
    X_GEN_TAC `m:num` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `g:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `1`] THEN
    REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX] THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_REFL]]);;

let HECKE_NEWFORMS_DILATIONS_EXPANSION = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> ?c. !z. z IN upper_halfplane
                    ==> f z =
                        vsum {RESTRICTION upper_halfplane
                               (\z. g(Cx(&d) * z)) |
                              ?l. l * d divides n /\ g IN hecke_newforms k l}
                             (\h. c h * h z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`]
    HECKE_NEWFORMS_DILATIONS_EXPANSION_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC);;

let CUSP_OLDFORMS_HECKE_NEWFORMS_DILATIONS_EXPANSION = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_oldforms k n
        ==> ?c. !z. z IN upper_halfplane
                    ==> f z =
                        vsum {RESTRICTION upper_halfplane
                               (\z. g(Cx(&d) * z)) |
                              ?l. l * d divides n /\ ~(l = n) /\
                                  g IN hecke_newforms k l}
                             (\h. c h * h z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`]
    HECKE_NEWFORMS_DILATIONS_EXPANSION_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The dilated newforms of level n are linearly independent, so the          *)
(* coefficients of an expansion are unique.                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_DILATIONS_INDEPENDENT = prove
 (`!n k c.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
             ==> vsum {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                       ?l. l * d divides n /\ f IN hecke_newforms k l}
                      (\h. c h * h z) = Cx(&0))
        ==> !h. h IN {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                      ?l. l * d divides n /\ f IN hecke_newforms k l}
                ==> c h = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS_DILATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?dl ff. !h. h IN {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                      ?l. l * d divides n /\ f IN hecke_newforms k l}
                ==> ?l. l * dl h divides n /\
                        ff h IN hecke_newforms k l /\
                        RESTRICTION upper_halfplane
                         (\z. (ff h:complex->complex)
                              (Cx(&(dl h:num)) * z)) = h`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
         ?l. l * d divides n /\ f IN hecke_newforms k l}` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`dl:(complex->complex)->num`;
    `ff:(complex->complex)->complex->complex`] THEN
  DISCH_THEN(LABEL_TAC "sk") THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "rel") THEN
  SUBGOAL_THEN
   `!h. h IN b
        ==> ~((dl:(complex->complex)->num) h = 0) /\
            (?l. ~(l = 0) /\
                 (ff:(complex->complex)->complex->complex) h IN
                 hecke_newforms k l) /\
            RESTRICTION upper_halfplane (\z. ff h (Cx(&(dl h)) * z)) = h /\
            (!z. z IN upper_halfplane
                 ==> ff h (Cx(&(dl h)) * z) = h z)`
  (LABEL_TAC "sk'") THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "sk" (MP_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN b`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(l = 0) /\ ~((dl:(complex->complex)->num) h = 0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM MULT_EQ_0] THEN
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides n` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [SYM th]) THEN
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MATCH_MP_TAC HECKE_NEWFORMS_DILATIONS_INDEPENDENT_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `dl:(complex->complex)->num`;
    `ff:(complex->complex)->complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "sk'" (MP_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN b`)) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`h:complex->complex`; `h':complex->complex`] THEN
    STRIP_TAC THEN
    USE_THEN "sk'" (fun th ->
      GEN_REWRITE_TAC LAND_CONV
       [SYM(el 2 (CONJUNCTS(MATCH_MP th
         (ASSUME `(h:complex->complex) IN b`))))] THEN
      GEN_REWRITE_TAC RAND_CONV
       [SYM(el 2 (CONJUNCTS(MATCH_MP th
         (ASSUME `(h':complex->complex) IN b`))))]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "sk'" (MP_TAC o C MATCH_MP
     (ASSUME `(h':complex->complex) IN b`)) THEN
    ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "rel" (fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM(MATCH_MP th
        (ASSUME `z IN upper_halfplane`))]) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "sk'" (MP_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN b`)) THEN
    ASM_SIMP_TAC[]]);;

let HECKE_NEWFORMS_DILATIONS_EXPANSION_UNIQUE = prove
 (`!n k c c'.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
             ==> vsum {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                       ?l. l * d divides n /\ f IN hecke_newforms k l}
                      (\h. c h * h z) =
                 vsum {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                       ?l. l * d divides n /\ f IN hecke_newforms k l}
                      (\h. c' h * h z))
        ==> !h. h IN {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                      ?l. l * d divides n /\ f IN hecke_newforms k l}
                ==> c h = c' h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `\h:complex->complex. (c:(complex->complex)->complex) h - c' h`]
   HECKE_NEWFORMS_DILATIONS_INDEPENDENT) THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS_DILATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB] THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let HECKE_NEWFORMS_DILATIONS_INDEPENDENT_SUBSET = prove
 (`!n k t a.
        ~(n = 0) /\
        t SUBSET {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                  ?l. l * d divides n /\ f IN hecke_newforms k l} /\
        (!z. z IN upper_halfplane ==> vsum t (\h. a h * h z) = Cx(&0))
        ==> !h. h IN t ==> a h = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `\h. if h IN t then (a:(complex->complex)->complex) h else Cx(&0)`]
   HECKE_NEWFORMS_DILATIONS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [SYM(MATCH_MP th (ASSUME `z IN upper_halfplane`))]) THEN
    TRANS_TAC EQ_TRANS
     `vsum t (\h:complex->complex.
                (if h IN t then a h else Cx(&0)) * h z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The basis theorem: the dilated newforms of level n are a basis of the     *)
(* module of the cusp forms for Gamma_1(n), and their number is its          *)
(* dimension.                                                                *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_DILATIONS_BASIS = prove
 (`!n k. ~(n = 0)
         ==> module_basis complex_ring
              (cusp_forms_module k (congruence_subgroup_1 n))
              {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
               ?l. l * d divides n /\ f IN hecke_newforms k l}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS_DILATIONS) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HECKE_NEWFORMS_DILATIONS_INDEPENDENT) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
     ?l. l * d divides n /\ f IN hecke_newforms k l} SUBSET
    group_carrier(FST(cusp_forms_module k (congruence_subgroup_1 n)))`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `d:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC IN_CUSP_FORMS_MODULE THEN
    MATCH_MP_TAC HECKE_NEWFORMS_DILATION_CUSP_FORMS THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
         ?l. l * d divides n /\ f IN hecke_newforms k l}` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "exp") THEN
  DISCH_THEN(LABEL_TAC "ind") THEN DISCH_TAC THEN
  SUBST1_TAC(SYM(ISPEC `cusp_forms_module k (congruence_subgroup_1 n)`
    PAIR)) THEN
  REWRITE_TAC[module_basis] THEN REWRITE_TAC[PAIR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_CUSP_FORMS_MODULE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`;
        `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
        `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
        `b:(complex->complex)->bool`] MODULE_SPAN_SUBSET) THEN
      REWRITE_TAC[PAIR; MODULE_CUSP_FORMS_MODULE];
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [CUSP_FORMS_MODULE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "exp" (MP_TAC o C MATCH_MP
       (ASSUME `f IN cusp_forms k (congruence_subgroup_1 n)`)) THEN
      DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)->complex`) THEN
      MATCH_MP_TAC IN_MODULE_SPAN_CUSP_FORMS_MODULE THEN
      EXISTS_TAC `c:(complex->complex)->complex` THEN ASM_REWRITE_TAC[]]]);;

let HAS_SIZE_HECKE_NEWFORMS_DILATIONS = prove
 (`!n k. ~(n = 0)
         ==> {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
              ?l. l * d divides n /\ f IN hecke_newforms k l}
             HAS_SIZE
             module_dimension complex_ring
              (cusp_forms_module k (congruence_subgroup_1 n))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_HECKE_NEWFORMS_DILATIONS] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
    `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
    `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
      ?l. l * d divides n /\ f IN hecke_newforms k l}`]
   MODULE_DIMENSION_EQ_CARD) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE;
               HECKE_NEWFORMS_DILATIONS_BASIS;
               FINITE_HECKE_NEWFORMS_DILATIONS]);;

(* ------------------------------------------------------------------------- *)
(* The dimension formula: the dimension of the cusp forms for Gamma_1(n) is  *)
(* the sum over the divisors l of n of the number tau(n DIV l) of divisors   *)
(* of n DIV l times the number of newforms of level l (which is the          *)
(* dimension of the new subspace of level l, HAS_SIZE_HECKE_NEWFORMS).       *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_MODULE_DIMENSION_HECKE_NEWFORMS = prove
 (`!n k. ~(n = 0)
         ==> module_dimension complex_ring
              (cusp_forms_module k (congruence_subgroup_1 n)) =
             nsum {l | l divides n}
                  (\l. tau(n DIV l) *
                       CARD {RESTRICTION upper_halfplane f |
                             f IN hecke_newforms k l})`,
  let lemma = prove
   (`!n l. ~(n = 0) /\ l divides n
           ==> ~(l = 0) /\ ~(n DIV l = 0) /\
               !d. l * d divides n <=> d divides n DIV l`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `q:num` SUBST1_TAC o GEN_REWRITE_RULE I [divides])) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DIV_MULT] THEN GEN_TAC THEN
    UNDISCH_TAC `~(l = 0)` THEN CONV_TAC NUMBER_RULE) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HAS_SIZE_HECKE_NEWFORMS_DILATIONS) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  SUBGOAL_THEN
   `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
     ?l. l * d divides n /\ f IN hecke_newforms k l} =
    UNIONS (IMAGE
     (\l. IMAGE (\p. RESTRICTION upper_halfplane
                      (\z. (SND p:complex->complex)(Cx(&(FST p)) * z)))
                ({d | d divides n DIV l} CROSS
                 {RESTRICTION upper_halfplane f | f IN hecke_newforms k l}))
     {l | l divides n})`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`f:complex->complex`; `d:num`] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(l:num) divides n` ASSUME_TAC THENL
       [UNDISCH_TAC `l * d divides n` THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      MP_TAC(SPECL [`n:num`; `l:num`] lemma) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(d:num) divides n DIV l` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC
       [`d:num`; `RESTRICTION upper_halfplane (f:complex->complex)`] THEN
      SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `0 divides n DIV l` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        ASM_SIMP_TAC[RESTRICTION; DILATION_IN_UPPER_HALFPLANE];
        FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `l:num`] lemma) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`d:num`; `g:complex->complex`] THEN
      REWRITE_TAC[IN_RESTRICTION_HECKE_NEWFORMS] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`g:complex->complex`; `d:num`] THEN
      REWRITE_TAC[] THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNIONS_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `l:num`] lemma) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_CROSS THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_HECKE_NEWFORMS];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `l':num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `l:num`] lemma) THEN
    MP_TAC(SPECL [`n:num`; `l':num`] lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    X_GEN_TAC `h:complex->complex` THEN
    REWRITE_TAC[EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                IN_RESTRICTION_HECKE_NEWFORMS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `g:complex->complex`
        STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `d':num` (X_CHOOSE_THEN `g':complex->complex`
        STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC `~(l:num = l')` THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`k:int`; `l:num`; `l':num`; `d:num`; `d':num`;
      `g:complex->complex`; `g':complex->complex`]
     HECKE_NEWFORMS_DILATION_EQ) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 divides n DIV l` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 divides n DIV l'` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      REWRITE_TAC[GSYM RESTRICTION_EXTENSION] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `h:complex->complex` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `l:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `l:num`] lemma) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tau] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC FINITE_CROSS THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_HECKE_NEWFORMS]] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ;
                IN_RESTRICTION_HECKE_NEWFORMS; RESTRICTION_EXTENSION] THEN
    MAP_EVERY X_GEN_TAC
     [`d:num`; `g:complex->complex`; `d':num`; `g':complex->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `l:num`; `l:num`; `d:num`; `d':num`;
      `g:complex->complex`; `g':complex->complex`]
     HECKE_NEWFORMS_DILATION_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 divides n DIV l` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CARD_CROSS THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_HECKE_NEWFORMS]);;

let CUSP_FORMS_MODULE_DIMENSION_CUSP_NEWFORMS = prove
 (`!n k. ~(n = 0)
         ==> module_dimension complex_ring
              (cusp_forms_module k (congruence_subgroup_1 n)) =
             nsum {l | l divides n}
                  (\l. tau(n DIV l) *
                       module_dimension complex_ring
                        (subgroup_generated
                          (FST(cusp_forms_module k (congruence_subgroup_1 l)))
                          {RESTRICTION upper_halfplane f |
                           f IN cusp_newforms k l},
                         SND(cusp_forms_module k (congruence_subgroup_1 l))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORMS_MODULE_DIMENSION_HECKE_NEWFORMS] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `l:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`l:num`; `k:int`] HAS_SIZE_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[HAS_SIZE]] THEN
  DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides n` THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The old subspace: the dilated newforms f(d z) with f of a level l other   *)
(* than n are a basis of the submodule of the old forms. (Those with l = n,  *)
(* the newforms of level n, are a basis of the new subspace:                 *)
(* HECKE_NEWFORMS_BASIS of Modular/newforms.ml.)                             *)
(* ------------------------------------------------------------------------- *)

let CUSP_OLDFORMS_HECKE_NEWFORMS_DILATIONS_BASIS = prove
 (`!n k. ~(n = 0)
         ==> module_basis complex_ring
              (subgroup_generated
                (FST(cusp_forms_module k (congruence_subgroup_1 n)))
                {RESTRICTION upper_halfplane f | f IN cusp_oldforms k n},
               SND(cusp_forms_module k (congruence_subgroup_1 n)))
              {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
               ?l. l * d divides n /\ ~(l = n) /\ f IN hecke_newforms k l}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
    `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
    `{RESTRICTION upper_halfplane f | f IN cusp_oldforms k n}`;
    `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
      ?l. l * d divides n /\ ~(l = n) /\ f IN hecke_newforms k l}`]
   MODULE_BASIS_SUBMODULE) THEN
  ASM_SIMP_TAC[PAIR; MODULE_CUSP_FORMS_MODULE; SUBMODULE_CUSP_OLDFORMS] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
     ?l. l * d divides n /\ ~(l = n) /\ f IN hecke_newforms k l} SUBSET
    {RESTRICTION upper_halfplane f | f IN cusp_oldforms k n} /\
    {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
     ?l. l * d divides n /\ ~(l = n) /\ f IN hecke_newforms k l} SUBSET
    {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
     ?l. l * d divides n /\ f IN hecke_newforms k l}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `d:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THENL
     [EXISTS_TAC `\z. (f:complex->complex)(Cx(&d) * z)` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC HECKE_NEWFORMS_DILATION_CUSP_OLDFORMS THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`f:complex->complex`; `d:num`] THEN
      REWRITE_TAC[] THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HECKE_NEWFORMS_DILATIONS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(SYM(ISPEC `cusp_forms_module k (congruence_subgroup_1 n)`
    PAIR)) THEN
  REWRITE_TAC[module_basis] THEN REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS_DILATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_MONO THEN
    EXISTS_TAC
     `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
       ?l. l * d divides n /\ f IN hecke_newforms k l}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
      `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
      `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
        ?l. l * d divides n /\ ~(l = n) /\ f IN hecke_newforms k l}`;
      `{RESTRICTION upper_halfplane f | f IN cusp_oldforms k n}`]
     MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBMODULE_CUSP_OLDFORMS] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:(complex->complex)->bool) SUBSET t ==> c INTER s SUBSET t`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
      CUSP_OLDFORMS_HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)->complex`) THEN
    MATCH_MP_TAC IN_MODULE_SPAN_CUSP_FORMS_MODULE THEN
    EXISTS_TAC `c:(complex->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
         ?l. l * d divides n /\ f IN hecke_newforms k l}` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `{RESTRICTION upper_halfplane f | f IN cusp_oldforms k n}` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CUSP_FORMS_MODULE; SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `g:complex->complex` THEN
      ASM_SIMP_TAC[CUSP_OLDFORMS_IMP_CUSP_FORMS]]]);;

(* ------------------------------------------------------------------------- *)
(* Systems of eigenvalues. A cusp form g for Gamma_1(n), not 0, that is an   *)
(* eigenfunction of the T_m of level n for all m coprime to d belongs to     *)
(* exactly one newform f, of a level l dividing n: the eigenvalues are the   *)
(* a_m(f) for m coprime to d * n, and g is a linear combination of the       *)
(* f(e z), e dividing n DIV l.                                               *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_EIGENFUNCTION_HECKE_NEWFORMS = prove
 (`!n k d g lam.
        ~(n = 0) /\ ~(d = 0) /\
        g IN cusp_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!m z. ~(m = 0) /\ coprime(m,d) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k g z = lam m * g z)
        ==> ?l f. l divides n /\ f IN hecke_newforms k l /\
                  (!m. ~(m = 0) /\ coprime(m,d * n)
                       ==> lam m = qcoefficient (&1) f m) /\
                  (?c. !z. z IN upper_halfplane
                           ==> g z = vsum {e | e divides n DIV l}
                                          (\e. c e * f(Cx(&e) * z))) /\
                  (!l' f'. ~(l' = 0) /\ f' IN hecke_newforms k l' /\
                           (!m. ~(m = 0) /\ coprime(m,d * n)
                                ==> lam m = qcoefficient (&1) f' m)
                           ==> l' = l /\
                               !z. z IN upper_halfplane ==> f' z = f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
     (LABEL_TAC "eig"))))) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HECKE_NEWFORMS_DILATIONS_INDEPENDENT) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS_DILATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?ll dl ff.
        !h. h IN {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
                  ?l. l * d divides n /\ f IN hecke_newforms k l}
            ==> ll h * dl h divides n /\
                ff h IN hecke_newforms k (ll h) /\
                RESTRICTION upper_halfplane
                 (\z. (ff h:complex->complex) (Cx(&(dl h:num)) * z)) = h`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
         ?l. l * d divides n /\ f IN hecke_newforms k l}` THEN
  DISCH_THEN(X_CHOOSE_THEN `ll:(complex->complex)->num`
   (X_CHOOSE_THEN `dl:(complex->complex)->num`
     (X_CHOOSE_THEN `ff:(complex->complex)->complex->complex`
       (LABEL_TAC "sk")))) THEN
  DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "ind") THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex`
   (LABEL_TAC "exp")) THEN
  SUBGOAL_THEN
   `!h. h IN b
        ==> ~((ll:(complex->complex)->num) h = 0) /\
            ~((dl:(complex->complex)->num) h = 0) /\
            ll h divides n /\ ll h * dl h divides n /\
            (ff:(complex->complex)->complex->complex) h IN
            hecke_newforms k (ll h) /\
            RESTRICTION upper_halfplane (\z. ff h (Cx(&(dl h)) * z)) = h /\
            (!z. z IN upper_halfplane ==> ff h (Cx(&(dl h)) * z) = h z) /\
            (!m z. ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
                   ==> hecke_operator_level n m k h z =
                       qcoefficient (&1) (ff h) m * h z)`
  (LABEL_TAC "sk'") THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "sk" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN b`)) THEN
    SUBGOAL_THEN
     `~((ll:(complex->complex)->num) h = 0) /\
      ~((dl:(complex->complex)->num) h = 0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM MULT_EQ_0] THEN
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides n` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> (ff:(complex->complex)->complex->complex) h
              (Cx(&((dl:(complex->complex)->num) h)) * z) = h z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [SYM th]) THEN
      ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(ll:(complex->complex)->num) h * dl h divides n` THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `hecke_operator_level n m k
       (\z. (ff:(complex->complex)->complex->complex) h
            (Cx(&((dl:(complex->complex)->num) h)) * z)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
       [GSYM(MATCH_MP th (ASSUME `z IN upper_halfplane`))]) THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION THEN
      EXISTS_TAC `(ll:(complex->complex)->num) h` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m h. ~(m = 0) /\ coprime(m,d * n) /\ h IN b
          ==> (c:(complex->complex)->complex) h *
              (qcoefficient (&1)
                ((ff:(complex->complex)->complex->complex) h) m - lam m) =
              Cx(&0)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `m:num` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [COPRIME_RMUL] THEN
    STRIP_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\h. (c:(complex->complex)->complex) h *
          (qcoefficient (&1)
            ((ff:(complex->complex)->complex->complex) h) m - lam m)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_RING
     `(c * (a - l)) * h:complex = c * a * h - l * c * h`] THEN
    ASM_SIMP_TAC[VSUM_SUB; VSUM_COMPLEX_LMUL] THEN
    USE_THEN "exp" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `z IN upper_halfplane`))]) THEN
    USE_THEN "eig" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `~(m = 0)`) (CONJ (ASSUME `coprime(m:num,d)`)
        (ASSUME `z IN upper_halfplane`))))]) THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `hecke_operator_level n m k
       (\z. vsum b (\h. (c:(complex->complex)->complex) h * h z)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "exp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n:num`; `m:num`; `k:int`;
      `\(h:complex->complex) (z:complex).
          (c:(complex->complex)->complex) h * h z`;
      `b:(complex->complex)->bool`] HECKE_OPERATOR_LEVEL_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?h0. h0 IN b /\ ~((c:(complex->complex)->complex) h0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    REMOVE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "exp" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `z IN upper_halfplane`)]) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  USE_THEN "sk'" (MP_TAC o C MATCH_MP
   (ASSUME `(h0:complex->complex) IN b`)) THEN
  ABBREV_TAC `l0 = (ll:(complex->complex)->num) h0` THEN
  ABBREV_TAC `f0 = (ff:(complex->complex)->complex->complex) h0` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ~(m = 0) /\ coprime(m,d * n) ==> lam m = qcoefficient (&1) f0 m`
  (LABEL_TAC "lam") THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    USE_THEN "key" (MP_TAC o C MATCH_MP
     (CONJ (ASSUME `~(m = 0)`) (CONJ (ASSUME `coprime(m:num,d * n)`)
        (ASSUME `(h0:complex->complex) IN b`)))) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l' f'. ~(l' = 0) /\ f' IN hecke_newforms k l' /\
            (!m. ~(m = 0) /\ coprime(m,d * n)
                 ==> lam m = qcoefficient (&1) f' m)
            ==> l' = l0 /\ !z. z IN upper_halfplane ==> f' z = f0 z`
  (LABEL_TAC "uniq") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `d * n:num`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(lam:num->complex) m` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "lam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`l0:num`; `f0:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `\e. (c:(complex->complex)->complex)
        (RESTRICTION upper_halfplane (\z. f0(Cx(&e) * z)))` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "exp" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `z IN upper_halfplane`)]) THEN
  SUBGOAL_THEN
   `!e. e divides n DIV l0 ==> ~(e = 0) /\ l0 * e divides n`
  (LABEL_TAC "E") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `l0:num`; `e:num`] DIVIDES_DIVIDES_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `l0 * 0 divides n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (IMAGE (\e. RESTRICTION upper_halfplane
                      (\z. (f0:complex->complex)(Cx(&e) * z)))
                {e | e divides n DIV l0})
         (\h. (c:(complex->complex)->complex) h * h z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`f0:complex->complex`; `e:num`] THEN
      REWRITE_TAC[] THEN EXISTS_TAC `l0:num` THEN
      USE_THEN "E" (MP_TAC o C MATCH_MP
       (ASSUME `(e:num) divides n DIV l0`)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(h IN IMAGE (\e. RESTRICTION upper_halfplane
                         (\z. (f0:complex->complex)(Cx(&e) * z)))
                   {e | e divides n DIV l0})` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `(dl:(complex->complex)->num) h` THEN
    USE_THEN "sk'" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN b`)) THEN
    USE_THEN "uniq" (MP_TAC o SPECL
     [`(ll:(complex->complex)->num) h`;
      `(ff:(complex->complex)->complex->complex) h`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      USE_THEN "key" (MP_TAC o C MATCH_MP
       (CONJ (ASSUME `~(m = 0)`) (CONJ (ASSUME `coprime(m:num,d * n)`)
          (ASSUME `(h:complex->complex) IN b`)))) THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[MATCH_MP DILATION_IN_UPPER_HALFPLANE
       (ASSUME `~((dl:(complex->complex)->num) h = 0)`)];
      MATCH_MP_TAC DIVIDES_DIVIDES_DIV_IMP THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `l0:num`] DIVIDES_DIV_SELF) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `e':num`] THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `l0:num`; `l0:num`; `e:num`; `e':num`;
      `f0:complex->complex`; `f0:complex->complex`]
     HECKE_NEWFORMS_DILATION_EQ) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    USE_THEN "E" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(e:num) divides n DIV l0`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(e':num) divides n DIV l0`))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The forms with the eigenvalues of a given newform f of level l: there are *)
(* such forms for Gamma_1(n) only if l divides n, and they are the linear    *)
(* combinations of the f(e z), e dividing n DIV l. For n = l they are the    *)
(* multiples of f (multiplicity one in the space of all cusp forms of level  *)
(* l, not only in the new subspace).                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_VSUM_HECKE_NEWFORMS_DILATIONS = prove
 (`!n l m k f c z.
        ~(n = 0) /\ l divides n /\ f IN hecke_newforms k l /\
        ~(m = 0) /\ coprime(m,n DIV l) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k
             (\z. vsum {e | e divides n DIV l} (\e. c e * f(Cx(&e) * z))) z =
            qcoefficient (&1) f m *
            vsum {e | e divides n DIV l} (\e. c e * f(Cx(&e) * z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {e | e divides n DIV l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `l:num`] DIVIDES_DIV_SELF) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `m:num`; `k:int`;
    `\(e:num) (z:complex). (c:num->complex) e *
                           (f:complex->complex)(Cx(&e) * z)`;
    `{e | e divides n DIV l}`] HECKE_OPERATOR_LEVEL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `m:num`; `k:int`; `(c:num->complex) e`;
    `\z:complex. (f:complex->complex)(Cx(&e) * z)`]
   HECKE_OPERATOR_LEVEL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `t = a * x ==> c * t = a * c * x`) THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION_GEN THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `l:num`; `e:num`] DIVIDES_DIVIDES_DIV) THEN
  ASM_SIMP_TAC[]);;

let CUSP_FORMS_EIGENVALUES_HECKE_NEWFORMS = prove
 (`!n l k d f g.
        ~(n = 0) /\ ~(l = 0) /\ ~(d = 0) /\
        f IN hecke_newforms k l /\
        g IN cusp_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!m z. ~(m = 0) /\ coprime(m,d) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k g z =
                   qcoefficient (&1) f m * g z)
        ==> l divides n /\
            ?c. !z. z IN upper_halfplane
                    ==> g z = vsum {e | e divides n DIV l}
                                   (\e. c e * f(Cx(&e) * z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `g:complex->complex`;
    `\m. qcoefficient (&1) (f:complex->complex) m`]
   CUSP_FORMS_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':num` (X_CHOOSE_THEN `f':complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "a") (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c:num->complex` (LABEL_TAC "exp"))
       (LABEL_TAC "uniq"))))))) THEN
  USE_THEN "uniq" (MP_TAC o SPECL [`l:num`; `f:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `c:num->complex` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "exp" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `z IN upper_halfplane`)]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`n:num`; `l':num`] DIVIDES_DIV_SELF) THEN
    UNDISCH_TAC `0 divides n DIV l'` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ASM_REWRITE_TAC[MATCH_MP DILATION_IN_UPPER_HALFPLANE
     (ASSUME `~(e = 0)`)]]);;

let HECKE_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE = prove
 (`!n k d f g.
        ~(n = 0) /\ ~(d = 0) /\
        f IN hecke_newforms k n /\
        g IN cusp_forms k (congruence_subgroup_1 n) /\
        (!m z. ~(m = 0) /\ coprime(m,d) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k g z =
                   qcoefficient (&1) f m * g z)
        ==> ?a. !z. z IN upper_halfplane ==> g z = a * f z`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!z. z IN upper_halfplane ==> g z = Cx(&0)` THENL
   [EXISTS_TAC `Cx(&0)` THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `n:num`; `k:int`; `d:num`; `f:complex->complex`;
    `g:complex->complex`] CUSP_FORMS_EIGENVALUES_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex` o CONJUNCT2) THEN
  EXISTS_TAC `(c:num->complex) 1` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_SIMP_TAC[DIV_REFL; DIVIDES_ONE; SING_GSPEC; VSUM_SING;
               COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A normalized common eigenfunction of all T_m of level n (m > 0) that is   *)
(* a cusp form has, at the indices coprime to n, the coefficients of exactly *)
(* one newform, of a level l dividing n, and it is a linear combination of   *)
(* the dilations of this newform.                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORM_LEVEL_HECKE_NEWFORMS = prove
 (`!n k g.
        ~(n = 0) /\ g IN cusp_forms k (congruence_subgroup_1 n) /\
        qcoefficient (&1) g 1 = Cx(&1) /\
        (!m. ~(m = 0)
             ==> ?a. !z. z IN upper_halfplane
                         ==> hecke_operator_level n m k g z = a * g z)
        ==> ?l f. l divides n /\ f IN hecke_newforms k l /\
                  (!m. coprime(m,n)
                       ==> qcoefficient (&1) g m = qcoefficient (&1) f m) /\
                  (?c. !z. z IN upper_halfplane
                           ==> g z = vsum {e | e divides n DIV l}
                                          (\e. c e * f(Cx(&e) * z))) /\
                  (!l' f'. ~(l' = 0) /\ f' IN hecke_newforms k l' /\
                           (!m. ~(m = 0) /\ coprime(m,n)
                                ==> qcoefficient (&1) g m =
                                    qcoefficient (&1) f' m)
                           ==> l' = l /\
                               !z. z IN upper_halfplane ==> f' z = f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig")))) THEN
  SUBGOAL_THEN
   `!m z. ~(m = 0) /\ z IN upper_halfplane
          ==> hecke_operator_level n m k g z = qcoefficient (&1) g m * g z`
  (LABEL_TAC "eig'") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o C MATCH_MP (ASSUME `~(m = 0)`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `k:int`; `g:complex->complex`; `a:complex`]
     HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!z. z IN upper_halfplane ==> g z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`&1`; `g:complex->complex`; `\z:complex. Cx(&0)`]
      QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `1`) THEN
    ASM_SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; ARITH_EQ] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `1`; `g:complex->complex`;
    `\m. qcoefficient (&1) (g:complex->complex) m`]
   CUSP_FORMS_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; COPRIME_1] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_CASES_TAC `m = 0` THENL
     [UNDISCH_THEN `m = 0` SUBST_ALL_TAC THEN
      MP_TAC(SPECL [`k:int`; `l:num`; `f:complex->complex`]
        HECKE_NEWFORMS_QCOEFFICIENT_0) THEN
      MP_TAC(ISPECL [`k:int`; `congruence_subgroup_1 n`;
                     `g:complex->complex`] CUSP_FORMS_QCOEFFICIENT_0) THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `c:num->complex` THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Characters. For a newform f of level l with the character c' mod l and    *)
(* l * d dividing n, the dilation f(d z) has the character mod n induced by  *)
(* c', and no other; so it is a form for Gamma_0(n) iff f is a form for      *)
(* Gamma_0(l).                                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_DILATION_CUSP_FORMS_CHARACTER = prove
 (`!k n l d c c' f.
        ~(n = 0) /\ l * d divides n /\
        dirichlet_character n c /\ dirichlet_character l c' /\
        f IN hecke_newforms k l /\ f IN cusp_forms_character k l c'
        ==> ((\z. f(Cx(&d) * z)) IN cusp_forms_character k n c <=>
             !j. coprime(j,n) ==> c j = c' j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(l:num) divides n /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `l * d divides n` THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `l * 0 divides n` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`l:num`; `n:num`; `c':num->complex`]
      DIRICHLET_CHARACTER_INDUCED_MULTIPLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `l:num`; `n:num`; `d:num`; `c':num->complex`;
      `\j. if coprime(j,n) then (c':num->complex) j else Cx(&0)`;
      `f:complex->complex`] CUSP_FORMS_CHARACTER_DILATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `n:num`; `c:num->complex`;
      `\j. if coprime(j,n) then (c':num->complex) j else Cx(&0)`;
      `\z. (f:complex->complex)(Cx(&d) * z)`]
     MODULAR_FORMS_CHARACTER_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
      ASM_SIMP_TAC[MODULAR_DILATION_EQ_0] THEN
      MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `l:num`] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
    MAP_EVERY EXISTS_TAC [`l:num`; `c':num->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let HECKE_NEWFORMS_DILATION_CUSP_FORMS_CONGRUENCE_SUBGROUP_0 = prove
 (`!k n l d f.
        ~(n = 0) /\ l * d divides n /\ f IN hecke_newforms k l
        ==> ((\z. f(Cx(&d) * z)) IN cusp_forms k (congruence_subgroup_0 n) <=>
             f IN cusp_forms k (congruence_subgroup_0 l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(l:num) divides n /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `l * d divides n` THEN CONV_TAC NUMBER_RULE;
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `k:int`; `f:complex->complex`]
    HECKE_NEWFORMS_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `l:num`; `d:num`; `chi_0 n`; `c':num->complex`;
    `f:complex->complex`] HECKE_NEWFORMS_DILATION_CUSP_FORMS_CHARACTER) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `f IN cusp_forms k (congruence_subgroup_0 l) <=> c' = chi_0 l`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM CUSP_FORMS_CHARACTER_CHI_0] THEN EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_CHARACTER_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `l:num`; `f:complex->complex`] THEN
      ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0;
                   CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
      MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `l:num`] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `l:num`] THEN
    ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[chi_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `coprime(j:num,l)` (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(j:num,n)`; `(l:num) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[chi_0] THEN
    SUBGOAL_THEN `coprime(j:num,l)` (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(j:num,n)`; `(l:num) divides n`] THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The basis with a character: the cusp forms for Gamma_1(n) with the        *)
(* character c mod n are spanned by the dilated newforms of level n that     *)
(* have the character c, and the cusp forms for Gamma_0(n) by the dilations  *)
(* of the newforms for Gamma_0(l). (These are subsets of the set of all      *)
(* dilated newforms of level n, so the coefficients are again unique.)       *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_CHARACTER_HECKE_NEWFORMS_DILATIONS_EXPANSION = prove
 (`!n k c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_forms_character k n c
        ==> ?a. !z. z IN upper_halfplane
                    ==> f z =
                        vsum {RESTRICTION upper_halfplane
                               (\z. g(Cx(&d) * z)) |
                              (?l. l * d divides n /\
                                   g IN hecke_newforms k l) /\
                              (\z. g(Cx(&d) * z)) IN
                              cusp_forms_character k n c}
                             (\h. a h * h z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
     (?l. l * d divides n /\ g IN hecke_newforms k l) /\
     (\z. g(Cx(&d) * z)) IN cusp_forms_character k n c} =
    {h | h IN {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
               ?l. l * d divides n /\ g IN hecke_newforms k l} /\
         h IN cusp_forms_character k n c}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `h:complex->complex` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
       (X_CHOOSE_THEN `d:num`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`g:complex->complex`; `d:num`] THEN
        REWRITE_TAC[] THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
        EXISTS_TAC `\z. (g:complex->complex)(Cx(&d) * z)` THEN
        ASM_SIMP_TAC[RESTRICTION]];
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `d:num`
         (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`g:complex->complex`; `d:num`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
      EXISTS_TAC `h:complex->complex` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `c:num->complex` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HECKE_NEWFORMS_DILATIONS_INDEPENDENT) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS_DILATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?chi. !h. h IN {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
                    ?l. l * d divides n /\ g IN hecke_newforms k l}
              ==> dirichlet_character n (chi h) /\
                  h IN cusp_forms_character k n (chi h)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `d:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(l:num) divides n /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [UNDISCH_TAC `l * d divides n` THEN CONV_TAC NUMBER_RULE;
        DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `0 divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `k:int`; `g:complex->complex`]
      HECKE_NEWFORMS_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j. if coprime(j,n) then (c':num->complex) j else Cx(&0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
      EXISTS_TAC `\z. (g:complex->complex)(Cx(&d) * z)` THEN
      SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
      MAP_EVERY EXISTS_TAC [`l:num`; `c':num->complex`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
         ?l. l * d divides n /\ g IN hecke_newforms k l}` THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:(complex->complex)->num->complex`
   (LABEL_TAC "chi")) THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "ind") THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(complex->complex)->complex`
   (LABEL_TAC "exp")) THEN
  SUBGOAL_THEN
   `!j h. h IN b
          ==> (a:(complex->complex)->complex) h *
              ((chi:(complex->complex)->num->complex) h j - c j) = Cx(&0)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `j:num` THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\h. (a:(complex->complex)->complex) h *
          ((chi:(complex->complex)->num->complex) h j - c j)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_RING
     `(a * (x - y)) * h:complex = a * x * h - y * a * h`] THEN
    SIMP_TAC[VSUM_SUB; VSUM_COMPLEX_LMUL;
             ASSUME `FINITE(b:(complex->complex)->bool)`] THEN
    USE_THEN "exp" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `z IN upper_halfplane`))]) THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `c:num->complex`; `j:num`; `f:complex->complex`;
      `z:complex`] DIAMOND_OPERATOR_CHARACTER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `diamond_operator n k j
       (\z. vsum b (\h. (a:(complex->complex)->complex) h * h z)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "exp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n:num`; `k:int`; `j:num`;
      `\(h:complex->complex) (z:complex).
          (a:(complex->complex)->complex) h * h z`;
      `b:(complex->complex)->bool`] DIAMOND_OPERATOR_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[DIAMOND_OPERATOR_CMUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "chi" (MP_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN b`)) THEN
    SIMP_TAC[ETA_AX; CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN b /\ ~((a:(complex->complex)->complex) h = Cx(&0))
        ==> h IN cusp_forms_character k n c`
  (LABEL_TAC "sup") THENL
   [X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
    USE_THEN "chi" (MP_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN b`)) THEN
    SUBGOAL_THEN `(chi:(complex->complex)->num->complex) h = c`
     (fun th -> SIMP_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    USE_THEN "key" (MP_TAC o SPECL [`j:num`; `h:complex->complex`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0];
    ALL_TAC] THEN
  EXISTS_TAC `a:(complex->complex)->complex` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "exp" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `z IN upper_halfplane`)]) THEN
  REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN
  DISJ1_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~(h IN cusp_forms_character k n c)` THEN REWRITE_TAC[] THEN
  USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_EXPANSION = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n)
        ==> ?a. !z. z IN upper_halfplane
                    ==> f z =
                        vsum {RESTRICTION upper_halfplane
                               (\z. g(Cx(&d) * z)) |
                              ?l. l * d divides n /\
                                  g IN hecke_newforms k l /\
                                  g IN cusp_forms k (congruence_subgroup_0 l)}
                             (\h. a h * h z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
     ?l. l * d divides n /\ g IN hecke_newforms k l /\
         g IN cusp_forms k (congruence_subgroup_0 l)} =
    {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
     (?l. l * d divides n /\ g IN hecke_newforms k l) /\
     (\z. g(Cx(&d) * z)) IN cusp_forms k (congruence_subgroup_0 n)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL
         [`k:int`; `n:num`; `l:num`; `d:num`; `g:complex->complex`]
         HECKE_NEWFORMS_DILATION_CUSP_FORMS_CONGRUENCE_SUBGROUP_0) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL
       [`k:int`; `n:num`; `l:num`; `d:num`; `g:complex->complex`]
       HECKE_NEWFORMS_DILATION_CUSP_FORMS_CONGRUENCE_SUBGROUP_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `chi_0 n`; `f:complex->complex`]
    CUSP_FORMS_CHARACTER_HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0]);;

let CUSP_FORMS_CHARACTER_HECKE_NEWFORMS_DILATIONS_INDEPENDENT = prove
 (`!n k c a.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
             ==> vsum {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
                       (?l. l * d divides n /\ g IN hecke_newforms k l) /\
                       (\z. g(Cx(&d) * z)) IN cusp_forms_character k n c}
                      (\h. a h * h z) = Cx(&0))
        ==> !h. h IN {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
                      (?l. l * d divides n /\ g IN hecke_newforms k l) /\
                      (\z. g(Cx(&d) * z)) IN cusp_forms_character k n c}
                ==> a h = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_NEWFORMS_DILATIONS_INDEPENDENT_SUBSET THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `k:int`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_INDEPENDENT =
 prove
 (`!n k a.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
             ==> vsum {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
                       ?l. l * d divides n /\ g IN hecke_newforms k l /\
                           g IN cusp_forms k (congruence_subgroup_0 l)}
                      (\h. a h * h z) = Cx(&0))
        ==> !h. h IN {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
                      ?l. l * d divides n /\ g IN hecke_newforms k l /\
                          g IN cusp_forms k (congruence_subgroup_0 l)}
                ==> a h = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_NEWFORMS_DILATIONS_INDEPENDENT_SUBSET THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `k:int`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let HECKE_NEWFORMS_DILATIONS_BASIS_CONGRUENCE_SUBGROUP_0 = prove
 (`!n k. ~(n = 0)
         ==> module_basis complex_ring
              (cusp_forms_module k (congruence_subgroup_0 n))
              {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
               ?l. l * d divides n /\ f IN hecke_newforms k l /\
                   f IN cusp_forms k (congruence_subgroup_0 l)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`]
    CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_INDEPENDENT) THEN
  MP_TAC(SPECL [`n:num`; `k:int`]
    CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
            ?l. l * d divides n /\ f IN hecke_newforms k l /\
                f IN cusp_forms k (congruence_subgroup_0 l)} /\
    {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
     ?l. l * d divides n /\ f IN hecke_newforms k l /\
         f IN cusp_forms k (congruence_subgroup_0 l)} SUBSET
    group_carrier(FST(cusp_forms_module k (congruence_subgroup_0 n)))`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
         ?l. l * d divides n /\ f IN hecke_newforms k l}` THEN
      ASM_SIMP_TAC[FINITE_HECKE_NEWFORMS_DILATIONS] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`f:complex->complex`; `d:num`] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC IN_CUSP_FORMS_MODULE THEN
      MP_TAC(SPECL
       [`k:int`; `n:num`; `l:num`; `d:num`; `f:complex->complex`]
       HECKE_NEWFORMS_DILATION_CUSP_FORMS_CONGRUENCE_SUBGROUP_0) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
         ?l. l * d divides n /\ f IN hecke_newforms k l /\
             f IN cusp_forms k (congruence_subgroup_0 l)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "exp") THEN DISCH_THEN(LABEL_TAC "ind") THEN
  SUBST1_TAC(SYM(ISPEC `cusp_forms_module k (congruence_subgroup_0 n)`
    PAIR)) THEN
  REWRITE_TAC[module_basis] THEN REWRITE_TAC[PAIR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_CUSP_FORMS_MODULE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`;
        `FST(cusp_forms_module k (congruence_subgroup_0 n))`;
        `SND(cusp_forms_module k (congruence_subgroup_0 n))`;
        `b:(complex->complex)->bool`] MODULE_SPAN_SUBSET) THEN
      REWRITE_TAC[PAIR; MODULE_CUSP_FORMS_MODULE];
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [CUSP_FORMS_MODULE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "exp" (MP_TAC o C MATCH_MP
       (ASSUME `f IN cusp_forms k (congruence_subgroup_0 n)`)) THEN
      DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)->complex`) THEN
      MATCH_MP_TAC IN_MODULE_SPAN_CUSP_FORMS_MODULE THEN
      EXISTS_TAC `c:(complex->complex)->complex` THEN ASM_REWRITE_TAC[]]]);;

let HAS_SIZE_HECKE_NEWFORMS_DILATIONS_CONGRUENCE_SUBGROUP_0 = prove
 (`!n k. ~(n = 0)
         ==> {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
              ?l. l * d divides n /\ f IN hecke_newforms k l /\
                  f IN cusp_forms k (congruence_subgroup_0 l)}
             HAS_SIZE
             module_dimension complex_ring
              (cusp_forms_module k (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
            ?l. l * d divides n /\ f IN hecke_newforms k l /\
                f IN cusp_forms k (congruence_subgroup_0 l)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
       ?l. l * d divides n /\ f IN hecke_newforms k l}` THEN
    ASM_SIMP_TAC[FINITE_HECKE_NEWFORMS_DILATIONS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_0 n))`;
    `SND(cusp_forms_module k (congruence_subgroup_0 n))`;
    `{RESTRICTION upper_halfplane (\z. f(Cx(&d) * z)) |
      ?l. l * d divides n /\ f IN hecke_newforms k l /\
          f IN cusp_forms k (congruence_subgroup_0 l)}`]
   MODULE_DIMENSION_EQ_CARD) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE;
               HECKE_NEWFORMS_DILATIONS_BASIS_CONGRUENCE_SUBGROUP_0]);;

(* ------------------------------------------------------------------------- *)
(* Systems of eigenvalues with a character: if the eigenfunction g has the   *)
(* character c mod n, the character of its newform f induces c; so for g a   *)
(* form for Gamma_0(n), f is a form for Gamma_0(l).                          *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS = prove
 (`!n k d c g lam.
        ~(n = 0) /\ ~(d = 0) /\ dirichlet_character n c /\
        g IN cusp_forms_character k n c /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!m z. ~(m = 0) /\ coprime(m,d) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k g z = lam m * g z)
        ==> ?l f c'.
                l divides n /\ f IN hecke_newforms k l /\
                dirichlet_character l c' /\
                f IN cusp_forms_character k l c' /\
                (!j. coprime(j,n) ==> c j = c' j) /\
                (!m. ~(m = 0) /\ coprime(m,d * n)
                     ==> lam m = qcoefficient (&1) f m) /\
                (?a. !z. z IN upper_halfplane
                         ==> g z = vsum {e | e divides n DIV l}
                                        (\e. a e * f(Cx(&e) * z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `g:complex->complex`; `lam:num->complex`]
   CUSP_FORMS_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `c:num->complex` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `f:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a:num->complex` (LABEL_TAC "exp"))
       (K ALL_TAC))))))) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides n` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `k:int`; `f:complex->complex`]
    HECKE_NEWFORMS_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`l:num`; `f:complex->complex`; `c':num->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC; EXISTS_TAC `a:num->complex` THEN FIRST_ASSUM ACCEPT_TAC] THEN
  ABBREV_TAC
   `chi = \j. if coprime(j,n) then (c':num->complex) j else Cx(&0)` THEN
  SUBGOAL_THEN `dirichlet_character n chi` ASSUME_TAC THENL
   [EXPAND_TAC "chi" THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
    EXISTS_TAC `l:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `g IN cusp_forms_character k n chi` ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
    EXISTS_TAC
     `\z. vsum {e | e divides n DIV l}
               (\e. (a:num->complex) e *
                    (f:complex->complex)(Cx(&e) * z))` THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_VSUM THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `l:num`] DIVIDES_DIV_SELF) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_CMUL THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
    MAP_EVERY EXISTS_TAC [`l:num`; `c':num->complex`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(SPECL [`n:num`; `l:num`; `e:num`] DIVIDES_DIVIDES_DIV) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "chi" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `c:num->complex = chi` SUBST1_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `n:num`; `g:complex->complex`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER THEN
    FIRST_ASSUM ACCEPT_TAC;
    EXPAND_TAC "chi" THEN SIMP_TAC[]]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_EIGENFUNCTION_HECKE_NEWFORMS = prove
 (`!n k d g lam.
        ~(n = 0) /\ ~(d = 0) /\
        g IN cusp_forms k (congruence_subgroup_0 n) /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!m z. ~(m = 0) /\ coprime(m,d) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k g z = lam m * g z)
        ==> ?l f. l divides n /\ f IN hecke_newforms k l /\
                  f IN cusp_forms k (congruence_subgroup_0 l) /\
                  (!m. ~(m = 0) /\ coprime(m,d * n)
                       ==> lam m = qcoefficient (&1) f m) /\
                  (?a. !z. z IN upper_halfplane
                           ==> g z = vsum {e | e divides n DIV l}
                                          (\e. a e * f(Cx(&e) * z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `chi_0 n`; `g:complex->complex`;
    `lam:num->complex`] CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_CHI_0];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC; EXISTS_TAC `a:num->complex` THEN FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides n` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `c' = chi_0 l` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `l:num`] THEN
    ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check
     (fun th -> is_forall(concl th) &&
                is_imp(snd(dest_forall(concl th))) &&
                not(is_conj(lhand(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[chi_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `coprime(j:num,l)` (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(j:num,n)`; `(l:num) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    UNDISCH_TAC `f IN cusp_forms_character k l (chi_0 l)` THEN
    ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_CHI_0]]);;

(* ------------------------------------------------------------------------- *)
(* The new subspace consists of the cusp forms that are orthogonal to the    *)
(* dilated newforms of lower levels, since these span the old subspace; so   *)
(* the newforms of level n are the normalized common eigenfunctions of all   *)
(* T_m and <d> among the cusp forms that are orthogonal to them.             *)
(* ------------------------------------------------------------------------- *)

let CUSP_NEWFORMS_ORTHOGONAL_HECKE_NEWFORMS_DILATIONS = prove
 (`!n k f.
        ~(n = 0)
        ==> (f IN cusp_newforms k n <=>
             f IN cusp_forms k (congruence_subgroup_1 n) /\
             !l d g. l * d divides n /\ ~(l = n) /\ g IN hecke_newforms k l
                     ==> petersson_product_on (congruence_subgroup_1 n) k f
                           (\z. g(Cx(&d) * z)) = Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_NEWFORMS_IMP_CUSP_FORMS THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `f:complex->complex`;
      `\z. (g:complex->complex)(Cx(&d) * z)`]
     CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_NEWFORMS_DILATION_CUSP_OLDFORMS THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orth")) THEN
  ASM_REWRITE_TAC[IN_CUSP_NEWFORMS] THEN
  X_GEN_TAC `u:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `u:complex->complex`]
    CUSP_OLDFORMS_HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(complex->complex)->complex` MP_TAC) THEN
  SUBGOAL_THEN
   `FINITE {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
            ?l. l * d divides n /\ ~(l = n) /\ g IN hecke_newforms k l} /\
    !h. h IN {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
              ?l. l * d divides n /\ ~(l = n) /\ g IN hecke_newforms k l}
        ==> h IN cusp_forms k (congruence_subgroup_1 n) /\
            petersson_product_on (congruence_subgroup_1 n) k f h = Cx(&0)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
         ?l. l * d divides n /\ g IN hecke_newforms k l}` THEN
      ASM_SIMP_TAC[FINITE_HECKE_NEWFORMS_DILATIONS] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`g:complex->complex`; `d:num`] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CUSP_FORMS_EQ THEN
        EXISTS_TAC `\z. (g:complex->complex)(Cx(&d) * z)` THEN
        SIMP_TAC[RESTRICTION; SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
        MATCH_MP_TAC HECKE_NEWFORMS_DILATION_CUSP_FORMS THEN
        EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
        TRANS_TAC EQ_TRANS
         `petersson_product_on (congruence_subgroup_1 n) k f
           (\z. (g:complex->complex)(Cx(&d) * z))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
          SIMP_TAC[RESTRICTION; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
          USE_THEN "orth" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
          ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `bo = {RESTRICTION upper_halfplane (\z. g(Cx(&d) * z)) |
          ?l. l * d divides n /\ ~(l = n) /\ g IN hecke_newforms k l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bo")) THEN
  DISCH_THEN(LABEL_TAC "exp") THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k f
     (\z. vsum bo (\h. (a:(complex->complex)->complex) h * h z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
    `\(h:complex->complex) (z:complex).
        (a:(complex->complex)->complex) h * h z`;
    `bo:(complex->complex)->bool`] PETERSSON_PRODUCT_ON_RVSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    USE_THEN "bo" (MP_TAC o C MATCH_MP
     (ASSUME `(h:complex->complex) IN bo`)) THEN
    SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  USE_THEN "bo" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(h:complex->complex) IN bo`)) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`;
    `(a:(complex->complex)->complex) h`; `f:complex->complex`;
    `h:complex->complex`] PETERSSON_PRODUCT_ON_RMUL) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS; COMPLEX_MUL_RZERO]);;

let IN_HECKE_NEWFORMS_ORTHOGONAL = prove
 (`!n k f.
        ~(n = 0)
        ==> (f IN hecke_newforms k n <=>
             f IN cusp_forms k (congruence_subgroup_1 n) /\
             qcoefficient (&1) f 1 = Cx(&1) /\
             (!m. ~(m = 0)
                  ==> ?a. !z. z IN upper_halfplane
                              ==> hecke_operator_level n m k f z = a * f z) /\
             (!d. ?b. !z. z IN upper_halfplane
                          ==> diamond_operator n k d f z = b * f z) /\
             (!l d g. l * d divides n /\ ~(l = n) /\ g IN hecke_newforms k l
                      ==> petersson_product_on (congruence_subgroup_1 n) k f
                            (\z. g(Cx(&d) * z)) = Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [hecke_newforms] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CUSP_NEWFORMS_ORTHOGONAL_HECKE_NEWFORMS_DILATIONS] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The number of newforms of level n in terms of the dimensions of the       *)
(* spaces of cusp forms of the levels dividing n, by Moebius inversion of    *)
(* the dimension formula: a sum g n over the divisors l of n of              *)
(* tau(n DIV l) * f l is inverted by TAU_MOBIUS_INVERSION of                 *)
(* Library/multiplicative.ml.                                                *)
(* ------------------------------------------------------------------------- *)

let CARD_HECKE_NEWFORMS_MOBIUS = prove
 (`!n k. ~(n = 0)
         ==> &(CARD {RESTRICTION upper_halfplane f |
                     f IN hecke_newforms k n}) =
             sum {d | d divides n}
                 (\d. mobius d *
                      sum {e | e divides n DIV d}
                          (\e. mobius e *
                               &(module_dimension complex_ring
                                  (cusp_forms_module k
                                    (congruence_subgroup_1
                                      ((n DIV d) DIV e))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\l. &(CARD {RESTRICTION upper_halfplane f | f IN hecke_newforms k l})`;
    `\n. &(module_dimension complex_ring
            (cusp_forms_module k (congruence_subgroup_1 n)))`]
   TAU_MOBIUS_INVERSION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `1 <= m` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[CUSP_FORMS_MODULE_DIMENSION_HECKE_NEWFORMS;
                 REAL_OF_NUM_SUM; FINITE_DIVISORS] THEN
    REWRITE_TAC[REAL_OF_NUM_MUL];
    DISCH_THEN MATCH_MP_TAC THEN UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC]);;
