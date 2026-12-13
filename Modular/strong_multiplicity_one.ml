(* ========================================================================= *)
(* The main lemma for Gamma_1(n), the q-old subspaces of the cusp forms, and *)
(* the level theorem: strong multiplicity one for the new subspaces.         *)
(*                                                                           *)
(* Below, levels are natural numbers, S(n) is                                *)
(* cusp_forms k (congruence_subgroup_1 n) for an integer weight k, a(m)      *)
(* stands for qcoefficient (&1) f m, <f,g> at level n is                     *)
(* petersson_product_on (congruence_subgroup_1 n) k f g of                   *)
(* Modular/subgroup_petersson.ml, equations between functions hold on the    *)
(* upper half-plane, and cusp_oldforms k n and cusp_newforms k n are the old *)
(* subspace of S(n) and its orthogonal complement, the new subspace, of      *)
(* Modular/oldforms.ml. One constant is defined:                             *)
(*                                                                           *)
(*   cusp_oldforms_prime k n q   the q-old subspace of S(n): the f in S(n)   *)
(*                               with f(z) = u(z) + v(q z) for some u and v  *)
(*                               in S(n DIV q); it is used for primes q      *)
(*                               dividing n                                  *)
(*                                                                           *)
(* The main results are the level theorem and its consequences:              *)
(*   CUSP_NEWFORMS_LEVEL_DIVIDES: if g in cusp_newforms k n is not 0, f is   *)
(*     in S(m), and f and g have the same a(j) for all j coprime to some     *)
(*     number d > 0, then n divides m (also for f on Gamma_0(m) and for f    *)
(*     with a character: _CONGRUENCE_SUBGROUP_0, _CHARACTER). The main step  *)
(*     is CUSP_NEWFORMS_LEVEL_LEMMA: for a prime q dividing n and a multiple *)
(*     l of n with l DIV n coprime to q, a form in cusp_newforms k n that    *)
(*     has the a(j), j coprime to d, of a form in S(l DIV q) is 0.           *)
(*   CUSP_NEWFORMS_STRONG_MULTIPLICITY_ONE: if f in cusp_newforms k m and g  *)
(*     in cusp_newforms k n have the same a(j) for all j coprime to d, then  *)
(*     f = g, and m = n unless both vanish.                                  *)
(*   CUSP_NEWFORMS_QCOEFFICIENT_COPRIME_EQ_0,                                *)
(*   CUSP_NEWFORMS_EQ_QCOEFFICIENT_COPRIME: a form in the new subspace is    *)
(*     determined by its a(j) with j coprime to d; it is 0 if they vanish.   *)
(*   CUSP_NEWFORMS_CUSP_FORMS_LEVEL_DIVIDES, CUSP_NEWFORMS_DISTINCT_LEVELS:  *)
(*     a form in cusp_newforms k n that is not 0 is in S(m) only if n        *)
(*     divides m; the new subspaces of different levels have only 0 in       *)
(*     common.                                                               *)
(*   CUSP_NEWFORMS_SUB_CUSP_OLDFORMS: if g is in cusp_newforms k n, f in     *)
(*     S(m), and they have the same a(j) for j coprime to d, then f - g is   *)
(*     in cusp_oldforms k m.                                                 *)
(*                                                                           *)
(* The main lemma for Gamma_1(n), n > 0:                                     *)
(*   MAIN_LEMMA_CONGRUENCE_SUBGROUP_1 (and _MODULUS, _EQ): if f in S(n) has  *)
(*     a(m) = 0 for all m coprime to n, or to any number d > 0, then f(z) is *)
(*     the sum over the primes p dividing n of v p (p z) with v p in         *)
(*     S(n DIV p); and conversely.                                           *)
(*   MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_CUSP_OLDFORMS (and _MODULUS_): such an *)
(*     f is in cusp_oldforms k n.                                            *)
(*   CUSP_FORMS_CHARACTER_COMPONENTS_QCOEFFICIENT_COPRIME: if f is the sum   *)
(*     of forms u c with the Dirichlet characters c mod n and a(m) = 0 for   *)
(*     the m coprime to d, then each u c has a(m) = 0 for the m coprime to   *)
(*     d n.                                                                  *)
(*   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_COPRIME_EQ_0: for m > 0 coprime to n, *)
(*     the Hecke operator hecke_operator_level n m k of                      *)
(*     Modular/hecke_level.ml maps the f in S(n) with a(j) = 0 for all j     *)
(*     coprime to n to such forms (by the main lemma they are sums of        *)
(*     dilations v p (p z), and the operator commutes with the dilations).   *)
(*                                                                           *)
(* The q-old subspace, for q dividing n:                                     *)
(*   CUSP_OLDFORMS_PRIME_0, _ADD, _SUB, _CMUL, _NEG, _VSUM, _EQ: it is       *)
(*     closed under linear combinations and changes off the upper            *)
(*     half-plane (for all n and q; membership is IN_CUSP_OLDFORMS_PRIME).   *)
(*   CUSP_FORMS_SUBSET_CUSP_OLDFORMS_PRIME,                                  *)
(*   CUSP_FORMS_DILATION_CUSP_OLDFORMS_PRIME,                                *)
(*   CUSP_OLDFORMS_PRIME_SUBSET_CUSP_OLDFORMS: it contains S(n DIV q) and    *)
(*     the f(q z) with f in S(n DIV q), and for a prime q it is part of      *)
(*     cusp_oldforms k n.                                                    *)
(*   CUSP_OLDFORMS_VSUM_CUSP_OLDFORMS_PRIME,                                 *)
(*   CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS_PRIME (and _EQ): the old         *)
(*     subspace consists of the sums of elements of the q-old subspaces over *)
(*     the primes q dividing n, and the new subspace of the forms in S(n)    *)
(*     that are orthogonal to all of them.                                   *)
(*   CUSP_OLDFORMS_PRIME_MONO, CUSP_OLDFORMS_PRIME_DILATION: f |-> f and     *)
(*     f(z) |-> f(d z) map the q-old subspace of level n into that of level  *)
(*     n d.                                                                  *)
(*   FRICKE_INVOLUTION_CUSP_OLDFORMS_PRIME,                                  *)
(*   FRICKE_INVOLUTION_ORTHOGONAL_CUSP_OLDFORMS_PRIME: the Fricke involution *)
(*     of level n maps the q-old subspace to itself, and so the forms in     *)
(*     S(n) that are orthogonal to it.                                       *)
(*   CUSP_OLDFORMS_PRIME_ORTHOGONAL_DECOMPOSITION: every f in S(n) is x + y  *)
(*     with x in the q-old subspace and y in S(n) orthogonal to it.          *)
(*                                                                           *)
(* The trace, for coprime p and q:                                           *)
(*   CUSP_OLDFORMS_PRIME_TRACE: for q dividing a, the trace from level a p   *)
(*     to level a, the sum of the slashes by a finite set of representatives *)
(*     of the cosets of Gamma_1(a p) in Gamma_1(a), maps the q-old subspace  *)
(*     of level a p into that of level a. (The facts on the cosets of        *)
(*     Gamma_1 behind this are in Modular/congruence.ml, and the traces      *)
(*     between levels of Gamma_1 on cusp forms and on their dilations        *)
(*     f(q z) in Modular/congruence_forms.ml; finite sets of representatives *)
(*     exist by Modular/subgroup_forms.ml.)                                  *)
(*                                                                           *)
(* Orthogonality at higher levels, for q dividing a, p > 0 coprime to q and  *)
(* w in S(a) orthogonal to the q-old subspace of level a:                    *)
(*   CUSP_OLDFORMS_PRIME_ORTHOGONAL_LEVEL_MUL,                               *)
(*   CUSP_OLDFORMS_PRIME_ORTHOGONAL_DILATION: w and w(p z) are orthogonal to *)
(*     the q-old subspace of level a p.                                      *)
(*   CUSP_OLDFORMS_PRIME_DILATION_DECOMPOSITION: for primes p and q dividing *)
(*     n, every v in S(n DIV p) is x + y with x(p z) in the q-old subspace   *)
(*     of level n and y(p z) orthogonal to it.                               *)
(*                                                                           *)
(* Method. For the main lemma, f is the sum of its components u c with the   *)
(* characters c mod n. The part of u c supported on the indices coprime to   *)
(* d n is a form with character of a level that is the same for all c        *)
(* (CUSP_FORMS_CHARACTER_COPRIME_PART, Modular/hecke_level.ml); these parts  *)
(* add up to 0 and have different characters, so they vanish (forms of one   *)
(* level with pairwise different characters are linearly independent:        *)
(* Modular/congruence_forms.ml), and the main lemma for forms with           *)
(* character applies to each u c. For the level                              *)
(* theorem, suppose that n does not divide m. Then there is a prime q such   *)
(* that n has more factors q than m; let l be the least common multiple of   *)
(* n and m. Then f is in the q-old subspace of level l, since m divides      *)
(* l DIV q, and g is orthogonal to it, since l DIV n is coprime to q. By the *)
(* main lemma, f - g is the sum over the primes p dividing l of functions    *)
(* v p (p z), v p of level l DIV p, and each of these is the sum of an       *)
(* element of the q-old subspace of level l and of a function y p (p z)      *)
(* orthogonal to it (for p = q the second part is 0). So f minus the first   *)
(* parts is g plus the second parts; this function is in the q-old subspace  *)
(* and orthogonal to it, hence 0. So g is minus the sum of the y p (p z),    *)
(* its a(j) vanish for j coprime to l, g is old by the main lemma at level n *)
(* with the modulus l, and g = 0. The two facts on orthogonality come from   *)
(* the trace: for p coprime to q the trace from level a p to level a is the  *)
(* adjoint of the inclusion (PETERSSON_PRODUCT_ON_TRACE) and maps the q-old  *)
(* subspace into the q-old subspace, because its representatives and their   *)
(* conjugates also represent the cosets of Gamma_1(a p DIV q) in             *)
(* Gamma_1(a DIV q); and w(p z) is a multiple of the Fricke involution of    *)
(* level a p applied to the Fricke involution of level a of w, where both    *)
(* involutions preserve the orthogonal complement of the q-old subspace      *)
(* (FRICKE_INVOLUTION_ADJOINT of Modular/hecke_level_adjoint.ml). The proof  *)
(* of the level theorem does not use Hecke operators beyond the main lemma.  *)
(* The main lemma is stated as in Diamond and Shurman, A First Course in     *)
(* Modular Forms, section 5.7.                                               *)
(* ========================================================================= *)

needs "Modular/oldforms.ml";;
needs "Modular/hecke_level_adjoint.ml";;
needs "100/dirichlet_lemmas.ml";;
needs "Library/prime_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The main lemma for Gamma_1(n). Forms of one level with pairwise different *)
(* characters are linearly independent. For a cusp form f on Gamma_1(n)      *)
(* whose a(m) vanish at the m coprime to d, the components of f with         *)
(* character have a(m) = 0 at the m coprime to d n: the parts of the         *)
(* components supported on the indices coprime to d n are forms of one level *)
(* with different characters that add up to 0. So the main lemma for forms   *)
(* with character applies to each component.                                 *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_CHARACTER_COMPONENTS_QCOEFFICIENT_COPRIME = prove
 (`!k n d u f.
        ~(n = 0) /\ ~(d = 0) /\
        (!c. dirichlet_character n c
             ==> u c IN cusp_forms_character k n c) /\
        (!z. z IN upper_halfplane
             ==> f z = vsum {c | dirichlet_character n c} (\c. u c z)) /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> !c m. dirichlet_character n c /\ coprime(m,d * n)
                  ==> qcoefficient (&1) (u c) m = Cx(&0)`,
  let lemma = prove
   (`!k c l f.
        ~(l = 0) /\ dirichlet_character l c /\
        f IN cusp_forms_character k l c
        ==> dirichlet_character
              (l * nproduct {p | prime p /\ p divides l} (\p. p)) c /\
            ?g. g IN cusp_forms_character k
                      (l * nproduct {p | prime p /\ p divides l} (\p. p)) c /\
                !m. qcoefficient (&1) g m =
                    if coprime(m,l) then qcoefficient (&1) f m else Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `c:num->complex`; `{p | prime p /\ p divides l}`]
      CUSP_FORMS_CHARACTER_COPRIME_PART) THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:num`; `f:complex->complex`]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!m. (!p. prime p /\ p divides l ==> ~(p divides m)) <=> coprime(m,l)`
     (fun th -> REWRITE_TAC[th])
    THENL [REWRITE_TAC[COPRIME_PRIME_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "u") (CONJUNCTS_THEN2 (LABEL_TAC "f")
     (LABEL_TAC "coeff"))))) THEN
  SUBGOAL_THEN `~(d * n = 0) /\ n divides d * n /\ d divides d * n`
  MP_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  ABBREV_TAC `l = d * n:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(l * nproduct {p | prime p /\ p divides l} (\p. p) = 0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; NPRODUCT_EQ_0; FINITE_PRIME_FACTORS] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  ABBREV_TAC `l' = l * nproduct {p | prime p /\ p divides l} (\p. p)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?r. !c. dirichlet_character n c
            ==> dirichlet_character l'
                  (\j. if coprime(j,l) then c j else Cx(&0)) /\
                r c IN cusp_forms_character k l'
                         (\j. if coprime(j,l) then c j else Cx(&0)) /\
                !m. qcoefficient (&1) (r c) m =
                    if coprime(m,l) then qcoefficient (&1) (u c) m
                    else Cx(&0)`
  (X_CHOOSE_THEN `r:(num->complex)->complex->complex` (LABEL_TAC "r"))
  THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
    EXPAND_TAC "l'" THEN MATCH_MP_TAC lemma THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL
       [`k:int`; `n:num`; `l:num`; `c:num->complex`;
        `\j. if coprime(j,l) then (c:num->complex) j else Cx(&0)`]
       CUSP_FORMS_CHARACTER_MONO) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. dirichlet_character n c
        ==> r c IN modular_forms k (congruence_subgroup_1 l') /\
            u c IN modular_forms k (congruence_subgroup_1 n)`
  (LABEL_TAC "mf") THENL
   [X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THENL
     [EXISTS_TAC
       `\j. if coprime(j,l) then (c:num->complex) j else Cx(&0)` THEN
      USE_THEN "r" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `dirichlet_character n c`)]);
      EXISTS_TAC `c:num->complex` THEN
      USE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> vsum {c | dirichlet_character n c}
                 (\c. (r:(num->complex)->complex->complex) c z) = Cx(&0)`
  (LABEL_TAC "sum") THENL
   [MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 l'`;
      `\z. vsum {c | dirichlet_character n c}
                (\c. (r:(num->complex)->complex->complex) c z)`;
      `\z:complex. Cx(&0)`] MODULAR_FORMS_EQ_QCOEFFICIENT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; MODULAR_FORMS_0] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
      REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
      X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
      USE_THEN "mf" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `dirichlet_character n c`)]);
      ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN
    SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 l'`;
      `r:(num->complex)->complex->complex`;
      `{c | dirichlet_character n c}`; `m:num`]
     QCOEFFICIENT_MODULAR_FORMS_VSUM) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; FINITE_DIRICHLET_CHARACTERS;
                IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
      USE_THEN "mf" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `dirichlet_character n c`)]);
      DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `coprime(m:num,l)` THENL
     [TRANS_TAC EQ_TRANS
       `vsum {c | dirichlet_character n c}
             (\c. qcoefficient (&1)
                    ((u:(num->complex)->complex->complex) c) m)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
        USE_THEN "r" (fun th ->
          ASM_REWRITE_TAC[MATCH_MP th (ASSUME `dirichlet_character n c`)]);
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:int`; `congruence_subgroup_1 n`;
        `u:(num->complex)->complex->complex`;
        `{c | dirichlet_character n c}`; `m:num`]
       QCOEFFICIENT_MODULAR_FORMS_VSUM) THEN
      REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                  FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
        USE_THEN "mf" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `dirichlet_character n c`)]);
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`&1:real`; `f:complex->complex`;
        `\z. vsum {c | dirichlet_character n c}
                  (\c. (u:(num->complex)->complex->complex) c z)`]
       QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN USE_THEN "f" ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "coeff" MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`coprime(m:num,l)`; `d divides l`] THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
      X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
      USE_THEN "r" (fun th ->
        ASM_REWRITE_TAC[MATCH_MP th (ASSUME `dirichlet_character n c`)])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `l':num`;
    `\(c:num->complex) (j:num). if coprime(j,l) then c j else Cx(&0)`;
    `r:(num->complex)->complex->complex`;
    `{c | dirichlet_character n c}`]
   MODULAR_FORMS_CHARACTER_INDEPENDENT_GEN) THEN
  REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
      USE_THEN "r" (fun th ->
        SIMP_TAC[MATCH_MP th (ASSUME `dirichlet_character n c`);
                 CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER]);
      MAP_EVERY X_GEN_TAC [`c1:num->complex`; `c2:num->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "eq" o REWRITE_RULE[FUN_EQ_THM]))) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
      ASM_CASES_TAC `coprime(j:num,n)` THENL
       [MP_TAC(SPECL [`l:num`; `n:num`; `j:num`] COPRIME_RESIDUE_LIFT) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
        REMOVE_THEN "eq" (MP_TAC o SPEC `x:num`) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
        MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`n:num`; `c1:num->complex`; `j:num`]
          DIRICHLET_CHARACTER_EQ_0) THEN
        MP_TAC(SPECL [`n:num`; `c2:num->complex`; `j:num`]
          DIRICHLET_CHARACTER_EQ_0) THEN
        ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
        REFL_TAC]];
    DISCH_THEN(LABEL_TAC "zero")] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `m:num`] THEN STRIP_TAC THEN
  USE_THEN "r" (MP_TAC o C MATCH_MP (ASSUME `dirichlet_character n c`)) THEN
  DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`&1:real`; `(r:(num->complex)->complex->complex) c`;
    `\z:complex. Cx(&0)`]
   QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "zero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID]);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS = prove
 (`!k n d f.
        ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> ?v. (!p. prime p /\ p divides n
                     ==> v p IN cusp_forms k
                                 (congruence_subgroup_1 (n DIV p))) /\
                !z. z IN upper_halfplane
                    ==> f z = vsum {p | prime p /\ p divides n}
                                   (\p. v p (Cx(&p) * z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
    CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(num->complex)->complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "u") (LABEL_TAC "f"))) THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `d:num`; `u:(num->complex)->complex->complex`;
    `f:complex->complex`]
   CUSP_FORMS_CHARACTER_COMPONENTS_QCOEFFICIENT_COPRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "coeff")] THEN
  SUBGOAL_THEN
   `?w. !c. dirichlet_character n c
            ==> (!p. prime p /\ p divides n
                     ==> w c p IN cusp_forms k
                                   (congruence_subgroup_1 (n DIV p))) /\
                (!z. z IN upper_halfplane
                     ==> u c z = vsum {p | prime p /\ p divides n}
                                      (\p. w c p (Cx(&p) * z)))`
  (X_CHOOSE_THEN `w:(num->complex)->num->complex->complex`
    (LABEL_TAC "w")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `c:num->complex`; `d * n:num`;
      `(u:(num->complex)->complex->complex) c`]
     MAIN_LEMMA_CHARACTER_MODULUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
       [USE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        USE_THEN "coeff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num->complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "v1") ASSUME_TAC)) THEN
    EXISTS_TAC `v:num->complex->complex` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_INDUCED_IMP_CUSP_FORMS THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
    REMOVE_THEN "v1" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\p z. vsum {c | dirichlet_character n c}
               (\c. (w:(num->complex)->num->complex->complex) c p z)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
    X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
    USE_THEN "w" (MP_TAC o C MATCH_MP
     (ASSUME `dirichlet_character n c`)) THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "f" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `z IN upper_halfplane`)]) THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIRICHLET_CHARACTERS; FINITE_PRIME_FACTORS];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `c:num->complex` THEN
  DISCH_TAC THEN
  USE_THEN "w" (MP_TAC o C MATCH_MP (ASSUME `dirichlet_character n c`)) THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_1 = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n) /\
        (!m. coprime(m,n) ==> qcoefficient (&1) f m = Cx(&0))
        ==> ?v. (!p. prime p /\ p divides n
                     ==> v p IN cusp_forms k
                                 (congruence_subgroup_1 (n DIV p))) /\
                !z. z IN upper_halfplane
                    ==> f z = vsum {p | prime p /\ p divides n}
                                   (\p. v p (Cx(&p) * z))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_EQ = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> ((!m. coprime(m,n) ==> qcoefficient (&1) f m = Cx(&0)) <=>
             ?v. (!p. prime p /\ p divides n
                      ==> v p IN cusp_forms k
                                  (congruence_subgroup_1 (n DIV p))) /\
                 !z. z IN upper_halfplane
                     ==> f z = vsum {p | prime p /\ p divides n}
                                    (\p. v p (Cx(&p) * z)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC MAIN_LEMMA_CONGRUENCE_SUBGROUP_1 THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `v:num->complex->complex` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&1:real`; `f:complex->complex`;
      `\z. vsum {p | prime p /\ p divides n}
                (\p. (v:num->complex->complex) p (Cx(&p) * z))`]
     QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC QCOEFFICIENT_VSUM_DILATION_COPRIME THEN
    EXISTS_TAC `k:int` THEN ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]]);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS_CUSP_OLDFORMS = prove
 (`!k n d f.
        ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        (!m. coprime(m,d) ==> qcoefficient (&1) f m = Cx(&0))
        ==> f IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `d:num`; `f:complex->complex`]
    MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex->complex` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[IN_CUSP_OLDFORMS] THEN
  MAP_EVERY EXISTS_TAC
   [`\(p:num) (z:complex). Cx(&0)`; `v:num->complex->complex`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_0; COMPLEX_ADD_LID]);;

let MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_CUSP_OLDFORMS = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n) /\
        (!m. coprime(m,n) ==> qcoefficient (&1) f m = Cx(&0))
        ==> f IN cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS_CUSP_OLDFORMS THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cusp forms for Gamma_1(n) whose coefficients vanish at the indices    *)
(* coprime to n are mapped to such forms by the Hecke operators              *)
(* T_m = hecke_operator_level n m k of Modular/hecke_level.ml with m coprime *)
(* to n: by the main lemma they are sums of dilations v_p(p z) from the      *)
(* levels n DIV p, and T_m commutes with the dilations.                      *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL_COPRIME_EQ_0 = prove
 (`!n m k f.
        ~(n = 0) /\ ~(m = 0) /\ coprime(m,n) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        (!j. coprime(j,n) ==> qcoefficient (&1) f j = Cx(&0))
        ==> !j. coprime(j,n)
                ==> qcoefficient (&1) (hecke_operator_level n m k f) j =
                    Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
    MAIN_LEMMA_CONGRUENCE_SUBGROUP_1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "f"))) THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&1)
     (\z. vsum {p | prime p /\ p divides n}
               (\p. hecke_operator_level (n DIV p) m k (v p) (Cx(&p) * z)))
     j` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `hecke_operator_level n m k
       (\z. vsum {p | prime p /\ p divides n} (\p. v p (Cx(&p) * z))) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "f" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n:num`; `m:num`; `k:int`;
      `\(p:num) (z:complex). (v:num->complex->complex) p (Cx(&p) * z)`;
      `{p | prime p /\ p divides n}`] HECKE_OPERATOR_LEVEL_VSUM) THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "v" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `prime 0` THEN REWRITE_TAC[PRIME_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p * l) DIV p = l` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
    SUBST1_TAC(SPECL [`p:num`; `l:num`] MULT_SYM) THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_DILATION THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `coprime(m:num,p * l)` THEN CONV_TAC NUMBER_RULE;
      UNDISCH_TAC
       `(v:num->complex->complex) p IN
        cusp_forms k (congruence_subgroup_1 l)` THEN
      SIMP_TAC[IN_CUSP_FORMS]];
    MP_TAC(ISPECL
     [`k:int`; `n:num`;
      `\p:num. hecke_operator_level (n DIV p) m k
                 ((v:num->complex->complex) p)`;
      `j:num`] QCOEFFICIENT_VSUM_DILATION_COPRIME) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    USE_THEN "v" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-old subspace of the cusp forms of level n: the functions            *)
(* u(z) + v(q z) with u and v cusp forms of level n DIV q. It is closed      *)
(* under linear combinations; for q dividing n it contains the cusp forms of *)
(* level n DIV q and their dilations by q, and for a prime q it is part of   *)
(* the old subspace. The old subspace consists of the sums of elements of    *)
(* the q-old subspaces over the primes q dividing n.                         *)
(* ------------------------------------------------------------------------- *)

let cusp_oldforms_prime = new_definition
 `cusp_oldforms_prime (k:int) n q =
        {f | f IN cusp_forms k (congruence_subgroup_1 n) /\
             ?u v. u IN cusp_forms k (congruence_subgroup_1 (n DIV q)) /\
                   v IN cusp_forms k (congruence_subgroup_1 (n DIV q)) /\
                   !z. z IN upper_halfplane
                       ==> f z = u z + v(Cx(&q) * z)}`;;

let IN_CUSP_OLDFORMS_PRIME = prove
 (`!k n q f.
        f IN cusp_oldforms_prime k n q <=>
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        ?u v. u IN cusp_forms k (congruence_subgroup_1 (n DIV q)) /\
              v IN cusp_forms k (congruence_subgroup_1 (n DIV q)) /\
              !z. z IN upper_halfplane ==> f z = u z + v(Cx(&q) * z)`,
  REWRITE_TAC[cusp_oldforms_prime; IN_ELIM_THM]);;

let CUSP_OLDFORMS_PRIME_SUBSET_CUSP_FORMS = prove
 (`!k n q. cusp_oldforms_prime k n q SUBSET
           cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[SUBSET; IN_CUSP_OLDFORMS_PRIME]);;

let CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS = prove
 (`!k n q f. f IN cusp_oldforms_prime k n q
             ==> f IN cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_CUSP_OLDFORMS_PRIME]);;

let CUSP_OLDFORMS_PRIME_0 = prove
 (`!k n q. (\z. Cx(&0)) IN cusp_oldforms_prime k n q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME; CUSP_FORMS_0] THEN
  REPEAT(EXISTS_TAC `\z:complex. Cx(&0)`) THEN
  REWRITE_TAC[CUSP_FORMS_0; COMPLEX_ADD_LID]);;

let CUSP_OLDFORMS_PRIME_EQ = prove
 (`!k n q f f'.
        f IN cusp_oldforms_prime k n q /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN cusp_oldforms_prime k n q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    MAP_EVERY EXISTS_TAC [`u:complex->complex`; `v:complex->complex`] THEN
    ASM_SIMP_TAC[]]);;

let CUSP_OLDFORMS_PRIME_ADD = prove
 (`!k n q f1 f2.
        f1 IN cusp_oldforms_prime k n q /\ f2 IN cusp_oldforms_prime k n q
        ==> (\z. f1 z + f2 z) IN cusp_oldforms_prime k n q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[CUSP_FORMS_ADD; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u2:complex->complex`; `v2:complex->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u1:complex->complex`; `v1:complex->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z. (u1:complex->complex) z + u2 z`;
    `\z. (v1:complex->complex) z + v2 z`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_ADD] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let CUSP_OLDFORMS_PRIME_CMUL = prove
 (`!k n q c f.
        f IN cusp_oldforms_prime k n q
        ==> (\z. c * f z) IN cusp_oldforms_prime k n q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CMUL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:complex->complex`; `v:complex->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z. c * (u:complex->complex) z`; `\z. c * (v:complex->complex) z`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_CMUL; COMPLEX_ADD_LDISTRIB]);;

let CUSP_OLDFORMS_PRIME_NEG = prove
 (`!k n q f.
        f IN cusp_oldforms_prime k n q
        ==> (\z. --(f z)) IN cusp_oldforms_prime k n q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `--Cx(&1)`; `f:complex->complex`]
   CUSP_OLDFORMS_PRIME_CMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let CUSP_OLDFORMS_PRIME_SUB = prove
 (`!k n q f1 f2.
        f1 IN cusp_oldforms_prime k n q /\ f2 IN cusp_oldforms_prime k n q
        ==> (\z. f1 z - f2 z) IN cusp_oldforms_prime k n q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `f1:complex->complex`;
    `\z. --((f2:complex->complex) z)`]
   CUSP_OLDFORMS_PRIME_ADD) THEN
  ASM_SIMP_TAC[CUSP_OLDFORMS_PRIME_NEG; GSYM complex_sub]);;

let CUSP_OLDFORMS_PRIME_VSUM = prove
 (`!k n q (f:A->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> f i IN cusp_oldforms_prime k n q)
        ==> (\z. vsum s (\i. f i z)) IN cusp_oldforms_prime k n q`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0;
           CUSP_OLDFORMS_PRIME_0] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `n:num`; `q:num`; `(f:A->complex->complex) x`;
    `\z. vsum s (\i. (f:A->complex->complex) i z)`]
   CUSP_OLDFORMS_PRIME_ADD) THEN
  ASM_SIMP_TAC[]);;

let CUSP_FORMS_SUBSET_CUSP_OLDFORMS_PRIME = prove
 (`!k n q.
        q divides n
        ==> cusp_forms k (congruence_subgroup_1 (n DIV q)) SUBSET
            cusp_oldforms_prime k n q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_CUSP_OLDFORMS_PRIME] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `n:num`; `n DIV q`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN `n = n DIV q * q` MP_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    SPEC_TAC(`n DIV q`,`l:num`) THEN GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `\z:complex. Cx(&0)`] THEN
    ASM_REWRITE_TAC[CUSP_FORMS_0; COMPLEX_ADD_RID]]);;

let CUSP_FORMS_DILATION_CUSP_OLDFORMS_PRIME = prove
 (`!k n q f.
        ~(q = 0) /\ q divides n /\
        f IN cusp_forms k (congruence_subgroup_1 (n DIV q))
        ==> (\z. f(Cx(&q) * z)) IN cusp_oldforms_prime k n q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME] THEN
  ABBREV_TAC `b = n DIV q` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [DIVIDES_DIV_MULT] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`\z:complex. Cx(&0)`; `f:complex->complex`] THEN
    ASM_REWRITE_TAC[CUSP_FORMS_0; COMPLEX_ADD_LID]]);;

let CUSP_OLDFORMS_PRIME_SUBSET_CUSP_OLDFORMS = prove
 (`!k n q.
        ~(n = 0) /\ prime q /\ q divides n
        ==> cusp_oldforms_prime k n q SUBSET cusp_oldforms k n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_CUSP_OLDFORMS_PRIME] THEN
  X_GEN_TAC `f:complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:complex->complex`; `v:complex->complex`] THEN
  STRIP_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_EQ THEN
  EXISTS_TAC `\z. (u:complex->complex) z + v(Cx(&q) * z)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `u:complex->complex`;
    `\z. (v:complex->complex)(Cx(&q) * z)`]
   CUSP_OLDFORMS_ADD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `n:num`; `q:num`]
      CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN ASM_REWRITE_TAC[]]);;

let CUSP_OLDFORMS_VSUM_CUSP_OLDFORMS_PRIME = prove
 (`!k n f.
        ~(n = 0)
        ==> (f IN cusp_oldforms k n <=>
             ?h. (!q. prime q /\ q divides n
                      ==> h q IN cusp_oldforms_prime k n q) /\
                 !z. z IN upper_halfplane
                     ==> f z = vsum {q | prime q /\ q divides n}
                                    (\q. h q z))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[IN_CUSP_OLDFORMS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`u:num->complex->complex`; `v:num->complex->complex`] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `\q z. (u:num->complex->complex) q z + v q (Cx(&q) * z)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `q:num`; `(u:num->complex->complex) q`;
      `\z. (v:num->complex->complex) q (Cx(&q) * z)`]
     CUSP_OLDFORMS_PRIME_ADD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k:int`; `n:num`; `q:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS_PRIME) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CUSP_FORMS_DILATION_CUSP_OLDFORMS_PRIME THEN
      ASM_SIMP_TAC[ETA_AX] THEN UNDISCH_TAC `prime q` THEN
      MESON_TAC[PRIME_0]];
    DISCH_THEN(X_CHOOSE_THEN `h:num->complex->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CUSP_OLDFORMS_EQ THEN
    EXISTS_TAC
     `\z. vsum {q | prime q /\ q divides n}
               (\q. (h:num->complex->complex) q z)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_OLDFORMS_VSUM THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `n:num`; `q:num`]
      CUSP_OLDFORMS_PRIME_SUBSET_CUSP_OLDFORMS) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-old subspace and changes of the level: the inclusion and the map    *)
(* f(z) |-> f(d z) send the q-old subspace of level n into that of level     *)
(* n d. The Fricke involution of level n exchanges the forms of level        *)
(* n DIV q with their dilations by q, up to factors, so it maps the q-old    *)
(* subspace to itself; as its adjoint is (-1)^k times the involution, it     *)
(* also maps the forms orthogonal to the q-old subspace to such forms. Every *)
(* cusp form of level n is the sum of an element of the q-old subspace and   *)
(* of a cusp form orthogonal to it, and the new subspace consists of the     *)
(* cusp forms that are orthogonal to the q-old subspaces for all primes q    *)
(* dividing n.                                                               *)
(* ------------------------------------------------------------------------- *)

let CUSP_OLDFORMS_PRIME_MONO = prove
 (`!k m n q.
        q divides n /\ n divides m
        ==> cusp_oldforms_prime k n q SUBSET cusp_oldforms_prime k m q`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `q = 0` THENL
   [UNDISCH_TAC `q divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides m` THEN
    REWRITE_TAC[DIVIDES_ZERO] THEN DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `n DIV q divides m DIV q` ASSUME_TAC THENL
   [UNDISCH_TAC `n divides m` THEN UNDISCH_TAC `q divides n` THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST1_TAC) THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_CUSP_OLDFORMS_PRIME] THEN
  X_GEN_TAC `f:complex->complex` THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `m:num`; `n:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:complex->complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:complex->complex` THEN
    MP_TAC(SPECL [`k:int`; `m DIV q`; `n DIV q`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let CUSP_OLDFORMS_PRIME_DILATION = prove
 (`!k n q d f.
        ~(d = 0) /\ ~(q = 0) /\ q divides n /\
        f IN cusp_oldforms_prime k n q
        ==> (\z. f(Cx(&d) * z)) IN cusp_oldforms_prime k (n * d) q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME] THEN
  SUBGOAL_THEN `(n * d) DIV q = n DIV q * d` SUBST1_TAC THENL
   [UNDISCH_TAC `q divides n` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:complex->complex`; `v:complex->complex`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION] THEN
  MAP_EVERY EXISTS_TAC
   [`\z. (u:complex->complex)(Cx(&d) * z)`;
    `\z. (v:complex->complex)(Cx(&d) * z)`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION;
               DILATION_IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let FRICKE_INVOLUTION_CUSP_OLDFORMS_PRIME = prove
 (`!k n q f.
        ~(n = 0) /\ q divides n /\ f IN cusp_oldforms_prime k n q
        ==> fricke_involution n k f IN cusp_oldforms_prime k n q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME] THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_CUSP_FORMS_1] THEN
  ABBREV_TAC `b = n DIV q` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:complex->complex`; `v:complex->complex`] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [DIVIDES_DIV_MULT] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> SUBST_ALL_TAC(SYM th)) THEN
  UNDISCH_TAC `~(b * q = 0)` THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z. complex_zpow (Cx(sqrt(&q))) (--k) * fricke_involution b k v z`;
    `\z. complex_zpow (Cx(sqrt(&q))) k * fricke_involution b k u z`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_FORMS_1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_FORMS_1 THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `fricke_involution (b * q) k
        (\z. (u:complex->complex) z + v(Cx(&q) * z)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
      ASM_REWRITE_TAC[MULT_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[FRICKE_INVOLUTION_ADD] THEN
    ASM_SIMP_TAC[FRICKE_INVOLUTION_DILATION] THEN
    REWRITE_TAC[FRICKE_INVOLUTION_LEVEL_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let FRICKE_INVOLUTION_ORTHOGONAL_CUSP_OLDFORMS_PRIME = prove
 (`!k n q f.
        ~(n = 0) /\ q divides n /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        (!g. g IN cusp_oldforms_prime k n q
             ==> petersson_product_on (congruence_subgroup_1 n) k f g =
                 Cx(&0))
        ==> !g. g IN cusp_oldforms_prime k n q
                ==> petersson_product_on (congruence_subgroup_1 n) k
                      (fricke_involution n k f) g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
    FRICKE_INVOLUTION_ADJOINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_OLDFORMS_PRIME THEN
  ASM_REWRITE_TAC[]);;

let CUSP_OLDFORMS_PRIME_ORTHOGONAL_DECOMPOSITION = prove
 (`!k n q f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> ?x y. x IN cusp_oldforms_prime k n q /\
                  y IN cusp_forms k (congruence_subgroup_1 n) /\
                  (!g. g IN cusp_oldforms_prime k n q
                       ==> petersson_product_on (congruence_subgroup_1 n) k
                             y g = Cx(&0)) /\
                  (!z. z IN upper_halfplane ==> f z = x z + y z)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_ORTHOGONAL_DECOMPOSITION THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_OLDFORMS_PRIME_SUBSET_CUSP_FORMS;
               CUSP_OLDFORMS_PRIME_0] THEN
  MAP_EVERY X_GEN_TAC
   [`a:complex`; `b:complex`; `x:complex->complex`; `y:complex->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `\z. a * (x:complex->complex) z`;
    `\z. b * (y:complex->complex) z`] CUSP_OLDFORMS_PRIME_ADD) THEN
  ASM_SIMP_TAC[CUSP_OLDFORMS_PRIME_CMUL]);;

let CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS_PRIME = prove
 (`!k n q f g.
        ~(n = 0) /\ prime q /\ q divides n /\
        f IN cusp_newforms k n /\ g IN cusp_oldforms_prime k n q
        ==> petersson_product_on (congruence_subgroup_1 n) k f g = Cx(&0)`,
  REWRITE_TAC[cusp_newforms; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `q:num`]
    CUSP_OLDFORMS_PRIME_SUBSET_CUSP_OLDFORMS) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS_PRIME_EQ = prove
 (`!k n f.
        ~(n = 0)
        ==> (f IN cusp_newforms k n <=>
             f IN cusp_forms k (congruence_subgroup_1 n) /\
             !q g. prime q /\ q divides n /\ g IN cusp_oldforms_prime k n q
                   ==> petersson_product_on (congruence_subgroup_1 n) k f g =
                       Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN SIMP_TAC[cusp_newforms; IN_ELIM_THM];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS_PRIME THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orth")) THEN
  ASM_REWRITE_TAC[cusp_newforms; IN_ELIM_THM] THEN
  X_GEN_TAC `g:complex->complex` THEN
  ASM_SIMP_TAC[CUSP_OLDFORMS_VSUM_CUSP_OLDFORMS_PRIME] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "h") ASSUME_TAC)) THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k f
      (\z. vsum {q | prime q /\ q divides n}
                (\q. (h:num->complex->complex) q z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RVSUM o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 FINITE_PRIME_FACTORS; CUSP_FORMS_IMP_MODULAR_FORMS;
                 IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS THEN
    EXISTS_TAC `q:num` THEN USE_THEN "h" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `q:num` THEN
  STRIP_TAC THEN USE_THEN "orth" MATCH_MP_TAC THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "h" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Traces between levels of Gamma_1. Let p and q be coprime and r a finite   *)
(* set of representatives of the cosets of Gamma_1(b q p) in Gamma_1(b q).   *)
(* The sum over x in r of the slashes by x maps the cusp forms of level b p  *)
(* to cusp forms of level b, and it maps f(q z), f of level b p, to g(q z)   *)
(* with g the sum of the slashes of f by the conjugates of the x. So for q   *)
(* dividing a the trace from level a p to level a maps the q-old subspace of *)
(* level a p into that of level a.                                           *)
(* ------------------------------------------------------------------------- *)

let CUSP_OLDFORMS_PRIME_TRACE = prove
 (`!k a p q r f.
        coprime(p,q) /\ ~(q = 0) /\ q divides a /\ FINITE r /\
        r SUBSET congruence_subgroup_1 a /\
        (!g. g IN congruence_subgroup_1 a
             ==> ?!x. x IN r /\
                      g IN right_coset modular_group
                             (congruence_subgroup_1 (a * p)) x) /\
        f IN cusp_oldforms_prime k (a * p) q
        ==> (\z. vsum r (\x. modular_slash k x f z)) IN
            cusp_oldforms_prime k a q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `q * b:num = b * q` SUBST_ALL_TAC THENL
   [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_CUSP_OLDFORMS_PRIME]) THEN
  SUBGOAL_THEN `((b * q) * p) DIV q = b * p /\ (b * q) DIV q = b`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(b * q) * p:num = q * b * p /\ b * q:num = q * b`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL [REWRITE_TAC[MULT_AC]; ASM_SIMP_TAC[DIV_MULT]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:complex->complex`; `v:complex->complex`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_CUSP_OLDFORMS_PRIME] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_TRACE_GEN THEN
    EXISTS_TAC `congruence_subgroup_1 ((b * q) * p)` THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                    CONGRUENCE_SUBGROUP_1_SUBSET] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\z. vsum (r:int^2^2->bool)
               (\x. modular_slash k x (u:complex->complex) z)`;
    `\z. vsum (r:int^2^2->bool)
               (\x. modular_slash k
                      (ring_mat2 (x$1$1) (&q * x$1$2)
                                 (x$2$1 div &q) (x$2$2))
                      (v:complex->complex) z)`] THEN
  MP_TAC(SPECL
   [`k:int`; `b:num`; `p:num`; `q:num`; `r:int^2^2->bool`;
    `u:complex->complex`] CUSP_FORMS_TRACE_CONGRUENCE_SUBGROUP_1_COPRIME) THEN
  MP_TAC(SPECL
   [`k:int`; `b:num`; `p:num`; `q:num`; `r:int^2^2->bool`;
    `v:complex->complex`] CUSP_FORMS_TRACE_DILATION_CONGRUENCE_SUBGROUP_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dil")) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "dil" (fun th ->
    REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `z IN upper_halfplane`))]) THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k x
     (\z. (u:complex->complex) z + (\z. v(Cx(&q) * z)) z) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (x:int^2^2) = &1`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN
      ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_1; SUBSET];
      CONV_TAC INT_REDUCE_CONV];
    REWRITE_TAC[MODULAR_SLASH_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* Forms orthogonal to the q-old subspace at higher levels. Let q divide a,  *)
(* let p > 0 be coprime to q, and let w be a cusp form of level a that is    *)
(* orthogonal to the q-old subspace of level a. Then w is orthogonal to the  *)
(* q-old subspace of level a p, since the trace is adjoint to the inclusion; *)
(* and w(p z) is orthogonal to it, since it is a multiple of the Fricke      *)
(* involution of level a p of the Fricke involution of level a of w. Hence,  *)
(* for primes p and q dividing n, every cusp form v of level n DIV p is      *)
(* x + y with x(p z) in the q-old subspace of level n and y(p z) orthogonal  *)
(* to it (for p = q take x = v).                                             *)
(* ------------------------------------------------------------------------- *)

let CUSP_OLDFORMS_PRIME_ORTHOGONAL_LEVEL_MUL = prove
 (`!k a p q w.
        ~(a = 0) /\ ~(p = 0) /\ coprime(p,q) /\ q divides a /\
        w IN cusp_forms k (congruence_subgroup_1 a) /\
        (!f. f IN cusp_oldforms_prime k a q
             ==> petersson_product_on (congruence_subgroup_1 a) k w f =
                 Cx(&0))
        ==> !f. f IN cusp_oldforms_prime k (a * p) q
                ==> petersson_product_on (congruence_subgroup_1 (a * p)) k
                      w f = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a * p = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 divides a` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 a`; `congruence_subgroup_1 (a * p)`]
    MODULAR_SUBGROUP_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CONGRUENCE_SUBGROUP_1_SUBSET] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `f IN cusp_forms k (congruence_subgroup_1 (a * p)) /\
    w IN cusp_forms k (congruence_subgroup_1 (a * p))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:int`; `a * p:num`; `a:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    REWRITE_TAC[SUBSET] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 (a * p)`; `k:int`; `f:complex->complex`;
    `w:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 a`; `congruence_subgroup_1 (a * p)`; `k:int`;
    `r:int^2^2->bool`; `f:complex->complex`; `w:complex->complex`]
   PETERSSON_PRODUCT_ON_TRACE) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CONGRUENCE_SUBGROUP_1_SUBSET;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `a:num`; `p:num`; `q:num`; `r:int^2^2->bool`;
    `f:complex->complex`] CUSP_OLDFORMS_PRIME_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = \z. vsum (r:int^2^2->bool)
                  (\x. modular_slash k x (f:complex->complex) z)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `t IN cusp_forms k (congruence_subgroup_1 a)` ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 a`; `k:int`; `w:complex->complex`;
    `t:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CNJ_CX; COMPLEX_MUL_RZERO]);;

let CUSP_OLDFORMS_PRIME_ORTHOGONAL_DILATION = prove
 (`!k a p q w.
        ~(a = 0) /\ ~(p = 0) /\ coprime(p,q) /\ q divides a /\
        w IN cusp_forms k (congruence_subgroup_1 a) /\
        (!f. f IN cusp_oldforms_prime k a q
             ==> petersson_product_on (congruence_subgroup_1 a) k w f =
                 Cx(&0))
        ==> !f. f IN cusp_oldforms_prime k (a * p) q
                ==> petersson_product_on (congruence_subgroup_1 (a * p)) k
                      (\z. w(Cx(&p) * z)) f = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a * p = 0) /\ q divides a * p` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN UNDISCH_TAC `q divides a` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `w1 = fricke_involution a k w` THEN
  SUBGOAL_THEN
   `w1 IN cusp_forms k (congruence_subgroup_1 a) /\
    w1 IN cusp_forms k (congruence_subgroup_1 (a * p))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "w1" THEN MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_FORMS_1 THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`k:int`; `a * p:num`; `a:num`]
        CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
      REWRITE_TAC[SUBSET] THEN
      ANTS_TAC THENL [CONV_TAC NUMBER_RULE; SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `a:num`; `q:num`; `w:complex->complex`]
    FRICKE_INVOLUTION_ORTHOGONAL_CUSP_OLDFORMS_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `a:num`; `p:num`; `q:num`; `w1:complex->complex`]
   CUSP_OLDFORMS_PRIME_ORTHOGONAL_LEVEL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `a * p:num`; `q:num`; `w1:complex->complex`]
    FRICKE_INVOLUTION_ORTHOGONAL_CUSP_OLDFORMS_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c = complex_zpow (Cx(sqrt(&p))) k * complex_zpow (--Cx(&1)) k` THEN
  SUBGOAL_THEN `~(c = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_ZPOW_EQ_0; CX_INJ; SQRT_EQ_0;
                REAL_OF_NUM_EQ; COMPLEX_RING `~(--Cx(&1) = Cx(&0))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> fricke_involution (a * p) k w1 z = c * w(Cx(&p) * z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[FRICKE_INVOLUTION_LEVEL_MUL] THEN EXPAND_TAC "w1" THEN
    MP_TAC(SPECL
     [`a:num`; `k:int`; `w:complex->complex`; `Cx(&p) * z`]
     FRICKE_INVOLUTION_SQUARE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 (a * p)) k
      (\z. inv c * fricke_involution (a * p) k w1 z) f` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
    lhand o snd) THEN
  REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 FRICKE_INVOLUTION_CUSP_FORMS_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]);;

let CUSP_OLDFORMS_PRIME_DILATION_DECOMPOSITION = prove
 (`!k n p q v.
        ~(n = 0) /\ prime p /\ p divides n /\ prime q /\ q divides n /\
        v IN cusp_forms k (congruence_subgroup_1 (n DIV p))
        ==> ?x y. (\z. x(Cx(&p) * z)) IN cusp_oldforms_prime k n q /\
                  y IN cusp_forms k (congruence_subgroup_1 (n DIV p)) /\
                  (!f. f IN cusp_oldforms_prime k n q
                       ==> petersson_product_on (congruence_subgroup_1 n) k
                             (\z. y(Cx(&p) * z)) f = Cx(&0)) /\
                  (!z. z IN upper_halfplane ==> v z = x z + y z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `p:num = q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:complex->complex`; `\z:complex. Cx(&0)`] THEN
    ASM_REWRITE_TAC[CUSP_FORMS_0; COMPLEX_ADD_RID;
                    PETERSSON_PRODUCT_ON_LZERO] THEN
    MATCH_MP_TAC CUSP_FORMS_DILATION_CUSP_OLDFORMS_PRIME THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `prime q` THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [DIVIDES_DIV_MULT] THEN
  ABBREV_TAC `b = n DIV p` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `coprime(p:num,q)` ASSUME_TAC THENL
   [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b = 0) /\ ~(p = 0) /\ ~(q = 0) /\ q divides b`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(b * p = 0)` THEN
    SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `prime q` THEN MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`q divides b * p`; `coprime(p:num,q)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `b:num`; `q:num`; `v:complex->complex`]
    CUSP_OLDFORMS_PRIME_ORTHOGONAL_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:complex->complex` THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `y:complex->complex` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_OLDFORMS_PRIME_DILATION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CUSP_OLDFORMS_PRIME_ORTHOGONAL_DILATION THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The level theorem. First the main step: let q be a prime dividing n, l a  *)
(* multiple of n with l DIV n coprime to q, g in the new subspace of level   *)
(* n, and f a cusp form of level l DIV q with the same a(j) as g at the j    *)
(* coprime to d. Then g = 0: f is in the q-old subspace of level l and g is  *)
(* orthogonal to it; f - g is a sum of functions v p (p z) by the main       *)
(* lemma; splitting each of them into a part in the q-old subspace and a     *)
(* part y p (p z) orthogonal to it shows that g plus the sum of the          *)
(* y p (p z) is in the q-old subspace and orthogonal to it, hence 0; so the  *)
(* a(j) of g vanish at the j coprime to l, and g is old by the main lemma.   *)
(* If n does not divide m, this applies with l the least common multiple of  *)
(* n and m and a prime q dividing n / gcd(n,m).                              *)
(* ------------------------------------------------------------------------- *)

let CUSP_NEWFORMS_LEVEL_LEMMA = prove
 (`!k n l q d f g.
        ~(l = 0) /\ ~(d = 0) /\ prime q /\ q divides n /\ n divides l /\
        coprime(l DIV n,q) /\
        g IN cusp_newforms k n /\
        f IN cusp_forms k (congruence_subgroup_1 (l DIV q)) /\
        (!j. coprime(j,d) ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "coeff"))))))))) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "new") o
    REWRITE_RULE[cusp_newforms; IN_ELIM_THM] o
    check (fun th -> concl th = `(g:complex->complex) IN cusp_newforms k n`))
  THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(q = 0) /\ q divides l` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides l` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      UNDISCH_TAC `prime q` THEN MESON_TAC[PRIME_0];
      MAP_EVERY UNDISCH_TAC [`q divides n`; `n divides l`] THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?r. n * r = l /\ ~(r = 0) /\ coprime(r,q)`
  (X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `l DIV n` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT];
      ASM_CASES_TAC `l DIV n = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g IN cusp_forms k (congruence_subgroup_1 l) /\
    f IN cusp_forms k (congruence_subgroup_1 l) /\
    f IN cusp_oldforms_prime k l q`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ r /\ (r ==> q) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`k:int`; `l:num`; `n:num`]
        CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`k:int`; `l:num`; `q:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS_PRIME) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `l:num`; `d:num`; `\z. (f:complex->complex) z - g z`]
   MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 l`; `f:complex->complex`;
      `g:complex->complex`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "coeff" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `coprime(j:num,d)`);
                  COMPLEX_SUB_REFL]);
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num->complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "sum")))] THEN
  SUBGOAL_THEN
   `?x y. !p. prime p /\ p divides l
              ==> (\z. x p (Cx(&p) * z)) IN cusp_oldforms_prime k l q /\
                  y p IN cusp_forms k (congruence_subgroup_1 (l DIV p)) /\
                  (!e. e IN cusp_oldforms_prime k l q
                       ==> petersson_product_on (congruence_subgroup_1 l) k
                             (\z. y p (Cx(&p) * z)) e = Cx(&0)) /\
                  (!z. z IN upper_halfplane ==> v p z = x p z + y p z)`
  (X_CHOOSE_THEN `x:num->complex->complex`
    (X_CHOOSE_THEN `y:num->complex->complex` (LABEL_TAC "xy"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `l:num`; `p:num`; `q:num`; `(v:num->complex->complex) p`]
     CUSP_OLDFORMS_PRIME_DILATION_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "v" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ p divides l
        ==> ~(p = 0) /\
            (\z. (y:num->complex->complex) p (Cx(&p) * z)) IN
            cusp_forms k (congruence_subgroup_1 l)`
  (LABEL_TAC "ydil") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    USE_THEN "xy" (MP_TAC o C MATCH_MP (ASSUME `prime p /\ p divides l`)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `prime p` THEN MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [DIVIDES_DIV_MULT] THEN
    SPEC_TAC(`l DIV p`,`b:num`) THEN GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \z. (f:complex->complex) z -
            vsum {p | prime p /\ p divides l}
                 (\p. (x:num->complex->complex) p (Cx(&p) * z))` THEN
  SUBGOAL_THEN `h IN cusp_oldforms_prime k l q` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC CUSP_OLDFORMS_PRIME_SUB THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_OLDFORMS_PRIME_VSUM THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    USE_THEN "xy" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `prime p /\ p divides l`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. vsum {p | prime p /\ p divides l}
              (\p. (y:num->complex->complex) p (Cx(&p) * z))) IN
    cusp_forms k (congruence_subgroup_1 l) /\
    h IN cusp_forms k (congruence_subgroup_1 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_VSUM THEN
      ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      USE_THEN "ydil" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `prime p /\ p divides l`)]);
      MATCH_MP_TAC CUSP_OLDFORMS_PRIME_IMP_CUSP_FORMS THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> h z = g z + vsum {p | prime p /\ p divides l}
                             (\p. (y:num->complex->complex) p (Cx(&p) * z))`
  (LABEL_TAC "heq") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[] THEN
    USE_THEN "sum" (MP_TAC o C MATCH_MP (ASSUME `z IN upper_halfplane`)) THEN
    SUBGOAL_THEN
     `vsum {p | prime p /\ p divides l}
           (\p. (v:num->complex->complex) p (Cx(&p) * z)) =
      vsum {p | prime p /\ p divides l} (\p. x p (Cx(&p) * z)) +
      vsum {p | prime p /\ p divides l} (\p. y p (Cx(&p) * z))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_ADD; FINITE_PRIME_FACTORS] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      USE_THEN "xy" (MP_TAC o C MATCH_MP
       (ASSUME `prime p /\ p divides l`)) THEN
      DISCH_THEN(MP_TAC o SPEC `Cx(&p) * z` o el 3 o CONJUNCTS) THEN
      USE_THEN "ydil" (MP_TAC o CONJUNCT1 o C MATCH_MP
       (ASSUME `prime p /\ p divides l`)) THEN
      ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE];
      MATCH_ACCEPT_TAC(COMPLEX_RING
       `!a b c d:complex. a - b = c + d ==> a - c = b + d`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 l) k h h = Cx(&0)`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `petersson_product_on (congruence_subgroup_1 l) k
        (\z. (g:complex->complex) z +
             vsum {p | prime p /\ p divides l}
                  (\p. (y:num->complex->complex) p (Cx(&p) * z))) h` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
      REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
      USE_THEN "heq" ACCEPT_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LADD o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                   CUSP_FORMS_IMP_MODULAR_FORMS];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LVSUM o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                   CUSP_FORMS_IMP_MODULAR_FORMS; FINITE_PRIME_FACTORS;
                   IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `petersson_product_on (congruence_subgroup_1 l) k g h = Cx(&0)`
    SUBST1_TAC THENL
     [MP_TAC(SPECL
       [`k:int`; `n:num`; `r:num`; `q:num`; `g:complex->complex`]
       CUSP_OLDFORMS_PRIME_ORTHOGONAL_LEVEL_MUL) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `e:complex->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS_PRIME THEN
        EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_ADD_LID] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `p:num` THEN
    DISCH_TAC THEN
    USE_THEN "xy" (MP_TAC o C MATCH_MP (ASSUME `prime p /\ p divides l`)) THEN
    DISCH_THEN(MP_TAC o SPEC `h:complex->complex` o el 2 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 l`; `k:int`; `h:complex->complex`]
   PETERSSON_PRODUCT_ON_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(LABEL_TAC "h0") THEN
  SUBGOAL_THEN `!j. coprime(j,l) ==> qcoefficient (&1) g j = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&1:real`; `g:complex->complex`;
      `\z. vsum {p | prime p /\ p divides l}
                (\p. --((y:num->complex->complex) p (Cx(&p) * z)))`]
     QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[VSUM_NEG] THEN
      USE_THEN "h0" (MP_TAC o C MATCH_MP (ASSUME `z IN upper_halfplane`)) THEN
      USE_THEN "heq" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `z IN upper_halfplane`)]) THEN
      MATCH_ACCEPT_TAC(COMPLEX_RING
       `!a b:complex. a + b = Cx(&0) ==> a = --b`);
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `l:num`; `{p | prime p /\ p divides l}`;
      `\p z. --((y:num->complex->complex) p z)`; `j:num`]
     QCOEFFICIENT_VSUM_DILATION_EQ_0) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      MATCH_MP_TAC CUSP_FORMS_NEG THEN
      USE_THEN "xy" (fun th ->
        REWRITE_TAC[ETA_AX;
                    MATCH_MP th (ASSUME `prime p /\ p divides l`)]);
      UNDISCH_TAC `coprime(j:num,l)` THEN REWRITE_TAC[COPRIME_PRIME_EQ] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `l:num`; `g:complex->complex`]
    MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS_CUSP_OLDFORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `g:complex->complex`]
   PETERSSON_PRODUCT_ON_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CUSP_NEWFORMS_LEVEL_DIVIDES = prove
 (`!k n m d f g.
        ~(n = 0) /\ ~(d = 0) /\
        g IN cusp_newforms k n /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        f IN cusp_forms k (congruence_subgroup_1 m) /\
        (!j. coprime(j,d) ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> n divides m`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `m = 0` THENL [ASM_REWRITE_TAC[DIVIDES_0]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`] GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `e = gcd(n:num,m)` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n1:num`; `m1:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(n1 = 1)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(n divides m)` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["n"; "m"] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(m1 = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `prime q` THEN MESON_TAC[PRIME_0];
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(m = 0)` THEN
      EXPAND_TAC "m" THEN REWRITE_TAC[MULT_CLAUSES]];
    ALL_TAC] THEN
  UNDISCH_TAC `~(!z. z IN upper_halfplane ==> g z = Cx(&0))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_NEWFORMS_LEVEL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `n:num`; `n * m1:num`; `q:num`; `d:num`;
    `f:complex->complex`] THEN
  ASM_SIMP_TAC[MULT_EQ_0; DIV_MULT] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "n" THEN UNDISCH_TAC `q divides n1` THEN
    CONV_TAC NUMBER_RULE;
    CONV_TAC NUMBER_RULE;
    MAP_EVERY UNDISCH_TAC [`coprime(n1:num,m1)`; `q divides n1`] THEN
    CONV_TAC NUMBER_RULE;
    MP_TAC(SPECL [`k:int`; `(n * m1) DIV q`; `m:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    REWRITE_TAC[SUBSET] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `q divides n1` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `n2:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `(n * m1) DIV q = n2 * m` SUBST1_TAC THENL
     [SUBGOAL_THEN `n * m1:num = q * n2 * m` SUBST1_TAC THENL
       [MAP_EVERY EXPAND_TAC ["n"; "m"] THEN REWRITE_TAC[MULT_AC];
        ASM_SIMP_TAC[DIV_MULT]];
      CONV_TAC NUMBER_RULE]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences: a form in the new subspace is determined by its a(j) with j *)
(* coprime to d; strong multiplicity one for the new subspaces of all        *)
(* levels; a form in the new subspace of level n that is not 0 is a cusp     *)
(* form of level m only if n divides m; and a cusp form of level m with the  *)
(* a(j), j coprime to d, of a form g in the new subspace of level n differs  *)
(* from g by an element of the old subspace of level m. The level theorem    *)
(* for forms on Gamma_0(m) and for forms with character.                     *)
(* ------------------------------------------------------------------------- *)

let CUSP_NEWFORMS_QCOEFFICIENT_COPRIME_EQ_0 = prove
 (`!k n d g.
        ~(n = 0) /\ ~(d = 0) /\ g IN cusp_newforms k n /\
        (!j. coprime(j,d) ==> qcoefficient (&1) g j = Cx(&0))
        ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cusp_newforms; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `g:complex->complex`]
   PETERSSON_PRODUCT_ON_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS_CUSP_OLDFORMS THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]);;

let CUSP_NEWFORMS_EQ_QCOEFFICIENT_COPRIME = prove
 (`!k n d f g.
        ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_newforms k n /\ g IN cusp_newforms k n /\
        (!j. coprime(j,d) ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  let lemma = prove
   (`!k n f g.
          ~(n = 0) /\ f IN cusp_newforms k n /\ g IN cusp_newforms k n
          ==> (\z. f z - g z) IN cusp_newforms k n`,
    REPEAT GEN_TAC THEN REWRITE_TAC[cusp_newforms; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[CUSP_FORMS_SUB] THEN
    X_GEN_TAC `e:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
      `g:complex->complex`; `e:complex->complex`]
     PETERSSON_PRODUCT_ON_LSUB) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                   CUSP_FORMS_IMP_MODULAR_FORMS] THEN
      MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      MATCH_MP_TAC CUSP_OLDFORMS_IMP_CUSP_FORMS THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_SUB_REFL]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `d:num`; `\z. (f:complex->complex) z - g z`]
   CUSP_NEWFORMS_QCOEFFICIENT_COPRIME_EQ_0) THEN
  ASM_SIMP_TAC[lemma] THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`;
    `g:complex->complex`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[cusp_newforms; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_SUB_REFL]]);;

let CUSP_NEWFORMS_STRONG_MULTIPLICITY_ONE = prove
 (`!k m n d f g.
        ~(m = 0) /\ ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_newforms k m /\ g IN cusp_newforms k n /\
        (!j. coprime(j,d) ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> (!z. z IN upper_halfplane ==> f z = g z) /\
            (~(!z. z IN upper_halfplane ==> g z = Cx(&0)) ==> m = n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "coeff")))))) THEN
  SUBGOAL_THEN
   `f IN cusp_forms k (congruence_subgroup_1 m) /\
    g IN cusp_forms k (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(f:complex->complex) IN cusp_newforms k m`;
      `(g:complex->complex) IN cusp_newforms k n`] THEN
    SIMP_TAC[cusp_newforms; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `!z. z IN upper_halfplane ==> g z = Cx(&0)` THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CUSP_NEWFORMS_QCOEFFICIENT_COPRIME_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `m:num`; `d:num`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "coeff" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `coprime(j:num,d)`)]) THEN
    MP_TAC(ISPECL [`&1:real`; `g:complex->complex`; `\z:complex. Cx(&0)`]
      QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_NEWFORMS_LEVEL_DIVIDES THEN
      MAP_EVERY EXISTS_TAC
       [`k:int`; `d:num`; `g:complex->complex`; `f:complex->complex`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(!z. z IN upper_halfplane ==> g z = Cx(&0))` THEN
        REWRITE_TAC[] THEN
        MATCH_MP_TAC CUSP_NEWFORMS_QCOEFFICIENT_COPRIME_EQ_0 THEN
        MAP_EVERY EXISTS_TAC [`k:int`; `n:num`; `d:num`] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        USE_THEN "coeff" (fun th ->
          REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `coprime(j:num,d)`))]) THEN
        MP_TAC(ISPECL
         [`&1:real`; `f:complex->complex`; `\z:complex. Cx(&0)`]
          QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID];
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "coeff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC CUSP_NEWFORMS_LEVEL_DIVIDES THEN
      MAP_EVERY EXISTS_TAC
       [`k:int`; `d:num`; `f:complex->complex`; `g:complex->complex`] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "coeff" ACCEPT_TAC];
    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC CUSP_NEWFORMS_EQ_QCOEFFICIENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `n:num`; `d:num`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "coeff" ACCEPT_TAC]);;

let CUSP_NEWFORMS_CUSP_FORMS_LEVEL_DIVIDES = prove
 (`!k m n g.
        ~(n = 0) /\ g IN cusp_newforms k n /\
        g IN cusp_forms k (congruence_subgroup_1 m) /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0))
        ==> n divides m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_LEVEL_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `1`; `g:complex->complex`; `g:complex->complex`] THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let CUSP_NEWFORMS_DISTINCT_LEVELS = prove
 (`!k m n g.
        ~(m = 0) /\ ~(n = 0) /\ ~(m = n) /\
        g IN cusp_newforms k m /\ g IN cusp_newforms k n
        ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `m:num`; `n:num`; `1`; `g:complex->complex`;
    `g:complex->complex`] CUSP_NEWFORMS_STRONG_MULTIPLICITY_ONE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[]);;

let CUSP_NEWFORMS_SUB_CUSP_OLDFORMS = prove
 (`!k m n d f g.
        ~(m = 0) /\ ~(n = 0) /\ ~(d = 0) /\
        g IN cusp_newforms k n /\
        f IN cusp_forms k (congruence_subgroup_1 m) /\
        (!j. coprime(j,d) ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> (\z. f z - g z) IN cusp_oldforms k m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "coeff")))))) THEN
  SUBGOAL_THEN `g IN cusp_forms k (congruence_subgroup_1 n)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:complex->complex) IN cusp_newforms k n` THEN
    SIMP_TAC[cusp_newforms; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `g IN cusp_forms k (congruence_subgroup_1 m)` ASSUME_TAC THENL
   [ASM_CASES_TAC `!z. z IN upper_halfplane ==> g z = Cx(&0)` THENL
     [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
      ASM_SIMP_TAC[CUSP_FORMS_0; SUBGROUP_OF_IMP_SUBSET;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
      MP_TAC(SPECL [`k:int`; `m:num`; `n:num`]
        CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
      REWRITE_TAC[SUBSET] THEN ANTS_TAC THENL
       [MATCH_MP_TAC CUSP_NEWFORMS_LEVEL_DIVIDES THEN
        MAP_EVERY EXISTS_TAC
         [`k:int`; `d:num`; `f:complex->complex`; `g:complex->complex`] THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "coeff" ACCEPT_TAC;
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC MAIN_LEMMA_CONGRUENCE_SUBGROUP_1_MODULUS_CUSP_OLDFORMS THEN
  EXISTS_TAC `d:num` THEN ASM_SIMP_TAC[CUSP_FORMS_SUB] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 m`; `f:complex->complex`;
    `g:complex->complex`; `j:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "coeff" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `coprime(j:num,d)`);
                COMPLEX_SUB_REFL]));;

let CUSP_NEWFORMS_LEVEL_DIVIDES_CONGRUENCE_SUBGROUP_0 = prove
 (`!k n m d f g.
        ~(n = 0) /\ ~(d = 0) /\
        g IN cusp_newforms k n /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        f IN cusp_forms k (congruence_subgroup_0 m) /\
        (!j. coprime(j,d) ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> n divides m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_LEVEL_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `d:num`; `f:complex->complex`; `g:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:int`; `m:num`] CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let CUSP_NEWFORMS_LEVEL_DIVIDES_CHARACTER = prove
 (`!k n m c d f g.
        ~(n = 0) /\ ~(d = 0) /\
        g IN cusp_newforms k n /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        f IN cusp_forms_character k m c /\
        (!j. coprime(j,d) ==> qcoefficient (&1) f j = qcoefficient (&1) g j)
        ==> n divides m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_LEVEL_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`k:int`; `d:num`; `f:complex->complex`; `g:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
  EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[]);;
