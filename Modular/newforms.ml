(* ========================================================================= *)
(* Newforms: the new subspace of the cusp forms of level n, its eigenforms,  *)
(* and the basis of newforms.                                                *)
(*                                                                           *)
(* For an integer weight k and a level n, cusp_newforms k n (defined in      *)
(* Modular/oldforms.ml) is the set of the cusp forms for Gamma_1(n) that are *)
(* orthogonal to the old subspace cusp_oldforms k n for the Petersson        *)
(* product. This file defines                                                *)
(*                                                                           *)
(*   hecke_newforms k n    the newforms of weight k and level n: the f in    *)
(*                         cusp_newforms k n with a_1(f) = 1 that are        *)
(*                         eigenfunctions of all Hecke operators T_m, m > 0, *)
(*                         and of all diamond operators <d> of level n       *)
(*                                                                           *)
(* and proves that the newforms are an orthogonal basis of the new subspace. *)
(* Below, G1 is congruence_subgroup_1 n, <f,g> is petersson_product_on G1 k  *)
(* f g of Modular/subgroup_petersson.ml, T_m is hecke_operator_level n m k   *)
(* of Modular/hecke_level.ml (U_p for a prime p dividing n), <d> is          *)
(* diamond_operator n k d of Modular/congruence_forms.ml, W is               *)
(* fricke_involution n k of Modular/atkin_lehner.ml, a_m(f) is qcoefficient  *)
(* (&1) f m, and "the operators coprime to n" are the T_m and <d> with m and *)
(* d coprime to n. Equations between functions hold on the upper half-plane, *)
(* the weight k is an arbitrary integer, and n is not 0 unless a statement   *)
(* holds for all n.                                                          *)
(*                                                                           *)
(* The new subspace:                                                         *)
(*   CUSP_NEWFORMS_0, _ADD, _SUB, _CMUL, _NEG, _VSUM, _EQ: it is closed      *)
(*     under linear combinations and under changes off the upper half-plane. *)
(*   IN_CUSP_NEWFORMS_GENERATORS: a cusp form is new iff it is orthogonal to *)
(*     the cusp forms u for Gamma_1(n DIV p) and to their dilations u(p z),  *)
(*     for the primes p dividing n.                                          *)
(*   CUSP_OLDFORMS_INTER_CUSP_NEWFORMS,                                      *)
(*     CUSP_FORMS_OLDFORMS_NEWFORMS_DECOMPOSITION (and _UNIQUE),             *)
(*     MODULE_ISOMORPHISM_CUSP_OLDFORMS_NEWFORMS: a form that is old and new *)
(*     vanishes, every cusp form for Gamma_1(n) is the sum of an old form    *)
(*     and a new form in exactly one way, and the module of the cusp forms   *)
(*     is the direct sum of the submodules of the old and of the new forms   *)
(*     (SUBMODULE_CUSP_NEWFORMS, and SUBMODULE_CUSP_OLDFORMS of              *)
(*     Modular/oldforms.ml).                                                 *)
(*   CUSP_NEWFORMS_LEVEL_ONE: cusp_newforms k 1 is the set of all cusp forms *)
(*     of level one.                                                         *)
(*                                                                           *)
(* Stability:                                                                *)
(*   DIAMOND_OPERATOR_CUSP_NEWFORMS, FRICKE_INVOLUTION_CUSP_NEWFORMS,        *)
(*     HECKE_OPERATOR_LEVEL_CUSP_NEWFORMS: the new subspace is mapped to     *)
(*     itself by all <d>, by W and by all T_m, m > 0, in particular by U_p   *)
(*     for the primes p dividing n. (The old subspace is mapped to itself by *)
(*     W and by T_m for every m > 0: Modular/oldforms.ml; and for every      *)
(*     m > 0 the adjoint of T_m is W T_m W^-1:                               *)
(*     Modular/hecke_level_adjoint.ml.)                                      *)
(*                                                                           *)
(* The first coefficient (a form for Gamma_1(n), not 0, that is an           *)
(* eigenfunction of the <d> with d coprime to n has exactly one Dirichlet    *)
(* character mod n, whose values at these d are the eigenvalues:             *)
(* Modular/hecke_level_adjoint.ml and Modular/congruence_forms.ml):          *)
(*   CUSP_NEWFORMS_EIGENFUNCTION_EQ_0: a common eigenfunction f of the       *)
(*     operators coprime to n in the new subspace with a_1(f) = 0 vanishes.  *)
(*   CUSP_NEWFORMS_EIGENFUNCTION_HECKE_OPERATOR_LEVEL,                       *)
(*     HECKE_NEWFORMS_NORMALIZE, CUSP_NEWFORMS_EIGENFUNCTION_MULTIPLE: such  *)
(*     an f is an eigenfunction of all T_m, m > 0 (a_1(f) T_m f = a_m(f) f), *)
(*     and if f is not 0, then f / a_1(f) is a newform.                      *)
(*                                                                           *)
(* Newforms:                                                                 *)
(*   IN_HECKE_NEWFORMS, HECKE_NEWFORMS_CHARACTER (and _UNIQUE): T_m f =      *)
(*     a_m(f) f for all m > 0, and f has exactly one Dirichlet character c   *)
(*     mod n.                                                                *)
(*   HECKE_NEWFORMS_QCOEFFICIENT_MUL, _PRIME_POWER, _PRODUCT,                *)
(*     HECKE_NEWFORMS_QCOEFFICIENT_PRIME_MUL, _PRIME_DIVIDES, _CNJ:          *)
(*     a(m m') = a(m) a(m') for coprime m and m',                            *)
(*     a(p^(r+2)) = a(p) a(p^(r+1)) - c(p) p^(k-1) a(p^r), the general       *)
(*     product formula, its case a(p l) = a(p) a(l) - c(p) p^(k-1) a(l / p)  *)
(*     for a prime p (the last term only if p divides l), a(p l) = a(p) a(l) *)
(*     for a prime p dividing n, and cnj(a(m)) = cnj(c m) a(m) for m coprime *)
(*     to n.                                                                 *)
(*   HECKE_NEWFORMS_MULTIPLICITY_ONE,                                        *)
(*     CUSP_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE: two newforms with the same *)
(*     a(m) at all m coprime to n agree (HECKE_NEWFORMS_CHARACTER_EQ: they   *)
(*     have the same character), and two common eigenfunctions of the        *)
(*     operators coprime to n in the new subspace with the same eigenvalues  *)
(*     of the T_m are proportional.                                          *)
(*   PETERSSON_PRODUCT_ON_HECKE_NEWFORMS: different newforms are orthogonal. *)
(*   FINITE_HECKE_NEWFORMS, HECKE_NEWFORMS_BASIS, HAS_SIZE_HECKE_NEWFORMS:   *)
(*     the restrictions of the newforms to the upper half-plane are finite   *)
(*     in number, they are a basis of the submodule of the new forms of      *)
(*     cusp_forms_module k G1, and their number is its dimension.            *)
(*   HECKE_NEWFORMS_EXPANSION, _EXPANSION_UNIQUE, _INDEPENDENT,              *)
(*     CUSP_NEWFORMS_HECKE_NEWFORMS_BASIS: every f in the new subspace is    *)
(*     the sum over the newforms g of (<f,g> / <g,g>) g, with unique         *)
(*     coefficients; and a summary in terms of a finite set of newforms.     *)
(*   HECKE_NEWFORMS_LEVEL_ONE: the newforms of level 1 are the cusp forms in *)
(*     hecke_eigenforms k of Modular/hecke_eigenforms.ml.                    *)
(*   FRICKE_INVOLUTION_HECKE_NEWFORMS: W f is a nonzero multiple of a        *)
(*     newform with the character cnj o c and the coefficients cnj(a(m)) at  *)
(*     the m coprime to n.                                                   *)
(*   MODULAR_SLASH_ATKIN_LEHNER_CUSP_NEWFORMS: for a prime q dividing n the  *)
(*     slash by an Atkin-Lehner matrix for q (determinant q, q dividing the  *)
(*     diagonal entries, n dividing the lower left entry) maps the new       *)
(*     subspace to itself (as it does the old subspace:                      *)
(*     Modular/oldforms.ml).                                                 *)
(*   HECKE_NEWFORMS_QCOEFFICIENT_PRIME_EXACT_DIVISOR,                        *)
(*     HECKE_NEWFORMS_MODULAR_SLASH_ATKIN_LEHNER,                            *)
(*     HECKE_NEWFORMS_ATKIN_LEHNER_INVOLUTION: for a prime q dividing n      *)
(*     exactly once, if c is induced by a character c' mod n DIV q, then     *)
(*     a(q)^2 = c'(q) q^(k-2), and the slash of f by an Atkin-Lehner matrix  *)
(*     for q is a multiple of f; for a newform f for Gamma_0(n),             *)
(*     atkin_lehner_involution n q k f = e f with e = 1 or e = -1, and a(q)  *)
(*     = -e q^(k/2-1).                                                       *)
(*   HECKE_NEWFORMS_QCOEFFICIENT_PRIME_SQUARE_DIVIDES (and _0 for the forms  *)
(*     for Gamma_0(n)): a(q) = 0 for a prime q whose square divides n, if c  *)
(*     is induced by a character mod n DIV q.                                *)
(*   HECKE_NEWFORMS_EULER_PRODUCT: the Euler product of the Dirichlet series *)
(*     of a newform, where the series converges absolutely.                  *)
(*                                                                           *)
(* Method. The statements follow Diamond and Shurman, A First Course in      *)
(* Modular Forms, sections 5.6 to 5.8. The adjoint of T_m is W T_m W^-1 for  *)
(* every m > 0 (HECKE_OPERATOR_LEVEL_ADJOINT_FRICKE of                       *)
(* Modular/hecke_level_adjoint.ml, where it is obtained for all m at once    *)
(* from the adjoints of unions of double cosets). Since W and all T_m map    *)
(* the old subspace to itself (Modular/oldforms.ml), so do the adjoints, and *)
(* the new subspace is stable. If f in the new                               *)
(* subspace is a common eigenfunction of the operators coprime to n with     *)
(* a_1(f) = 0, then a_m(f) = 0 for all m coprime to n, and f has a           *)
(* character, so f is old by the main lemma                                  *)
(* (MAIN_LEMMA_CHARACTER_CUSP_OLDFORMS of Modular/oldforms.ml), hence 0.     *)
(* Applied to a_1(f) T_m f - a_m(f) f and to the difference of two newforms, *)
(* this gives the eigenfunction property for all m and multiplicity one. The *)
(* basis comes from the spectral theorem                                     *)
(* CUSP_FORMS_HECKE_EIGENBASIS_SUBMODULE of Modular/hecke_level_adjoint.ml   *)
(* for the submodule of the new forms: its eigenbasis consists of multiples  *)
(* of newforms, so a new form orthogonal to all newforms vanishes, and the   *)
(* expansion follows by subtracting the orthogonal projection                *)
(* (MODULE_BASIS_SUBMODULE and MODULE_ORTHOGONAL_PROJECTION of               *)
(* Library/linear_algebra.ml give the statement about modules). For a prime  *)
(* q dividing n exactly once and an Atkin-Lehner matrix g for q, U_q f +     *)
(* q^(k-1) c'(g$1$1) (f | g) is a form of level n DIV q                      *)
(* (HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_CUSP_FORMS_CHARACTER of                *)
(* Modular/oldforms.ml); since the slash by g maps the new subspace to       *)
(* itself (its adjoint is the slash by the adjugate of g, which maps the old *)
(* subspace to itself), this form is old and new for a newform f, hence 0,   *)
(* and applying the slash by g once more gives a(q)^2.                       *)
(* ========================================================================= *)

needs "Modular/oldforms.ml";;
needs "Modular/hecke_level_adjoint.ml";;
needs "Library/prime_lemmas.ml";;
needs "Multivariate/transcendentals_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The newforms of weight k and level n: the normalized common               *)
(* eigenfunctions of all Hecke operators and diamond operators of level n in *)
(* the new subspace.                                                         *)
(* ------------------------------------------------------------------------- *)

let hecke_newforms = new_definition
 `hecke_newforms (k:int) n =
        {f | f IN cusp_newforms k n /\
             qcoefficient (&1) f 1 = Cx(&1) /\
             (!m. ~(m = 0)
                  ==> ?a. !z. z IN upper_halfplane
                              ==> hecke_operator_level n m k f z =
                                  a * f z) /\
             (!d. ?b. !z. z IN upper_halfplane
                          ==> diamond_operator n k d f z = b * f z)}`;;

(* ------------------------------------------------------------------------- *)
(* The new subspace cusp_newforms k n of Modular/oldforms.ml: the cusp forms *)
(* for Gamma_1(n) that are orthogonal to the old subspace. It is closed      *)
(* under linear combinations and under changes off the upper half-plane.     *)
(* ------------------------------------------------------------------------- *)

let IN_CUSP_NEWFORMS = prove
 (`!k n f.
        f IN cusp_newforms k n <=>
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        !g. g IN cusp_oldforms k n
            ==> petersson_product_on (congruence_subgroup_1 n) k f g =
                Cx(&0)`,
  REWRITE_TAC[cusp_newforms; IN_ELIM_THM]);;

let CUSP_NEWFORMS_SUBSET_CUSP_FORMS = prove
 (`!k n. cusp_newforms k n SUBSET cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[SUBSET; IN_CUSP_NEWFORMS]);;

let CUSP_NEWFORMS_IMP_CUSP_FORMS = prove
 (`!k n f. f IN cusp_newforms k n
           ==> f IN cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_CUSP_NEWFORMS]);;

let CUSP_NEWFORMS_IMP_MODULAR_FORMS = prove
 (`!k n f. f IN cusp_newforms k n
           ==> f IN modular_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_CUSP_NEWFORMS; CUSP_FORMS_IMP_MODULAR_FORMS]);;

let CUSP_NEWFORMS_0 = prove
 (`!k n. (\z. Cx(&0)) IN cusp_newforms k n`,
  REWRITE_TAC[IN_CUSP_NEWFORMS; CUSP_FORMS_0; PETERSSON_PRODUCT_ON_LZERO]);;

let CUSP_NEWFORMS_EQ = prove
 (`!k n f f'.
        f IN cusp_newforms k n /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN cusp_newforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson_product_on (congruence_subgroup_1 n) k f g` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]]);;

let CUSP_NEWFORMS_ADD = prove
 (`!k n f1 f2.
        ~(n = 0) /\ f1 IN cusp_newforms k n /\ f2 IN cusp_newforms k n
        ==> (\z. f1 z + f2 z) IN cusp_newforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORMS_ADD] THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_OLDFORMS_IMP_CUSP_FORMS) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LADD o
    lhand o snd) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_ADD_LID]);;

let CUSP_NEWFORMS_CMUL = prove
 (`!k n c f.
        ~(n = 0) /\ f IN cusp_newforms k n
        ==> (\z. c * f z) IN cusp_newforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORMS_CMUL] THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_OLDFORMS_IMP_CUSP_FORMS) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
    lhand o snd) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]);;

let CUSP_NEWFORMS_NEG = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_newforms k n
        ==> (\z. --(f z)) IN cusp_newforms k n`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `--z = --Cx(&1) * z`] THEN
  MATCH_MP_TAC CUSP_NEWFORMS_CMUL THEN ASM_REWRITE_TAC[]);;

let CUSP_NEWFORMS_SUB = prove
 (`!k n f1 f2.
        ~(n = 0) /\ f1 IN cusp_newforms k n /\ f2 IN cusp_newforms k n
        ==> (\z. f1 z - f2 z) IN cusp_newforms k n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MATCH_MP_TAC CUSP_NEWFORMS_ADD THEN
  ASM_SIMP_TAC[CUSP_NEWFORMS_NEG]);;

let CUSP_NEWFORMS_VSUM = prove
 (`!k n (f:A->complex->complex) s.
        ~(n = 0) /\ FINITE s /\ (!i. i IN s ==> f i IN cusp_newforms k n)
        ==> (\z. vsum s (\i. f i z)) IN cusp_newforms k n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; CUSP_NEWFORMS_0] THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_ADD THEN
  ASM_SIMP_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* It is enough to be orthogonal to the generators of the old subspace: the  *)
(* cusp forms u for Gamma_1(n DIV p) and their dilations u(p z), for the     *)
(* primes p dividing n.                                                      *)
(* ------------------------------------------------------------------------- *)

let IN_CUSP_NEWFORMS_GENERATORS = prove
 (`!k n f.
        ~(n = 0)
        ==> (f IN cusp_newforms k n <=>
             f IN cusp_forms k (congruence_subgroup_1 n) /\
             !p u. prime p /\ p divides n /\
                   u IN cusp_forms k (congruence_subgroup_1 (n DIV p))
                   ==> petersson_product_on (congruence_subgroup_1 n) k
                         f u = Cx(&0) /\
                       petersson_product_on (congruence_subgroup_1 n) k
                         f (\z. u(Cx(&p) * z)) = Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN
  ASM_CASES_TAC `f IN cusp_forms k (congruence_subgroup_1 n)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `u:complex->complex`] THEN STRIP_TAC THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [MP_TAC(SPECL [`k:int`; `n:num`; `p:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `g:complex->complex` THEN REWRITE_TAC[IN_CUSP_OLDFORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:num->complex->complex`; `v:num->complex->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN {p | prime p /\ p divides n}
        ==> (u:num->complex->complex) p IN
            cusp_forms k (congruence_subgroup_1 n) /\
            (\z. (v:num->complex->complex) p (Cx(&p) * z)) IN
            cusp_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_IMP_CUSP_FORMS THENL
     [MP_TAC(SPECL [`k:int`; `n:num`; `p:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CUSP_OLDFORMS_DILATION_PRIME THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k f
     (\z. vsum {p | prime p /\ p divides n}
               (\p. (u:num->complex->complex) p z +
                    (v:num->complex->complex) p (Cx(&p) * z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
    `\p z. (u:num->complex->complex) p z + v p (Cx(&p) * z)`;
    `{p | prime p /\ p divides n}`] PETERSSON_PRODUCT_ON_RVSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRIME_FACTORS; CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_FORMS_ADD THEN ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:num->complex->complex) p IN
    cusp_forms k (congruence_subgroup_1 n) /\
    (\z. (v:num->complex->complex) p (Cx(&p) * z)) IN
    cusp_forms k (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
    `(u:num->complex->complex) p`;
    `\z. (v:num->complex->complex) p (Cx(&p) * z)`]
   PETERSSON_PRODUCT_ON_RADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]; DISCH_THEN SUBST1_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `prime p /\ p divides n /\
    (u:num->complex->complex) p IN
    cusp_forms k (congruence_subgroup_1 (n DIV p)) /\
    (v:num->complex->complex) p IN
    cusp_forms k (congruence_subgroup_1 (n DIV p))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* The orthogonal decomposition: a form that is both old and new vanishes on *)
(* the upper half-plane, and every cusp form for Gamma_1(n) is there the sum *)
(* of an old form and a new form, in exactly one way. For n = 1 the old      *)
(* subspace is trivial and all cusp forms are new.                           *)
(* ------------------------------------------------------------------------- *)

let CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS = prove
 (`!k n f g.
        ~(n = 0) /\ f IN cusp_newforms k n /\ g IN cusp_oldforms k n
        ==> petersson_product_on (congruence_subgroup_1 n) k f g = Cx(&0) /\
            petersson_product_on (congruence_subgroup_1 n) k g f = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_OLDFORMS_IMP_CUSP_FORMS) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
    `g:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_FORMS_IMP_MODULAR_FORMS; CNJ_CX]);;

let CUSP_OLDFORMS_INTER_CUSP_NEWFORMS = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_oldforms k n /\ f IN cusp_newforms k n
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`]
    PETERSSON_PRODUCT_ON_EQ_0) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_NEWFORMS_IMP_CUSP_FORMS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_MESON_TAC[CUSP_NEWFORMS_ORTHOGONAL_CUSP_OLDFORMS]);;

let CUSP_FORMS_OLDFORMS_NEWFORMS_DECOMPOSITION = prove
 (`!k n f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> ?g h. g IN cusp_oldforms k n /\ h IN cusp_newforms k n /\
                  !z. z IN upper_halfplane ==> f z = g z + h z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS; GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC CUSP_FORMS_ORTHOGONAL_DECOMPOSITION THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_OLDFORMS_SUBSET_CUSP_FORMS; CUSP_OLDFORMS_0] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_ADD THEN
  ASM_SIMP_TAC[CUSP_OLDFORMS_CMUL]);;

let CUSP_FORMS_OLDFORMS_NEWFORMS_DECOMPOSITION_UNIQUE = prove
 (`!k n g g' h h'.
        ~(n = 0) /\
        g IN cusp_oldforms k n /\ g' IN cusp_oldforms k n /\
        h IN cusp_newforms k n /\ h' IN cusp_newforms k n /\
        (!z. z IN upper_halfplane ==> g z + h z = g' z + h' z)
        ==> (!z. z IN upper_halfplane ==> g z = g' z) /\
            (!z. z IN upper_halfplane ==> h z = h' z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_ORTHOGONAL_DECOMPOSITION_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`congruence_subgroup_1 n`; `k:int`; `cusp_oldforms k n`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CUSP_OLDFORMS_SUBSET_CUSP_FORMS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_OLDFORMS_ADD THEN
  ASM_SIMP_TAC[CUSP_OLDFORMS_CMUL]);;

let CUSP_NEWFORMS_LEVEL_ONE = prove
 (`!k. cusp_newforms k 1 = cusp_forms k (group_carrier modular_group)`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_CUSP_NEWFORMS; CUSP_OLDFORMS_LEVEL_ONE;
              CUSP_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE] THEN
  X_GEN_TAC `f:complex->complex` THEN
  MATCH_MP_TAC(TAUT `q ==> (p /\ q <=> p)`) THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 1) k f (\z. Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    REWRITE_TAC[PETERSSON_PRODUCT_ON_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Stability of the new subspace: it is mapped to itself by the diamond      *)
(* operators, by the Fricke involution and by all T_m, m > 0, since their    *)
(* adjoints map the old subspace to itself.                                  *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_CUSP_NEWFORMS = prove
 (`!n k d f.
        ~(n = 0) /\ f IN cusp_newforms k n
        ==> diamond_operator n k d f IN cusp_newforms k n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THENL
   [ALL_TAC; ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; CUSP_NEWFORMS_0]] THEN
  REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS] THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_OLDFORMS_IMP_CUSP_FORMS) THEN
  MP_TAC(SPECL [`d:num`; `1`; `n:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `e:num`; `f:complex->complex`;
    `g:complex->complex`] DIAMOND_OPERATOR_ADJOINT) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_CUSP_OLDFORMS THEN ASM_REWRITE_TAC[]);;

let FRICKE_INVOLUTION_CUSP_NEWFORMS = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_newforms k n
        ==> fricke_involution n k f IN cusp_newforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_CUSP_FORMS_1] THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_OLDFORMS_IMP_CUSP_FORMS) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
   FRICKE_INVOLUTION_ADJOINT) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_OLDFORMS THEN ASM_REWRITE_TAC[]);;

let HECKE_OPERATOR_LEVEL_CUSP_NEWFORMS = prove
 (`!n m k f.
        ~(n = 0) /\ ~(m = 0) /\ f IN cusp_newforms k n
        ==> hecke_operator_level n m k f IN cusp_newforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS] THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_OLDFORMS_IMP_CUSP_FORMS) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
   HECKE_OPERATOR_LEVEL_ADJOINT_FRICKE) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_OLDFORMS THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_OLDFORMS_GEN THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_OLDFORMS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The first coefficient. If f in the new subspace is a common eigenfunction *)
(* of the T_m and <d> with m and d coprime to n and a_1(f) = 0, then all     *)
(* a_m(f) with m coprime to n vanish, so f is old by the main lemma, with    *)
(* the character given by the eigenvalues of the diamond operators; being    *)
(* old and new, f vanishes on the upper half-plane.                          *)
(* ------------------------------------------------------------------------- *)

let CUSP_NEWFORMS_EIGENFUNCTION_EQ_0 = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_newforms k n /\
        (!m. ~(m = 0) /\ coprime(m,n)
             ==> ?a. !z. z IN upper_halfplane
                         ==> hecke_operator_level n m k f z = a * f z) /\
        (!d. coprime(d,n)
             ==> ?b. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = b * f z) /\
        qcoefficient (&1) f 1 = Cx(&0)
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 (LABEL_TAC "D")
     ASSUME_TAC)))) THEN
  ASM_CASES_TAC
   `!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_NEWFORMS_IMP_CUSP_FORMS) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0))` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC CUSP_OLDFORMS_INTER_CUSP_NEWFORMS THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAIN_LEMMA_CHARACTER_CUSP_OLDFORMS THEN
  EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  USE_THEN "T" (MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `a:complex`]
   HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; COMPLEX_MUL_RZERO]);;

let CUSP_NEWFORMS_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_newforms k n /\
        (!m. ~(m = 0) /\ coprime(m,n)
             ==> ?a. !z. z IN upper_halfplane
                         ==> hecke_operator_level n m k f z = a * f z) /\
        (!d. coprime(d,n)
             ==> ?b. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = b * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> ~(qcoefficient (&1) f 1 = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CUSP_NEWFORMS_EIGENFUNCTION_EQ_0 THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `k:int`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hence a common eigenfunction f of the operators coprime to n in the new   *)
(* subspace is an eigenfunction of all T_m, m > 0: a_1(f) T_m f - a_m(f) f   *)
(* is new, a common eigenfunction with the same eigenvalues (the operators   *)
(* commute) and has first coefficient 0. If f is not 0 on the upper          *)
(* half-plane, f / a_1(f) is a newform.                                      *)
(* ------------------------------------------------------------------------- *)

let CUSP_NEWFORMS_EIGENFUNCTION_HECKE_OPERATOR_LEVEL = prove
 (`!n m k f.
        ~(n = 0) /\ ~(m = 0) /\ f IN cusp_newforms k n /\
        (!m. ~(m = 0) /\ coprime(m,n)
             ==> ?a. !z. z IN upper_halfplane
                         ==> hecke_operator_level n m k f z = a * f z) /\
        (!d. coprime(d,n)
             ==> ?b. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = b * f z)
        ==> !z. z IN upper_halfplane
                ==> qcoefficient (&1) f 1 * hecke_operator_level n m k f z =
                    qcoefficient (&1) f m * f z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "T")
     (LABEL_TAC "D"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_NEWFORMS_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
          ==> modular_slash k g f w = f w`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  ABBREV_TAC `a1 = qcoefficient (&1) f 1` THEN
  ABBREV_TAC `am = qcoefficient (&1) f m` THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `\z. a1 * hecke_operator_level n m k f z - am * f z`]
   CUSP_NEWFORMS_EIGENFUNCTION_EQ_0) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `hecke_operator_level n m k f IN cusp_newforms k n /\
    hecke_operator_level n m k f IN
    modular_forms k (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_NEWFORMS;
                 HECKE_OPERATOR_LEVEL_MODULAR_FORMS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_NEWFORMS_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_CMUL THEN
    ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "T" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_SUB; HECKE_OPERATOR_LEVEL_CMUL] THEN
    REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `hecke_operator_level n l k (hecke_operator_level n m k f) z =
      a * hecke_operator_level n m k f z`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `hecke_operator_level n m k (hecke_operator_level n l k f) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_COMMUTE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `hecke_operator_level n m k (\w. a * f w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL]];
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "D" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[DIAMOND_OPERATOR_SUB; DIAMOND_OPERATOR_CMUL] THEN
    REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `diamond_operator n k d (hecke_operator_level n m k f) z =
      b * hecke_operator_level n m k f z`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `hecke_operator_level n m k (diamond_operator n k d f) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `hecke_operator_level n m k (\w. b * f w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL]];
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
    MP_TAC(ISPECL [`k:int`; `congruence_subgroup_1 n`]
      QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    MP_TAC(ISPECL [`k:int`; `congruence_subgroup_1 n`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_FORMS_CMUL; QCOEFFICIENT_HECKE_OPERATOR_LEVEL_AT_1;
                 ETA_AX] THEN
    CONV_TAC COMPLEX_RING]);;

let HECKE_NEWFORMS_NORMALIZE = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_newforms k n /\
        (!m. ~(m = 0) /\ coprime(m,n)
             ==> ?a. !z. z IN upper_halfplane
                         ==> hecke_operator_level n m k f z = a * f z) /\
        (!d. coprime(d,n)
             ==> ?b. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = b * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> (\z. f z / qcoefficient (&1) f 1) IN hecke_newforms k n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    CUSP_NEWFORMS_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 (LABEL_TAC "D")
     ASSUME_TAC))) o check (is_conj o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_NEWFORMS_IMP_MODULAR_FORMS) THEN
  ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `a / b:complex = inv b * a`] THEN
  REWRITE_TAC[hecke_newforms; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CUSP_NEWFORMS_CMUL] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:int`; `congruence_subgroup_1 n`;
                   `inv(qcoefficient (&1) f 1)`;
                   `f:complex->complex`; `1`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_MUL_LINV];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    EXISTS_TAC `qcoefficient (&1) f m / qcoefficient (&1) f 1` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL] THEN
    MP_TAC(SPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`]
      CUSP_NEWFORMS_EIGENFUNCTION_HECKE_OPERATOR_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(qcoefficient (&1) f 1 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `d:num` THEN REWRITE_TAC[DIAMOND_OPERATOR_CMUL] THEN
    ASM_CASES_TAC `coprime(d:num,n)` THENL
     [USE_THEN "D" (MP_TAC o SPEC `d:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:complex` THEN
      DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      EXISTS_TAC `Cx(&0)` THEN
      ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; COMPLEX_MUL_RZERO;
                   COMPLEX_MUL_LZERO]]]);;

let CUSP_NEWFORMS_EIGENFUNCTION_MULTIPLE = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_newforms k n /\
        (!m. ~(m = 0) /\ coprime(m,n)
             ==> ?a. !z. z IN upper_halfplane
                         ==> hecke_operator_level n m k f z = a * f z) /\
        (!d. coprime(d,n)
             ==> ?b. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = b * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> ?g. g IN hecke_newforms k n /\
                !z. z IN upper_halfplane
                    ==> f z = qcoefficient (&1) f 1 * g z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `\z. (f:complex->complex) z / qcoefficient (&1) f 1` THEN
  ASM_SIMP_TAC[HECKE_NEWFORMS_NORMALIZE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    CUSP_NEWFORMS_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Newforms. For f in hecke_newforms k n the eigenvalue of T_m is the        *)
(* coefficient a_m(f); the set is closed under changes off the upper         *)
(* half-plane, and its elements do not vanish there.                         *)
(* ------------------------------------------------------------------------- *)

let IN_HECKE_NEWFORMS = prove
 (`!k n f.
        f IN hecke_newforms k n <=>
        f IN cusp_newforms k n /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z =
                   qcoefficient (&1) f m * f z) /\
        (!d. ?b. !z. z IN upper_halfplane
                     ==> diamond_operator n k d f z = b * f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_newforms; IN_ELIM_THM] THEN
  ASM_CASES_TAC `f IN cusp_newforms k n` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `qcoefficient (&1) f 1 = Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p <=> p') ==> (p /\ q <=> p' /\ q)`) THEN
  EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `a:complex`]
   HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[CUSP_NEWFORMS_IMP_MODULAR_FORMS; COMPLEX_MUL_RID]);;

let HECKE_NEWFORMS_IMP_CUSP_NEWFORMS = prove
 (`!k n f. f IN hecke_newforms k n ==> f IN cusp_newforms k n`,
  SIMP_TAC[IN_HECKE_NEWFORMS]);;

let HECKE_NEWFORMS_IMP_CUSP_FORMS = prove
 (`!k n f. f IN hecke_newforms k n
           ==> f IN cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_HECKE_NEWFORMS; CUSP_NEWFORMS_IMP_CUSP_FORMS]);;

let HECKE_NEWFORMS_IMP_MODULAR_FORMS = prove
 (`!k n f. f IN hecke_newforms k n
           ==> f IN modular_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_HECKE_NEWFORMS; CUSP_NEWFORMS_IMP_MODULAR_FORMS]);;

let HECKE_NEWFORMS_QCOEFFICIENT_1 = prove
 (`!k n f. f IN hecke_newforms k n ==> qcoefficient (&1) f 1 = Cx(&1)`,
  SIMP_TAC[IN_HECKE_NEWFORMS]);;

let HECKE_NEWFORMS_QCOEFFICIENT_0 = prove
 (`!k n f. f IN hecke_newforms k n ==> qcoefficient (&1) f 0 = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
  ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
               HECKE_NEWFORMS_IMP_CUSP_FORMS]);;

let HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS = prove
 (`!n m k f z.
        f IN hecke_newforms k n /\ ~(m = 0) /\ z IN upper_halfplane
        ==> hecke_operator_level n m k f z = qcoefficient (&1) f m * f z`,
  SIMP_TAC[IN_HECKE_NEWFORMS]);;

let HECKE_NEWFORMS_EQ = prove
 (`!k n f f'.
        f IN hecke_newforms k n /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN hecke_newforms k n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_newforms; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) f' = qcoefficient (&1) f` SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_NEWFORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (is_imp o snd o
      dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:complex` THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `hecke_operator_level n m k f z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `d:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check (is_exists o snd o
      dest_forall o concl)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:complex` THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `diamond_operator n k d f z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let RESTRICTION_IN_HECKE_NEWFORMS = prove
 (`!k n f. RESTRICTION upper_halfplane f IN hecke_newforms k n <=>
           f IN hecke_newforms k n`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HECKE_NEWFORMS_EQ THENL
   [EXISTS_TAC `RESTRICTION upper_halfplane (f:complex->complex)`;
    EXISTS_TAC `f:complex->complex`] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let HECKE_NEWFORMS_NONZERO = prove
 (`!k n f. f IN hecke_newforms k n
           ==> ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HECKE_NEWFORMS_QCOEFFICIENT_1) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f = qcoefficient (&1) (\z:complex. Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; ARITH_EQ; CX_INJ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A newform has a Dirichlet character mod n, and its coefficients satisfy   *)
(* the Hecke relations: they are multiplicative, with the recursion at the   *)
(* powers of a prime p and the product formula, which for a prime p reads    *)
(* a(p l) = a(p) a(l) - c(p) p^(k-1) a(l / p), the last term only if p       *)
(* divides l, and for p dividing n reduces to a(p l) = a(p) a(l); and        *)
(* cnj(a(m)) = cnj(c m) a(m) for m coprime to n.                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_CHARACTER = prove
 (`!n k f.
        ~(n = 0) /\ f IN hecke_newforms k n
        ==> ?c. dirichlet_character n c /\ f IN cusp_forms_character k n c`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER_CUSP_FORMS THEN
  ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS; HECKE_NEWFORMS_NONZERO] THEN
  ASM_SMT_TAC[IN_HECKE_NEWFORMS]);;

let HECKE_NEWFORMS_CHARACTER_UNIQUE = prove
 (`!n k f.
        ~(n = 0) /\ f IN hecke_newforms k n
        ==> ?!c. dirichlet_character n c /\
                 f IN cusp_forms_character k n c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EXISTS_UNIQUE_THM; HECKE_NEWFORMS_CHARACTER] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `c':num->complex`] THEN
  STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_CHARACTER_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n:num`; `f:complex->complex`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  ASM_MESON_TAC[HECKE_NEWFORMS_NONZERO]);;

let HECKE_NEWFORMS_QCOEFFICIENT_MUL = prove
 (`!n k f m m'.
        ~(n = 0) /\ f IN hecke_newforms k n /\ coprime(m,m')
        ==> qcoefficient (&1) f (m * m') =
            qcoefficient (&1) f m * qcoefficient (&1) f m'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    HECKE_NEWFORMS_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `qcoefficient (&1) f`] HECKE_EIGENFORM_LEVEL_QCOEFFICIENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
    ASM_SMT_TAC[IN_HECKE_NEWFORMS];
    ASM_SIMP_TAC[]]);;

let HECKE_NEWFORMS_QCOEFFICIENT_PRIME_POWER = prove
 (`!n k c f p r.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c /\
        prime p
        ==> qcoefficient (&1) f (p EXP (r + 2)) =
            qcoefficient (&1) f p * qcoefficient (&1) f (p EXP (r + 1)) -
            c p * complex_zpow (Cx(&p)) (k - &1) *
            qcoefficient (&1) f (p EXP r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `qcoefficient (&1) f`] HECKE_EIGENFORM_LEVEL_QCOEFFICIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_HECKE_NEWFORMS];
    ASM_SIMP_TAC[]]);;

let HECKE_NEWFORMS_QCOEFFICIENT_PRODUCT = prove
 (`!n k c f m m'.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c /\
        ~(m = 0)
        ==> qcoefficient (&1) f m * qcoefficient (&1) f m' =
            vsum {d | d divides m /\ d divides m'}
                 (\d. c d * complex_zpow (Cx(&d)) (k - &1) *
                      qcoefficient (&1) f ((m DIV d) * (m' DIV d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `qcoefficient (&1) f`] HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_HECKE_NEWFORMS];
    ASM_SIMP_TAC[]]);;

let HECKE_NEWFORMS_QCOEFFICIENT_PRIME_MUL = prove
 (`!n k c f p l.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c /\
        prime p
        ==> qcoefficient (&1) f (p * l) =
            qcoefficient (&1) f p * qcoefficient (&1) f l -
            (if p divides l
             then c p * complex_zpow (Cx(&p)) (k - &1) *
                  qcoefficient (&1) f (l DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`; `p:num`;
    `l:num`] HECKE_NEWFORMS_QCOEFFICIENT_PRODUCT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{d | d divides p /\ d divides l} =
    if p divides l then {1,p} else {1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[prime; DIVIDES_1; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `c:num->complex`] DIRICHLET_CHARACTER_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[DIV_1; DIV_REFL; COMPLEX_ZPOW_ONE] THEN
  REWRITE_TAC[MULT_CLAUSES; COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING);;

let HECKE_NEWFORMS_QCOEFFICIENT_PRIME_DIVIDES = prove
 (`!n k f p.
        f IN hecke_newforms k n /\ prime p /\ p divides n
        ==> (!l. qcoefficient (&1) f (p * l) =
                 qcoefficient (&1) f p * qcoefficient (&1) f l) /\
            (!r. qcoefficient (&1) f (p EXP r) =
                 qcoefficient (&1) f p pow r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `p:num`; `k:int`; `f:complex->complex`;
    `qcoefficient (&1) f p`]
   HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_PRIME_DIVIDES) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_MODULAR_FORMS;
               HECKE_NEWFORMS_QCOEFFICIENT_1] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS THEN
  ASM_MESON_TAC[PRIME_0]);;

let HECKE_NEWFORMS_QCOEFFICIENT_CNJ = prove
 (`!n k c f m.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c /\
        coprime(m,n)
        ==> cnj(qcoefficient (&1) f m) = cnj(c m) * qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_SMT_TAC[HECKE_NEWFORMS_QCOEFFICIENT_0; CNJ_CX;
                  COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `qcoefficient (&1) f`; `m:num`]
   HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_CNJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
    ASM_SMT_TAC[IN_HECKE_NEWFORMS; HECKE_NEWFORMS_IMP_CUSP_FORMS];
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CNJ]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplicity one in the new subspace. The character of a newform is       *)
(* determined by the coefficients of index coprime to n (at the primes p not *)
(* dividing n by a(p^2) = a(p)^2 - c(p) p^(k-1)), so two newforms with the   *)
(* same such coefficients agree: their difference is a common eigenfunction  *)
(* with first coefficient 0. A common eigenfunction of the operators coprime *)
(* to n in the new subspace is a multiple of a newform, and the common       *)
(* eigenspaces have dimension one.                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_CHARACTER_EQ = prove
 (`!n k c c' f g.
        ~(n = 0) /\ dirichlet_character n c /\ dirichlet_character n c' /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c /\
        g IN hecke_newforms k n /\ g IN modular_forms_character k n c' /\
        (!m. ~(m = 0) /\ coprime(m,n)
             ==> qcoefficient (&1) f m = qcoefficient (&1) g m)
        ==> c = c'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ coprime(p,n) ==> (c:num->complex) p = c' p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`; `p:num`;
      `0`] HECKE_NEWFORMS_QCOEFFICIENT_PRIME_POWER) THEN
    MP_TAC(SPECL
     [`n:num`; `k:int`; `c':num->complex`; `g:complex->complex`; `p:num`;
      `0`] HECKE_NEWFORMS_QCOEFFICIENT_PRIME_POWER) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; EXP; EXP_1] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) f (p EXP 2) = qcoefficient (&1) g (p EXP 2) /\
      qcoefficient (&1) f p = qcoefficient (&1) g p /\
      qcoefficient (&1) f 1 = Cx(&1) /\ qcoefficient (&1) g 1 = Cx(&1) /\
      ~(complex_zpow (Cx(&p)) (k - &1) = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[HECKE_NEWFORMS_QCOEFFICIENT_1] THEN
      SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[EXP_EQ_0; COPRIME_LEXP];
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `~(complex_zpow (Cx(&p)) (k - &1) = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `d:num` THEN
  ASM_CASES_TAC `coprime(d:num,n)` THENL
   [ALL_TAC; ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`d:num`,`d:num`) THEN
  MATCH_MP_TAC PRIME_FACTOR_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[DIRICHLET_CHARACTER_CONG; DIRICHLET_CHARACTER_EQ_1;
                  CONG_MOD_1];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1];
    MAP_EVERY X_GEN_TAC [`p:num`; `d:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[COPRIME_LMUL] THEN STRIP_TAC THEN
    ASM_SMT_TAC[DIRICHLET_CHARACTER_MUL]]);;

let HECKE_NEWFORMS_MULTIPLICITY_ONE = prove
 (`!n k f g.
        ~(n = 0) /\ f IN hecke_newforms k n /\ g IN hecke_newforms k n /\
        (!m. ~(m = 0) /\ coprime(m,n)
             ==> qcoefficient (&1) f m = qcoefficient (&1) g m)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    HECKE_NEWFORMS_CHARACTER) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    HECKE_NEWFORMS_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c':num->complex = c` SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_NEWFORMS_CHARACTER_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `k:int`; `f:complex->complex`; `g:complex->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `\z. (f:complex->complex) z - g z`]
   CUSP_NEWFORMS_EIGENFUNCTION_EQ_0) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CUSP_NEWFORMS_SUB; HECKE_NEWFORMS_IMP_CUSP_NEWFORMS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    EXISTS_TAC `qcoefficient (&1) g m` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_SUB;
                 HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS] THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN EXISTS_TAC `(c:num->complex) d` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[DIAMOND_OPERATOR_SUB] THEN
    MP_TAC(SPECL [`k:int`; `n:num`; `c:num->complex`; `d:num`]
      DIAMOND_OPERATOR_CHARACTER) THEN
    ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
    DISCH_THEN(K ALL_TAC) THEN CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`;
      `g:complex->complex`; `1`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 HECKE_NEWFORMS_IMP_MODULAR_FORMS;
                 HECKE_NEWFORMS_QCOEFFICIENT_1; COMPLEX_SUB_REFL]]);;

let CUSP_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE = prove
 (`!n k f g lam.
        ~(n = 0) /\ f IN cusp_newforms k n /\ g IN cusp_newforms k n /\
        (!m z. ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z) /\
        (!m z. ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k g z = lam m * g z) /\
        (!d. coprime(d,n)
             ==> ?b. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = b * f z) /\
        (!d. coprime(d,n)
             ==> ?b. !z. z IN upper_halfplane
                         ==> diamond_operator n k d g z = b * g z) /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0))
        ==> ?a. !z. z IN upper_halfplane ==> f z = a * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `!z. z IN upper_halfplane ==> f z = Cx(&0)` THENL
   [EXISTS_TAC `Cx(&0)` THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  EXISTS_TAC `qcoefficient (&1) f 1 / qcoefficient (&1) g 1` THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    CUSP_NEWFORMS_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    CUSP_NEWFORMS_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    HECKE_NEWFORMS_NORMALIZE) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    HECKE_NEWFORMS_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC]) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `\z. (f:complex->complex) z / qcoefficient (&1) f 1`;
    `\z. (g:complex->complex) z / qcoefficient (&1) g 1`]
   HECKE_NEWFORMS_MULTIPLICITY_ONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `a / b:complex = inv b * a`] THEN
    MP_TAC(ISPECL [`k:int`; `congruence_subgroup_1 n`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CUSP_NEWFORMS_IMP_MODULAR_FORMS] THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `k:int`; `f:complex->complex`;
      `(lam:num->complex) m`] HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `k:int`; `g:complex->complex`;
      `(lam:num->complex) m`] HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    ASM_SIMP_TAC[CUSP_NEWFORMS_IMP_MODULAR_FORMS] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MAP_EVERY UNDISCH_TAC
     [`~(qcoefficient (&1) f 1 = Cx(&0))`;
      `~(qcoefficient (&1) g 1 = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(qcoefficient (&1) f 1 = Cx(&0))`;
      `~(qcoefficient (&1) g 1 = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Newforms that differ on the upper half-plane are orthogonal: they differ  *)
(* in a coefficient of index m coprime to n, an eigenvalue of T_m.           *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_HECKE_NEWFORMS = prove
 (`!n k f g.
        ~(n = 0) /\ f IN hecke_newforms k n /\ g IN hecke_newforms k n /\
        ~(!z. z IN upper_halfplane ==> f z = g z)
        ==> petersson_product_on (congruence_subgroup_1 n) k f g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
   HECKE_NEWFORMS_MULTIPLICITY_ONE) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `m:num` (CONJUNCT2(CONJUNCT2(CONJUNCT2
   (GEN_REWRITE_RULE I [IN_HECKE_NEWFORMS]
     (ASSUME `g IN hecke_newforms k n`)))))) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:complex`) THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EIGENFUNCTIONS_ORTHOGONAL THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `qcoefficient (&1) f m`; `qcoefficient (&1) g m`;
    `b:complex`] THEN
  ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS;
               HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS]);;

(* ------------------------------------------------------------------------- *)
(* The old and the new subspace as submodules of the module of the cusp      *)
(* forms for Gamma_1(n) of Modular/modular_spaces.ml.                        *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_CUSP_NEWFORMS = prove
 (`!k n. ~(n = 0)
         ==> submodule complex_ring
               (cusp_forms_module k (congruence_subgroup_1 n))
               {RESTRICTION upper_halfplane f | f IN cusp_newforms k n}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cusp_forms_module] THEN
  SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_PRODUCT_MODULE;
           MODULE_RING_MODULE; SUBMODULE_CUSP_FORMS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUBMODULE_OF_SUBGROUP_GENERATED o
    snd) THEN
  REWRITE_TAC[PAIR; SUBMODULE_CUSP_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_PRODUCT_MODULE_RESTRICTIONS THEN
    REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; IN_UNIV; CUSP_NEWFORMS_0] THEN
    ASM_SIMP_TAC[CUSP_NEWFORMS_ADD; CUSP_NEWFORMS_CMUL];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_MESON_TAC[CUSP_NEWFORMS_IMP_CUSP_FORMS]]);;

let IN_RESTRICTION_CUSP_NEWFORMS = prove
 (`!k n x. x IN {RESTRICTION upper_halfplane f | f IN cusp_newforms k n} <=>
           x IN cusp_newforms k n /\ x IN EXTENSIONAL upper_halfplane`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC CUSP_NEWFORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[RESTRICTION];
    STRIP_TAC THEN EXISTS_TAC `x:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

(* ------------------------------------------------------------------------- *)
(* The module of the cusp forms for Gamma_1(n) is the direct sum of the old  *)
(* and the new subspace.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_CUSP_OLDFORMS_NEWFORMS = prove
 (`!k n. ~(n = 0)
         ==> module_isomorphism complex_ring
              (prod_module
                (subgroup_generated
                  (FST(cusp_forms_module k (congruence_subgroup_1 n)))
                  {RESTRICTION upper_halfplane f | f IN cusp_oldforms k n},
                 SND(cusp_forms_module k (congruence_subgroup_1 n)))
                (subgroup_generated
                  (FST(cusp_forms_module k (congruence_subgroup_1 n)))
                  {RESTRICTION upper_halfplane f | f IN cusp_newforms k n},
                 SND(cusp_forms_module k (congruence_subgroup_1 n))),
               cusp_forms_module k (congruence_subgroup_1 n))
              (\(g,h). RESTRICTION upper_halfplane (\z. g z + h z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
    `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
    `{RESTRICTION upper_halfplane f | f IN cusp_oldforms k n}`;
    `{RESTRICTION upper_halfplane f | f IN cusp_newforms k n}`]
   MODULE_ISOMORPHISM_INTERNAL_DIRECT_SUM) THEN
  ASM_SIMP_TAC[PAIR; MODULE_CUSP_FORMS_MODULE; SUBMODULE_CUSP_OLDFORMS;
               SUBMODULE_CUSP_NEWFORMS] THEN
  REWRITE_TAC[CUSP_FORMS_MODULE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING;
                  IN_RESTRICTION_CUSP_OLDFORMS;
                  IN_RESTRICTION_CUSP_NEWFORMS] THEN
      X_GEN_TAC `x:complex->complex` THEN EQ_TAC THENL
       [STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        SIMP_TAC[RESTRICTION] THEN
        MATCH_MP_TAC CUSP_OLDFORMS_INTER_CUSP_NEWFORMS THEN
        MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
         [MATCH_MP_TAC CUSP_OLDFORMS_EQ;
          MATCH_MP_TAC CUSP_NEWFORMS_EQ] THEN
        EXISTS_TAC `\z:complex. Cx(&0)` THEN
        SIMP_TAC[RESTRICTION; CUSP_OLDFORMS_0; CUSP_NEWFORMS_0]];
      REWRITE_TAC[group_setmul; CUSP_FORMS_MODULE] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:complex->complex` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `g1:complex->complex`
         (X_CHOOSE_THEN `h1:complex->complex` (CONJUNCTS_THEN2
           (CONJUNCTS_THEN2
             (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)
             (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC))
           SUBST1_TAC))) THEN
        EXISTS_TAC `\z. (g:complex->complex) z + h z` THEN
        ASM_SIMP_TAC[CUSP_FORMS_ADD; CUSP_OLDFORMS_IMP_CUSP_FORMS;
                     CUSP_NEWFORMS_IMP_CUSP_FORMS] THEN
        SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
        DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
          CUSP_FORMS_OLDFORMS_NEWFORMS_DECOMPOSITION) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
         (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC
         [`RESTRICTION upper_halfplane (g:complex->complex)`;
          `RESTRICTION upper_halfplane (h:complex->complex)`] THEN
        ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `g:complex->complex`;
          EXISTS_TAC `h:complex->complex`] THEN
        ASM_REWRITE_TAC[]]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The basis of newforms. By the spectral theorem of                         *)
(* Modular/hecke_level_adjoint.ml the new subspace, which the operators      *)
(* coprime to n map to itself, has a finite orthogonal basis b of common     *)
(* eigenfunctions of these operators, and each of them is a multiple of a    *)
(* newform. Hence a form in the new subspace that is orthogonal to all       *)
(* newforms vanishes on the upper half-plane, and the restrictions of the    *)
(* newforms to the upper half-plane are finite in number.                    *)
(* ------------------------------------------------------------------------- *)

let IN_RESTRICTION_HECKE_NEWFORMS = prove
 (`!k n x. x IN {RESTRICTION upper_halfplane f | f IN hecke_newforms k n} <=>
           x IN hecke_newforms k n /\ x IN EXTENSIONAL upper_halfplane`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_HECKE_NEWFORMS;
                    RESTRICTION_IN_EXTENSIONAL];
    STRIP_TAC THEN EXISTS_TAC `x:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

let CUSP_NEWFORMS_HECKE_EIGENBASIS = prove
 (`!n k. ~(n = 0)
         ==> ?b. FINITE b /\
                 (!g. g IN b
                      ==> g IN cusp_newforms k n /\
                          ~(!z. z IN upper_halfplane ==> g z = Cx(&0))) /\
                 (!g m. g IN b /\ ~(m = 0) /\ coprime(m,n)
                        ==> ?a. !z. z IN upper_halfplane
                                    ==> hecke_operator_level n m k g z =
                                        a * g z) /\
                 (!g d. g IN b /\ coprime(d,n)
                        ==> ?a. !z. z IN upper_halfplane
                                    ==> diamond_operator n k d g z =
                                        a * g z) /\
                 (!g h. g IN b /\ h IN b /\ ~(g = h)
                        ==> petersson_product_on (congruence_subgroup_1 n) k
                              g h = Cx(&0)) /\
                 (!f z. f IN cusp_newforms k n /\ z IN upper_halfplane
                        ==> f z =
                            vsum b
                             (\g. petersson_product_on
                                    (congruence_subgroup_1 n) k f g /
                                  petersson_product_on
                                    (congruence_subgroup_1 n) k g g *
                                  g z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `{RESTRICTION upper_halfplane f | f IN cusp_newforms k n}`]
   CUSP_FORMS_HECKE_EIGENBASIS_SUBMODULE) THEN
  ASM_SIMP_TAC[SUBMODULE_CUSP_NEWFORMS] THEN
  REWRITE_TAC[SUBSET; IN_RESTRICTION_CUSP_NEWFORMS;
              RESTRICTION_IN_EXTENSIONAL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_EQ THENL
     [EXISTS_TAC `hecke_operator_level n m k f`;
      EXISTS_TAC `diamond_operator n k d f`] THEN
    ASM_SIMP_TAC[RESTRICTION; HECKE_OPERATOR_LEVEL_CUSP_NEWFORMS;
                 DIAMOND_OPERATOR_CUSP_NEWFORMS];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(complex->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "T")
   (CONJUNCTS_THEN2 (LABEL_TAC "D") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "orth") (CONJUNCTS_THEN2 (LABEL_TAC "exp")
     (K ALL_TAC))))))))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "sub" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(g:complex->complex) IN b`)) THEN
    USE_THEN "nz" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(g:complex->complex) IN b`)) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "exp" (MP_TAC o SPECL
   [`RESTRICTION upper_halfplane (f:complex->complex)`; `z:complex`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC CUSP_NEWFORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED
   (ASSUME `z IN upper_halfplane`)] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
  SIMP_TAC[RESTRICTION; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]);;

let CUSP_NEWFORMS_ORTHOGONAL_HECKE_NEWFORMS = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_newforms k n /\
        (!g. g IN hecke_newforms k n
             ==> petersson_product_on (congruence_subgroup_1 n) k f g =
                 Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`] CUSP_NEWFORMS_HECKE_EIGENBASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 (LABEL_TAC "D")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "exp"))))))) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "exp" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE; complex_div] THEN
  DISJ1_TAC THEN DISJ1_TAC THEN
  USE_THEN "nz" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(g:complex->complex) IN b`)) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    CUSP_NEWFORMS_EIGENFUNCTION_MULTIPLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT STRIP_TAC THENL
     [USE_THEN "T" MATCH_MP_TAC; USE_THEN "D" MATCH_MP_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:complex->complex` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k f
     (\z. qcoefficient (&1) g 1 * (g0:complex->complex) z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `qcoefficient (&1) g 1`;
    `f:complex->complex`; `g0:complex->complex`]
   PETERSSON_PRODUCT_ON_RMUL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CUSP_NEWFORMS_IMP_MODULAR_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HECKE_NEWFORMS_IMP_MODULAR_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_IMP_CUSP_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let FINITE_HECKE_NEWFORMS = prove
 (`!n k. ~(n = 0)
         ==> FINITE {RESTRICTION upper_halfplane f | f IN hecke_newforms k n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`] CUSP_NEWFORMS_HECKE_EIGENBASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 (LABEL_TAC "D")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "exp"))))))) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\g. RESTRICTION upper_halfplane
                (\z. (g:complex->complex) z / qcoefficient (&1) g 1)) b` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_NEWFORMS) THEN
  SUBGOAL_THEN
   `?g. g IN b /\
        ~(petersson_product_on (congruence_subgroup_1 n) k f g = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
      HECKE_NEWFORMS_NONZERO) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "exp" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:complex->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  EXISTS_TAC `g:complex->complex` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  USE_THEN "nz" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(g:complex->complex) IN b`)) THEN
  SUBGOAL_THEN
   `(!m. ~(m = 0) /\ coprime(m,n)
         ==> ?a. !z. z IN upper_halfplane
                     ==> hecke_operator_level n m k g z = a * g z) /\
    (!d. coprime(d,n)
         ==> ?a. !z. z IN upper_halfplane
                     ==> diamond_operator n k d g z = a * g z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "T" MATCH_MP_TAC; USE_THEN "D" MATCH_MP_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    CUSP_NEWFORMS_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`]
    HECKE_NEWFORMS_NORMALIZE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `f:complex->complex`;
    `\z. (g:complex->complex) z / qcoefficient (&1) g 1`]
   PETERSSON_PRODUCT_ON_HECKE_NEWFORMS) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SIMPLE_COMPLEX_ARITH `a / b:complex = inv b * a`] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `inv(qcoefficient (&1) g 1)`;
    `f:complex->complex`; `g:complex->complex`]
   PETERSSON_PRODUCT_ON_RMUL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CUSP_NEWFORMS_IMP_MODULAR_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CUSP_NEWFORMS_IMP_MODULAR_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN MATCH_MP_TAC CUSP_NEWFORMS_IMP_CUSP_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0; COMPLEX_INV_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Expansion in newforms: the product of a linear combination of the         *)
(* newforms with a newform g picks out the coefficient of g, so the          *)
(* difference of a form f in the new subspace and the sum over the newforms  *)
(* g of (<f,g> / <g,g>) g is orthogonal to all newforms, hence 0.            *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_VSUM_HECKE_NEWFORMS = prove
 (`!n k c g.
        ~(n = 0) /\
        g IN {RESTRICTION upper_halfplane h | h IN hecke_newforms k n}
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (\z. vsum {RESTRICTION upper_halfplane h |
                         h IN hecke_newforms k n}
                        (\h. c h * h z)) g =
            c g * petersson_product_on (congruence_subgroup_1 n) k g g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `n:num`] IN_RESTRICTION_HECKE_NEWFORMS) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `g:complex->complex` (concl th))) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane h | h IN hecke_newforms k n}` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "b") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN b
        ==> h IN hecke_newforms k n /\ h IN EXTENSIONAL upper_halfplane /\
            h IN cusp_forms k (congruence_subgroup_1 n) /\
            h IN modular_forms k (congruence_subgroup_1 n)`
  (LABEL_TAC "h") THENL
   [GEN_TAC THEN USE_THEN "b" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS;
             HECKE_NEWFORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  USE_THEN "h" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(g:complex->complex) IN b`)) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`;
    `\(h:complex->complex) (z:complex).
        (c:(complex->complex)->complex) h * h z`;
    `g:complex->complex`; `b:(complex->complex)->bool`]
   PETERSSON_PRODUCT_ON_LVSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
      USE_THEN "h" (STRIP_ASSUME_TAC o C MATCH_MP
       (ASSUME `(h:complex->complex) IN b`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum b (\h:complex->complex.
              if h = g
              then c g * petersson_product_on (congruence_subgroup_1 n) k
                           g g
              else vec 0)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[VSUM_DELTA]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "h" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(h:complex->complex) IN b`)) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`;
    `(c:(complex->complex)->complex) h`;
    `h:complex->complex`; `g:complex->complex`]
   PETERSSON_PRODUCT_ON_LMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_HECKE_NEWFORMS THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(h:complex->complex = g)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `upper_halfplane` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let HECKE_NEWFORMS_EXPANSION = prove
 (`!n k f z.
        ~(n = 0) /\ f IN cusp_newforms k n /\ z IN upper_halfplane
        ==> f z =
            vsum {RESTRICTION upper_halfplane h | h IN hecke_newforms k n}
                 (\g. petersson_product_on (congruence_subgroup_1 n) k f g /
                      petersson_product_on (congruence_subgroup_1 n) k g g *
                      g z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = \g:complex->complex.
          petersson_product_on (congruence_subgroup_1 n) k f g /
          petersson_product_on (congruence_subgroup_1 n) k g g` THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `n:num`] IN_RESTRICTION_HECKE_NEWFORMS) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `c:(complex->complex)->complex`]
    PETERSSON_PRODUCT_ON_VSUM_HECKE_NEWFORMS) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane h | h IN hecke_newforms k n}` THEN
  DISCH_THEN(LABEL_TAC "sum") THEN DISCH_THEN(LABEL_TAC "b") THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (f:complex->complex) z -
            vsum b (\g. (c:(complex->complex)->complex) g * g z) = Cx(&0)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. vsum b (\g. (c:(complex->complex)->complex) g * g z)) IN
    cusp_newforms k n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:int`; `n:num`;
      `\(g:complex->complex) (z:complex).
          (c:(complex->complex)->complex) g * g z`;
      `b:(complex->complex)->bool`] CUSP_NEWFORMS_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `g:complex->complex` THEN
    USE_THEN "b" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MATCH_MP_TAC CUSP_NEWFORMS_CMUL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HECKE_NEWFORMS_IMP_CUSP_NEWFORMS THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `\z. (f:complex->complex) z -
         vsum b (\g. (c:(complex->complex)->complex) g * g z)`]
   CUSP_NEWFORMS_ORTHOGONAL_HECKE_NEWFORMS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:int`; `n:num`; `f:complex->complex`;
      `\z. vsum b (\g. (c:(complex->complex)->complex) g * g z)`]
     CUSP_NEWFORMS_SUB) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `g0:complex->complex` THEN DISCH_TAC THEN
  ABBREV_TAC `g = RESTRICTION upper_halfplane (g0:complex->complex)` THEN
  SUBGOAL_THEN
   `(g:complex->complex) IN b /\ g IN hecke_newforms k n /\
    (!z. z IN upper_halfplane ==> g0 z = g z)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "b" (fun th -> REWRITE_TAC[th]) THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL;
                RESTRICTION_IN_HECKE_NEWFORMS] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k
     (\z. (f:complex->complex) z -
          vsum b (\g. (c:(complex->complex)->complex) g * g z)) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
    `\z. vsum b (\g. (c:(complex->complex)->complex) g * g z)`;
    `g:complex->complex`] PETERSSON_PRODUCT_ON_LSUB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC CUSP_NEWFORMS_IMP_MODULAR_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CUSP_NEWFORMS_IMP_MODULAR_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HECKE_NEWFORMS_IMP_MODULAR_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN MATCH_MP_TAC HECKE_NEWFORMS_IMP_CUSP_FORMS THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sum" (MP_TAC o SPEC `g:complex->complex`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(y = Cx(&0)) ==> x - x / y * y = Cx(&0)`) THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 n`; `k:int`; `g:complex->complex`]
    PETERSSON_PRODUCT_ON_EQ_0) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC HECKE_NEWFORMS_IMP_CUSP_FORMS THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN FIRST_ASSUM ACCEPT_TAC);;

let HECKE_NEWFORMS_EXPANSION_UNIQUE = prove
 (`!n k f c.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
             ==> f z =
                 vsum {RESTRICTION upper_halfplane h |
                       h IN hecke_newforms k n}
                      (\g. c g * g z))
        ==> !g. g IN {RESTRICTION upper_halfplane h |
                      h IN hecke_newforms k n}
                ==> c g =
                    petersson_product_on (congruence_subgroup_1 n) k f g /
                    petersson_product_on (congruence_subgroup_1 n) k g g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:(complex->complex)->complex`;
    `g:complex->complex`] PETERSSON_PRODUCT_ON_VSUM_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 n) k
     (\z. vsum {RESTRICTION upper_halfplane h | h IN hecke_newforms k n}
               (\h. (c:(complex->complex)->complex) h * h z)) g =
    petersson_product_on (congruence_subgroup_1 n) k f g`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(y = Cx(&0)) ==> x = c * y ==> c = x / y`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_RESTRICTION_HECKE_NEWFORMS]) THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 n`; `k:int`; `g:complex->complex`]
    PETERSSON_PRODUCT_ON_EQ_0) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               HECKE_NEWFORMS_IMP_CUSP_FORMS] THEN
  DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN FIRST_ASSUM ACCEPT_TAC);;

let HECKE_NEWFORMS_INDEPENDENT = prove
 (`!n k c.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
             ==> vsum {RESTRICTION upper_halfplane h |
                       h IN hecke_newforms k n}
                      (\g. c g * g z) = Cx(&0))
        ==> !g. g IN {RESTRICTION upper_halfplane h |
                      h IN hecke_newforms k n}
                ==> c g = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `\z:complex. Cx(&0)`;
    `c:(complex->complex)->complex`] HECKE_NEWFORMS_EXPANSION_UNIQUE) THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LZERO; complex_div;
               COMPLEX_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* In terms of modules: the restrictions of the newforms are a basis of the  *)
(* submodule of the cusp forms for Gamma_1(n) formed by the new subspace,    *)
(* and their number is its dimension.                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_BASIS = prove
 (`!n k. ~(n = 0)
         ==> module_basis complex_ring
              (subgroup_generated
                (FST(cusp_forms_module k (congruence_subgroup_1 n)))
                {RESTRICTION upper_halfplane f | f IN cusp_newforms k n},
               SND(cusp_forms_module k (congruence_subgroup_1 n)))
              {RESTRICTION upper_halfplane f | f IN hecke_newforms k n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
    `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
    `{RESTRICTION upper_halfplane f | f IN cusp_newforms k n}`;
    `{RESTRICTION upper_halfplane f | f IN hecke_newforms k n}`]
   MODULE_BASIS_SUBMODULE) THEN
  ASM_SIMP_TAC[PAIR; MODULE_CUSP_FORMS_MODULE; SUBMODULE_CUSP_NEWFORMS] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`] SUBMODULE_CUSP_NEWFORMS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HECKE_NEWFORMS_EXPANSION) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] PETERSSON_PRODUCT_ON_HECKE_NEWFORMS) THEN
  MP_TAC(SPECL [`n:num`; `k:int`] FINITE_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `n:num`] IN_RESTRICTION_HECKE_NEWFORMS) THEN
  MP_TAC(SPECL [`k:int`; `n:num`] IN_RESTRICTION_CUSP_NEWFORMS) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane f | f IN hecke_newforms k n}` THEN
  ABBREV_TAC
   `u = {RESTRICTION upper_halfplane f | f IN cusp_newforms k n}` THEN
  DISCH_THEN(LABEL_TAC "u") THEN DISCH_THEN(LABEL_TAC "b") THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "orth") THEN
  DISCH_THEN(LABEL_TAC "exp") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    congruence_subgroup_1 n SUBSET group_carrier modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
      MATCH_MP_TAC FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN b
        ==> g IN hecke_newforms k n /\ g IN EXTENSIONAL upper_halfplane /\
            g IN cusp_newforms k n /\
            g IN cusp_forms k (congruence_subgroup_1 n) /\
            ~(petersson_product_on (congruence_subgroup_1 n) k g g =
              Cx(&0))`
  (LABEL_TAC "g") THENL
   [GEN_TAC THEN USE_THEN "b" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_FORMS) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_NEWFORMS) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ISPECL [`congruence_subgroup_1 n`; `k:int`; `g:complex->complex`]
      PETERSSON_PRODUCT_ON_EQ_0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:(complex->complex)->bool) SUBSET u /\
    b SUBSET
    group_carrier(FST(cusp_forms_module k (congruence_subgroup_1 n))) /\
    u SUBSET
    group_carrier(FST(cusp_forms_module k (congruence_subgroup_1 n))) /\
    (!y. y IN b
         ==> module_homomorphism complex_ring
              (cusp_forms_module k (congruence_subgroup_1 n),
               ring_module complex_ring)
              (\x. petersson_product_on (congruence_subgroup_1 n) k x y)) /\
    (!x y. x IN b /\ y IN b /\ ~(x = y)
           ==> petersson_product_on (congruence_subgroup_1 n) k x y =
               Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN GEN_TAC THEN
      USE_THEN "u" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(fun th -> USE_THEN "g" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; MATCH_MP CARRIER_CUSP_FORMS_MODULE
       (ASSUME `congruence_subgroup_1 n SUBSET
                group_carrier modular_group`)] THEN
      GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "g" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; MATCH_MP CARRIER_CUSP_FORMS_MODULE
       (ASSUME `congruence_subgroup_1 n SUBSET
                group_carrier modular_group`)] THEN
      GEN_TAC THEN USE_THEN "u" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[CUSP_NEWFORMS_IMP_CUSP_FORMS];
      X_GEN_TAC `y:complex->complex` THEN
      DISCH_THEN(fun th -> USE_THEN "g" (MP_TAC o C MATCH_MP th)) THEN
      STRIP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_ON THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN USE_THEN "orth" MATCH_MP_TAC THEN
      USE_THEN "g" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:complex->complex) IN b`)) THEN
        STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(y:complex->complex) IN b`))) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      DISCH_TAC THEN UNDISCH_TAC `~(x:complex->complex = y)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `upper_halfplane` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_ORTHOGONAL THEN
    EXISTS_TAC `petersson_product_on (congruence_subgroup_1 n) k` THEN
    REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE;
                COMPLEX_RING_CLAUSES] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "g" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
      `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
      `b:(complex->complex)->bool`; `u:(complex->complex)->bool`]
     MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `cusp_forms_module k (congruence_subgroup_1 n)`;
    `petersson_product_on (congruence_subgroup_1 n) k`;
    `b:(complex->complex)->bool`; `x:complex->complex`]
   MODULE_ORTHOGONAL_PROJECTION) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE;
              COMPLEX_RING_CLAUSES; COMPLEX_RING_DIV] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "g" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[];
      ASM SET_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_CUSP_FORMS_MODULE o
    lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[last(CONJUNCTS CUSP_FORMS_MODULE)] THEN
    MATCH_MP_TAC IN_CUSP_FORMS_MODULE THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN
    USE_THEN "g" (MP_TAC o C MATCH_MP
     (ASSUME `(g:complex->complex) IN b`)) THEN
    SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "u" (MP_TAC o SPEC `x:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x = RESTRICTION upper_halfplane (x:complex->complex)`
   (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
  THENL
   [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "exp" (MP_TAC o SPECL [`x:complex->complex`; `z:complex`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[CUSP_FORMS_MODULE] THEN
  REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED
   (ASSUME `z IN upper_halfplane`)]);;

let HAS_SIZE_HECKE_NEWFORMS = prove
 (`!n k. ~(n = 0)
         ==> {RESTRICTION upper_halfplane f | f IN hecke_newforms k n}
             HAS_SIZE
             module_dimension complex_ring
              (subgroup_generated
                (FST(cusp_forms_module k (congruence_subgroup_1 n)))
                {RESTRICTION upper_halfplane f | f IN cusp_newforms k n},
               SND(cusp_forms_module k (congruence_subgroup_1 n)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HAS_SIZE; FINITE_HECKE_NEWFORMS] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; HECKE_NEWFORMS_BASIS;
               FINITE_HECKE_NEWFORMS] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN
  ASM_SIMP_TAC[PAIR; MODULE_CUSP_FORMS_MODULE; SUBMODULE_CUSP_NEWFORMS]);;

(* ------------------------------------------------------------------------- *)
(* Summary: a finite set b of newforms, one for each newform up to equality  *)
(* on the upper half-plane, that is an orthogonal basis of the new subspace. *)
(* ------------------------------------------------------------------------- *)

let CUSP_NEWFORMS_HECKE_NEWFORMS_BASIS = prove
 (`!n k. ~(n = 0)
         ==> ?b. FINITE b /\
                 CARD b =
                 module_dimension complex_ring
                  (subgroup_generated
                    (FST(cusp_forms_module k (congruence_subgroup_1 n)))
                    {RESTRICTION upper_halfplane f |
                     f IN cusp_newforms k n},
                   SND(cusp_forms_module k (congruence_subgroup_1 n))) /\
                 (!g. g IN b ==> g IN hecke_newforms k n) /\
                 (!g h. g IN b /\ h IN b /\
                        (!z. z IN upper_halfplane ==> g z = h z)
                        ==> g = h) /\
                 (!g h. g IN b /\ h IN b /\ ~(g = h)
                        ==> petersson_product_on (congruence_subgroup_1 n) k
                              g h = Cx(&0)) /\
                 (!h. h IN hecke_newforms k n
                      ==> ?g. g IN b /\
                              !z. z IN upper_halfplane ==> h z = g z) /\
                 (!f z. f IN cusp_newforms k n /\ z IN upper_halfplane
                        ==> f z =
                            vsum b
                             (\g. petersson_product_on
                                    (congruence_subgroup_1 n) k f g /
                                  petersson_product_on
                                    (congruence_subgroup_1 n) k g g *
                                  g z)) /\
                 (!f c. (!z. z IN upper_halfplane
                             ==> f z = vsum b (\g. c g * g z))
                        ==> !g. g IN b
                                ==> c g =
                                    petersson_product_on
                                      (congruence_subgroup_1 n) k f g /
                                    petersson_product_on
                                      (congruence_subgroup_1 n) k g g)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{RESTRICTION upper_halfplane f | f IN hecke_newforms k n}` THEN
  MP_TAC(SPECL [`n:num`; `k:int`] HAS_SIZE_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_RESTRICTION_HECKE_NEWFORMS] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_HECKE_NEWFORMS THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(g:complex->complex = h)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION upper_halfplane (h:complex->complex)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_HECKE_NEWFORMS; RESTRICTION_IN_EXTENSIONAL;
                 RESTRICTION];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_NEWFORMS_EXPANSION THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM IN_RESTRICTION_HECKE_NEWFORMS] THEN
    MATCH_MP_TAC HECKE_NEWFORMS_EXPANSION_UNIQUE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: the newforms of level 1 are the normalized eigenforms of       *)
(* Modular/hecke_eigenforms.ml that are cusp forms.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_LEVEL_ONE = prove
 (`!k f. f IN hecke_newforms k 1 <=>
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_newforms; hecke_eigenforms; IN_ELIM_THM;
              CUSP_NEWFORMS_LEVEL_ONE] THEN
  ASM_CASES_TAC `f IN cusp_forms k (group_carrier modular_group)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g w. g IN group_carrier modular_group /\ w IN upper_halfplane
          ==> modular_slash k g f w = f w`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  ASM_CASES_TAC `qcoefficient (&1) f 1 = Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (p <=> p') ==> (p /\ q <=> p')`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN EXISTS_TAC `Cx(&1)` THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0 THEN
    ASM_REWRITE_TAC[COPRIME_1] THEN
    ASM_SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_LEVEL_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution of a newform f with character c is a multiple of a  *)
(* newform g with the conjugate character, whose coefficients of index       *)
(* coprime to n are the conjugates of those of f: W_n f is a common          *)
(* eigenfunction of the operators coprime to n in the new subspace, with the *)
(* eigenvalues cnj(c m) a_m(f) = cnj(a_m(f)) of the T_m.                     *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_HECKE_NEWFORMS = prove
 (`!n k c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c
        ==> ?g a. g IN hecke_newforms k n /\
                  g IN cusp_forms_character k n (\m. cnj(c m)) /\
                  ~(a = Cx(&0)) /\
                  (!z. z IN upper_halfplane
                       ==> fricke_involution n k f z = a * g z) /\
                  (!m. coprime(m,n)
                       ==> qcoefficient (&1) g m =
                           cnj(qcoefficient (&1) f m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_FORMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_MODULAR_FORMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_NEWFORMS) THEN
  SUBGOAL_THEN `f IN cusp_forms_character k n c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER]; ALL_TAC] THEN
  ABBREV_TAC `w = fricke_involution n k f` THEN
  SUBGOAL_THEN
   `dirichlet_character n (\m. cnj(c m)) /\
    w IN cusp_forms_character k n (\m. cnj(c m)) /\
    w IN cusp_newforms k n /\
    ~(!z. z IN upper_halfplane ==> w z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; FRICKE_INVOLUTION_CUSP_NEWFORMS;
                 FRICKE_INVOLUTION_CUSP_FORMS_CHARACTER;
                 FRICKE_INVOLUTION_EQ_0] THEN
    ASM_MESON_TAC[HECKE_NEWFORMS_NONZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER o
    check (fun th -> free_in `w:complex->complex` (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_NEWFORMS_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN
   `!m z. ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
          ==> hecke_operator_level n m k w z =
              cnj(qcoefficient (&1) f m) * w z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `1`; `n:num`] CONG_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `k:int`; `e:num`; `f:complex->complex`;
      `z:complex`] FRICKE_INVOLUTION_HECKE_OPERATOR_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `fricke_involution n k (hecke_operator_level n m k f) z =
      qcoefficient (&1) f m * w z`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `fricke_involution n k (\z. qcoefficient (&1) f m * f z) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
        ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS];
        EXPAND_TAC "w" THEN REWRITE_TAC[FRICKE_INVOLUTION_CMUL]];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `\m. cnj((c:num->complex) m)`; `e:num`;
      `hecke_operator_level n m k w`; `z:complex`]
     DIAMOND_OPERATOR_CHARACTER) THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CHARACTER] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`; `m:num`]
     HECKE_NEWFORMS_QCOEFFICIENT_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(c:num->complex) m * c e = Cx(&1)` MP_TAC THENL
     [ASM_SMT_TAC[DIRICHLET_CHARACTER_MUL; DIRICHLET_CHARACTER_CONG;
                    DIRICHLET_CHARACTER_EQ_1];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `cnj` th)) THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d z. z IN upper_halfplane
          ==> diamond_operator n k d w z = cnj((c:num->complex) d) * w z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `\m. cnj((c:num->complex) m)`; `d:num`;
      `w:complex->complex`; `z:complex`] DIAMOND_OPERATOR_CHARACTER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `w:complex->complex`]
    CUSP_NEWFORMS_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `w:complex->complex`]
    HECKE_NEWFORMS_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC]) THEN
  MAP_EVERY EXISTS_TAC
   [`\z. (w:complex->complex) z / qcoefficient (&1) w 1`;
    `qcoefficient (&1) w 1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `a / b:complex = inv b * a`] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_CMUL THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(qcoefficient (&1) w 1 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_CASES_TAC `m = 0` THENL
     [ASM_SMT_TAC[HECKE_NEWFORMS_QCOEFFICIENT_0; CNJ_CX]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `a / b:complex = inv b * a`] THEN
    MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 n`; `inv(qcoefficient (&1) w 1)`;
      `w:complex->complex`; `m:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `k:int`; `w:complex->complex`;
      `cnj(qcoefficient (&1) f m)`]
     HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_TAC `~(qcoefficient (&1) w 1 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Atkin-Lehner matrices for a prime q dividing n (determinant q, q dividing *)
(* the diagonal entries, n dividing the lower left entry; they exist iff q   *)
(* does not divide n DIV q). Such a matrix g normalizes Gamma_1(n) from both *)
(* sides, and the slash by g maps the old subspace to itself: for a prime p  *)
(* other than q the slash of u of level n DIV p and of u(p z) are a form of  *)
(* level n DIV p and a dilation of one; for p = q the forms of level n DIV q *)
(* are sums of forms with characters, for which the slash of u is a multiple *)
(* of u(q z) and the slash of u(q z) a multiple of u. The adjoint of the     *)
(* slash by g is the slash by the adjugate of g, again such a matrix; so the *)
(* slash by g maps the new subspace to itself.                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_ATKIN_LEHNER_CUSP_NEWFORMS = prove
 (`!n q k g f.
        ~(n = 0) /\ prime q /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN cusp_newforms k n
        ==> modular_slash k g f IN cusp_newforms k n`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CUSP_NEWFORMS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int^2^2.
        x = ring_mat2 a b c d \/ x = ring_mat2 d (--b) (--c) a
        ==> ring_matrix_det integer_ring x = &q /\
            &q divides x$1$1 /\ &n divides x$2$1 /\ &q divides x$2$2`
  (LABEL_TAC "AL") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_MATRIX_DET_MAT2;
                    INT_DIVIDES_RNEG] THEN
    UNDISCH_TAC `a * d - b * c:int = &q` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "AL" (MP_TAC o SPEC `ring_mat2 a b c d:int^2^2`) THEN
  USE_THEN "AL" (MP_TAC o SPEC `ring_mat2 d (--b) (--c) a:int^2^2`) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_1 THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_OLDFORMS_IMP_CUSP_FORMS) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `congruence_subgroup_1 n`; `k:int`;
    `a:int`; `b:int`; `c:int`; `d:int`;
    `f:complex->complex`; `h:complex->complex`]
   PETERSSON_PRODUCT_ON_SLASH_ADJOINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS; INT_OF_NUM_LT; LT_NZ] THEN
    CONJ_TAC THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THENL
     [MATCH_MP_TAC CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER;
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      MATCH_MP_TAC CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER_ALT] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_OLDFORMS THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient at a prime q that divides the level exactly once. Let the *)
(* character c of the newform f be induced by c' mod n DIV q, and let g be   *)
(* an Atkin-Lehner matrix for q. Then U_q f + q^(k-1) c'(g$1$1) (f | g) is a *)
(* form of level n DIV q, so it is old and new and vanishes: the slash of f  *)
(* by g is a multiple of f. Applying the slash by g once more gives          *)
(* a(q)^2 = c'(q) q^(k-2). For the forms for Gamma_0(n), W_q f = e f with    *)
(* e = 1 or e = -1 and a(q) = -e q^(k/2-1).                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_MODULAR_SLASH_ATKIN_LEHNER = prove
 (`!n k c c' f q g z.
        ~(n = 0) /\ prime q /\ q divides n /\
        dirichlet_character n c /\ dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        z IN upper_halfplane
        ==> complex_zpow (Cx(&q)) (k - &1) *
            c'(num_of_int(g$1$1 rem &(n DIV q))) * modular_slash k g f z =
            --(qcoefficient (&1) f q) * f z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_FORMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_NEWFORMS) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_IMP_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `q:num`; `c:num->complex`; `c':num->complex`;
    `g:int^2^2`; `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_CUSP_FORMS_CHARACTER) THEN
  ASM_REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`;
    `\z. hecke_operator_level n q k f z +
         complex_zpow (Cx(&q)) (k - &1) *
         c'(num_of_int((g:int^2^2)$1$1 rem &(n DIV q))) *
         modular_slash k g f z`]
   CUSP_OLDFORMS_INTER_CUSP_NEWFORMS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`k:int`; `n:num`; `q:num`]
        CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CUSP_NEWFORMS_ADD THEN
      ASM_SIMP_TAC[ETA_AX; HECKE_OPERATOR_LEVEL_CUSP_NEWFORMS] THEN
      MATCH_MP_TAC CUSP_NEWFORMS_CMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_NEWFORMS_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_NEWFORMS THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS] THEN
    CONV_TAC COMPLEX_RING]);;

let HECKE_NEWFORMS_QCOEFFICIENT_PRIME_EXACT_DIVISOR = prove
 (`!n k c c' f q.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        dirichlet_character n c /\ dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c
        ==> qcoefficient (&1) f q pow 2 =
            c' q * complex_zpow (Cx(&q)) (k - &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (g:int^2^2)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
    HECKE_NEWFORMS_NONZERO) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `c':num->complex`;
    `f:complex->complex`; `q:num`; `g:int^2^2`]
   HECKE_NEWFORMS_MODULAR_SLASH_ATKIN_LEHNER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_slash k g
     (\z. complex_zpow (Cx(&q)) (k - &1) *
          c'(num_of_int((g:int^2^2)$1$1 rem &(n DIV q))) *
          modular_slash k g f z) z =
    modular_slash k g (\z. --(qcoefficient (&1) f q) * f z) z`
  MP_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN
  MP_TAC(SPECL
   [`n:num`; `q:num`; `k:int`; `c:num->complex`; `c':num->complex`;
    `g:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_ATKIN_LEHNER_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n DIV q = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `coprime(q,n DIV q)` THEN
    ASM_REWRITE_TAC[COPRIME_0] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n DIV q`; `c':num->complex`; `(g:int^2^2)$1$1`]
   DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `c'(num_of_int((g:int^2^2)$1$1 rem &(n DIV q))) *
    c'(num_of_int(g$2$2 rem &(n DIV q))) = (c':num->complex) q`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(&(n DIV q):int) divides (g:int^2^2)$2$1` MP_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&n:int` THEN
      ASM_REWRITE_TAC[GSYM num_divides] THEN
      SUBGOAL_THEN `n = n DIV q * q`
       (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
      THENL [ASM_MESON_TAC[DIVIDES_DIV_MULT]; CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_matrix_det integer_ring (g:int^2^2) = &q` THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&q) = Cx(&0)) /\ ~(complex_zpow (Cx(&q)) k = Cx(&0)) /\
    complex_zpow (Cx(&q)) (k - &1) = complex_zpow (Cx(&q)) k / Cx(&q) /\
    complex_zpow (Cx(&q)) (k - &2) =
    complex_zpow (Cx(&q)) k / (Cx(&q) * Cx(&q))`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SIMP_TAC[COMPLEX_ZPOW_SUB; COMPLEX_ZPOW_EQ_0; COMPLEX_ZPOW_1;
             COMPLEX_ZPOW_2];
    ALL_TAC] THEN
  UNDISCH_TAC `~((f:complex->complex) z = Cx(&0))` THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
   [`(f:complex->complex) z`; `modular_slash k g f z`;
    `qcoefficient (&1) f q`; `(c':num->complex) q`;
    `cnj(c'(num_of_int((g:int^2^2)$1$1 rem &(n DIV q))))`;
    `(c':num->complex)(num_of_int((g:int^2^2)$1$1 rem &(n DIV q)))`;
    `(c':num->complex)(num_of_int((g:int^2^2)$2$2 rem &(n DIV q)))`;
    `complex_zpow (Cx(&q)) (k - &1)`; `complex_zpow (Cx(&q)) (k - &2)`;
    `complex_zpow (Cx(&q)) k`; `Cx(&q)`] THEN
  CONV_TAC COMPLEX_FIELD);;

let HECKE_NEWFORMS_ATKIN_LEHNER_INVOLUTION = prove
 (`!n k f q.
        ~(n = 0) /\ prime q /\ q divides n /\ coprime(q,n DIV q) /\
        f IN hecke_newforms k n /\
        f IN modular_forms k (congruence_subgroup_0 n)
        ==> ?e. (e = Cx(&1) \/ e = --Cx(&1)) /\
                (!z. z IN upper_halfplane
                     ==> atkin_lehner_involution n q k f z = e * f z) /\
                qcoefficient (&1) f q =
                --e * complex_zpow (Cx(sqrt(&q))) (k - &2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_FORMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_NEWFORMS) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN cusp_forms k (congruence_subgroup_0 n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM CUSP_FORMS_CHARACTER_CHI_0; CUSP_FORMS_CHARACTER_ALT;
                 IN_INTER; MODULAR_FORMS_CHARACTER_CHI_0];
    ALL_TAC] THEN
  ABBREV_TAC `s = complex_zpow (Cx(sqrt(&q))) (k - &2)` THEN
  SUBGOAL_THEN `~(s = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_SQRT_NUM_EQ_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th] THEN NO_TAC);
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `atkin_lehner_involution n q k f IN cusp_newforms k n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_NEWFORMS_EQ THEN
    EXISTS_TAC
     `\z. complex_zpow (Cx(sqrt(&q))) k * modular_slash k g f z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_NEWFORMS_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_NEWFORMS THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> qcoefficient (&1) f q * f z +
            s * atkin_lehner_involution n q k f z = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`k:int`; `n:num`;
      `\z. hecke_operator_level n q k f z +
           s * atkin_lehner_involution n q k f z`]
     CUSP_OLDFORMS_INTER_CUSP_NEWFORMS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`k:int`; `n:num`; `q:num`]
          CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        MP_TAC(SPECL [`k:int`; `n DIV q`]
          CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN EXPAND_TAC "s" THEN
        MATCH_MP_TAC
          HECKE_OPERATOR_LEVEL_ATKIN_LEHNER_INVOLUTION_CUSP_FORMS THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CUSP_NEWFORMS_ADD THEN
        ASM_SIMP_TAC[ETA_AX; HECKE_OPERATOR_LEVEL_CUSP_NEWFORMS] THEN
        MATCH_MP_TAC CUSP_NEWFORMS_CMUL THEN ASM_REWRITE_TAC[ETA_AX]];
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS]];
    ALL_TAC] THEN
  ABBREV_TAC `e = --(qcoefficient (&1) f q / s)` THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> atkin_lehner_involution n q k f z = e * f z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "e" THEN UNDISCH_TAC `~(s = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `e:complex` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> q /\ p`) THEN CONJ_TAC THENL
   [EXPAND_TAC "e" THEN UNDISCH_TAC `~(s = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `e * e = Cx(&1) ==> e = Cx(&1) \/ e = --Cx(&1)`) THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
    HECKE_NEWFORMS_NONZERO) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`n:num`; `q:num`; `k:int`; `f:complex->complex`; `z:complex`]
   ATKIN_LEHNER_INVOLUTION_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `atkin_lehner_involution n q k (atkin_lehner_involution n q k f) z =
    atkin_lehner_involution n q k (\z. e * f z) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION_EQ THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_CMUL] THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~((f:complex->complex) z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient at a prime q whose square divides the level: if the       *)
(* character of the newform f is induced by a character mod n DIV q, then    *)
(* U_q f is a form of level n DIV q, so it is old and new, and a_q(f) = 0.   *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_QCOEFFICIENT_PRIME_SQUARE_DIVIDES = prove
 (`!n k c c' f q.
        ~(n = 0) /\ prime q /\ q * q divides n /\
        dirichlet_character n c /\ dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c
        ==> qcoefficient (&1) f q = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_FORMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_NEWFORMS_IMP_CUSP_NEWFORMS) THEN
  SUBGOAL_THEN `~(q = 0) /\ q divides n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    UNDISCH_TAC `q * q divides n` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane ==> hecke_operator_level n q k f z = Cx(&0)`
  MP_TAC THENL
   [MATCH_MP_TAC CUSP_OLDFORMS_INTER_CUSP_NEWFORMS THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `n:num`] THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_NEWFORMS] THEN
    MP_TAC(SPECL [`k:int`; `n:num`; `q:num`]
      CUSP_FORMS_SUBSET_CUSP_OLDFORMS) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `c':num->complex` THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_LOWER_CUSP_FORMS_CHARACTER THEN
    EXISTS_TAC `c:num->complex` THEN
    ASM_REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS; COMPLEX_ENTIRE] THEN
  ASM_MESON_TAC[HECKE_NEWFORMS_NONZERO]);;

let HECKE_NEWFORMS_QCOEFFICIENT_PRIME_SQUARE_DIVIDES_0 = prove
 (`!n k f q.
        ~(n = 0) /\ prime q /\ q * q divides n /\
        f IN hecke_newforms k n /\
        f IN modular_forms k (congruence_subgroup_0 n)
        ==> qcoefficient (&1) f q = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HECKE_NEWFORMS_QCOEFFICIENT_PRIME_SQUARE_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `k:int`; `chi_0 n`; `chi_0 (n DIV q)`] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0] THEN
  REWRITE_TAC[chi_0] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(j,n DIV q)` (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `n = q * n DIV q` MP_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM;
                  NUMBER_RULE `!q n:num. q * q divides n ==> q divides n`];
    UNDISCH_TAC `coprime(j:num,n)` THEN CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product of the Dirichlet series of a newform with character c,  *)
(* where the series converges absolutely: the factors are                    *)
(* 1 / (1 - a(p) p^-s + c(p) p^(k-1-2s)), and c(p) = 0 for p dividing n.     *)
(* ------------------------------------------------------------------------- *)

let HECKE_NEWFORMS_EULER_PRODUCT = prove
 (`!n k c f s.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN hecke_newforms k n /\ f IN modular_forms_character k n c /\
        real_summable (from 1)
          (\m. norm(qcoefficient (&1) f m / Cx(&m) cpow s))
        ==> ((\i. cproduct {p | prime p /\ p <= i}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             (c p * complex_zpow (Cx(&p)) (k - &1)) /
                             Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1) (\m. qcoefficient (&1) f m / Cx(&m) cpow s))
            sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_EIGENFORM_LEVEL_EULER_PRODUCT THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `qcoefficient (&1) f`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_HECKE_NEWFORMS]);;
