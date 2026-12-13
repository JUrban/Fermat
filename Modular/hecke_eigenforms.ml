(* ========================================================================= *)
(* Hecke eigenforms of level one, and the basis of eigenforms of the cusp    *)
(* forms.                                                                    *)
(*                                                                           *)
(* For an integer k,                                                         *)
(*                                                                           *)
(*   hecke_eigenforms k   is the set of the modular forms f of weight k and  *)
(*                        level one with qcoefficient (&1) f 1 = 1 that are  *)
(*                        eigenfunctions of all hecke_operator n k, n > 0:   *)
(*                        the normalized Hecke eigenforms.                   *)
(*                                                                           *)
(* It is a set of functions like modular_forms k G: membership depends only  *)
(* on the values on the upper half-plane (HECKE_EIGENFORMS_EQ), and the      *)
(* modules of Modular/modular_spaces.ml contain the functions                *)
(* RESTRICTION upper_halfplane f. Below, S_k is cusp_forms_module k          *)
(* (group_carrier modular_group), M_k is the module of all forms of weight   *)
(* k, T_n is hecke_operator n k and a_n(f) is qcoefficient (&1) f n.         *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HECKE_EIGENFORMS_BASIS: for every integer k the restrictions of the     *)
(*     normalized eigenforms that are cusp forms are a module_basis of S_k   *)
(*     (the spectral theorem for the Hecke operators on the cusp forms).     *)
(*     HECKE_EIGENFORMS_ORTHOGONAL_BASIS adds the coordinates of an element  *)
(*     x in this basis: petersson_product k x g / petersson_product k g g.   *)
(*   HAS_SIZE_HECKE_EIGENFORMS_CUSP_FORMS, CARD_HECKE_EIGENFORMS_CUSP_FORMS: *)
(*     their number is the dimension of S_k, which for a natural number k is *)
(*     given by the dimension formula.                                       *)
(*   CUSP_FORMS_HECKE_EIGENBASIS, HECKE_EIGENFORMS_EXPANSION,                *)
(*   HECKE_EIGENFORMS_EXPANSION_UNIQUE: the same in terms of functions.      *)
(*     There is a finite set b of normalized cuspidal eigenforms, no two of  *)
(*     which agree on the upper half-plane, pairwise orthogonal and with     *)
(*     real coefficients, such that every cusp form f is on the upper        *)
(*     half-plane the sum over g in b of                                     *)
(*     (petersson_product k f g / petersson_product k g g) g, the            *)
(*     coefficients of such a sum are unique, and every normalized cuspidal  *)
(*     eigenform agrees on the upper half-plane with a member of b.          *)
(*   HECKE_EIGENFORMS_MULTIPLICITY_ONE: two normalized eigenforms with the   *)
(*     same a_n for all n > 0 agree on the upper half-plane.                 *)
(*     HECKE_EIGENSPACE_MULTIPLICITY_ONE: common eigenfunctions of the T_n   *)
(*     with the same eigenvalues are proportional.                           *)
(*     HECKE_EIGENFORMS_NORMALIZE: a common eigenfunction f of all T_n that  *)
(*     is not 0 has a_1(f) not 0 (if k is not 0 or f is a cusp form), and    *)
(*     f / a_1(f) is a normalized eigenform.                                 *)
(*   IN_HECKE_EIGENFORMS, HECKE_EIGENFORMS_QCOEFFICIENT_MUL, _PRIME_POWER,   *)
(*   _PRODUCT, _REAL: T_n f = a_n(f) f for a normalized eigenform f, and the *)
(*     a_n(f) are multiplicative, satisfy the recursion for prime powers and *)
(*     the product formula, and are real if f is a cusp form.                *)
(*   MODULAR_DISCRIMINANT_HECKE_EIGENFORM, EISENSTEIN_E_HECKE_EIGENFORM: the *)
(*     discriminant is a normalized eigenform of weight 12, and so is        *)
(*     -(B_k / (2 k)) E_k of even weight k >= 4.                             *)
(*   HECKE_EIGENFORMS_EISENSTEIN_E, HECKE_EIGENFORMS_BASIS_MODULAR_FORMS:    *)
(*     for even k >= 4 this multiple of E_k is the only normalized eigenform *)
(*     that is not a cusp form, and the restrictions of all normalized       *)
(*     eigenforms are a module_basis of M_k.                                 *)
(*   HECKE_EIGENFORMS_EQ_EMPTY: there are normalized eigenforms of weight k  *)
(*     iff k is even and k >= 4. HECKE_EIGENFORMS_WEIGHT_TWELVE,             *)
(*     HECKE_EIGENFORMS_DISCRIMINANT_MUL_EISENSTEIN: the only cuspidal one   *)
(*     of weight 12 is the discriminant, and of weight k = 16, 18, 20, 22,   *)
(*     26 the discriminant times E_(k - 12).                                 *)
(*   MODULE_HOMOMORPHISM_HECKE_OPERATOR,                                     *)
(*   MODULE_HOMOMORPHISM_HECKE_OPERATOR_CUSP_FORMS,                          *)
(*   HECKE_OPERATOR_RESTRICTION_COMMUTE: for n > 0 the map that takes f to   *)
(*     RESTRICTION upper_halfplane (T_n f) is an endomorphism of M_k and of  *)
(*     S_k, and these endomorphisms commute.                                 *)
(*                                                                           *)
(* General linear algebra used here, in the terms of Library/modules.ml      *)
(* (these theorems are in the library files named):                          *)
(*   MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR,                                *)
(*     MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE                     *)
(*     (Library/representations.ml): a set of pairwise commuting             *)
(*     endomorphisms of a finitely generated module over an algebraically    *)
(*     closed field has a common eigenvector, in every nonzero submodule     *)
(*     that all of them map into itself.                                     *)
(*   MODULE_INDEPENDENT_ORTHOGONAL, MODULE_ORTHOGONAL_PROJECTION,            *)
(*     MODULE_BASIS_ORTHOGONAL (Library/linear_algebra.ml): let p x y be     *)
(*     linear in x for every y in a set b of vectors, with p x y = 0 for     *)
(*     different x and y in b, and p y y not 0. Then b is linearly           *)
(*     independent. If b is finite and the scalars are a field, x minus the  *)
(*     sum over y in b of (p x y / p y y) y is annihilated by all the        *)
(*     functionals p _ y, and if 0 is the only vector that they all          *)
(*     annihilate, then b is a basis in which x has the coordinates          *)
(*     p x y / p y y.                                                        *)
(*   SUBMODULE_COMMON_KERNEL (Library/modules.ml): the common kernel of a    *)
(*     set of homomorphisms is a submodule.                                  *)
(*                                                                           *)
(* General facts about forms, used here:                                     *)
(*   MODULAR_FORMS_LEVEL_ONE_CONST, MODULAR_FORMS_LEVEL_ONE_EQ_QCOEFFICIENT  *)
(*     (Modular/modular_spaces.ml): a constant is a modular form of level    *)
(*     one and weight k only if k = 0 or the constant is 0, so a form of     *)
(*     level one and weight other than 0 is determined by its coefficients   *)
(*     a_n with n > 0 (a form whose a_n with n > 0 vanish is constant:       *)
(*     MODULAR_FORMS_QCOEFFICIENT_CONSTANT of Modular/modular_forms.ml).     *)
(*   GROUP_SUM_CUSP_FORMS_MODULE (Modular/modular_spaces.ml),                *)
(*     MODULE_HOMOMORPHISM_PETERSSON_PRODUCT: finite sums in S_k are         *)
(*     pointwise sums, and the Petersson product with a cusp form is a       *)
(*     homomorphism of S_k to the module of the scalars.                     *)
(*   HECKE_OPERATOR_RESTRICTION (Modular/hecke.ml): on the upper half-plane  *)
(*     T_n f depends only on the values of f there.                          *)
(*                                                                           *)
(* Method. The proof of the spectral theorem is the classical one. The cusp  *)
(* forms that are orthogonal, for the Petersson product, to all normalized   *)
(* cuspidal eigenforms are a submodule of S_k, which the T_n map into        *)
(* itself: they are self-adjoint (HECKE_OPERATOR_SELF_ADJOINT of             *)
(* Modular/hecke_adjoint.ml) and the eigenvalues a_n(g) are real. If this    *)
(* submodule were not 0, the commuting endomorphisms T_n would have a common *)
(* eigenvector v in it, because S_k is finitely generated and complex_ring   *)
(* is algebraically closed; then v / a_1(v) would be a normalized cuspidal   *)
(* eigenform, hence orthogonal to v, and v would be 0                        *)
(* (CUSP_FORMS_ORTHOGONAL_HECKE_EIGENFORMS). Different normalized cuspidal   *)
(* eigenforms are orthogonal (HECKE_EIGENFORMS_DISTINCT_ORTHOGONAL), so the  *)
(* general lemma on orthogonal families applies to them with                 *)
(* p = petersson_product k. For M_k the same lemma is applied with the       *)
(* functional that takes x to a_0(x) for the multiple of E_k, and with those *)
(* that take x to petersson_product (&k) (x - a_0(x) E_k) g for the cuspidal *)
(* eigenforms g. The common eigenvector is found by induction on the         *)
(* dimension, passing to an eigenspace of an endomorphism that is not a      *)
(* scalar (MODULE_ENDOMORPHISM_EIGENVECTOR of Library/representations.ml).   *)
(* That proof follows FLT/commoneigen.ml, and the statements about           *)
(* functions follow FLT/mf_eigenbasis.ml, restated for integer weights       *)
(* and for the modules of Library/modules.ml.                                *)
(* ========================================================================= *)

needs "Modular/hecke_adjoint.ml";;
needs "Modular/ramanujan.ml";;
needs "Modular/modular_spaces.ml";;
needs "Library/representations.ml";;
needs "Multivariate/complex_field.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Petersson product with a cusp form is a linear functional on the      *)
(* module of cusp forms.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_PETERSSON_PRODUCT = prove
 (`!k g. g IN cusp_forms k (group_carrier modular_group)
         ==> module_homomorphism complex_ring
              (cusp_forms_module k (group_carrier modular_group),
               ring_module complex_ring)
              (\f. petersson_product k f g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; CUSP_FORMS_MODULE;
              RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
              SUBSET_UNIV; IN_UNIV] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f1:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `f2:complex->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson_product k (\z. (f1:complex->complex) z + f2 z) g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `petersson_product k f1 g + petersson_product k f2 g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_LADD THEN
      ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
      BINOP_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
      SIMP_TAC[RESTRICTION]];
    X_GEN_TAC `c:complex` THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson_product k (\z. c * (f:complex->complex) z) g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `c * petersson_product k f g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_LMUL THEN
      ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
      AP_TERM_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
      SIMP_TAC[RESTRICTION]]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators as endomorphisms of the modules of forms. The value   *)
(* of T_n f on the upper half-plane depends only on the values of f there    *)
(* (HECKE_OPERATOR_RESTRICTION of Modular/hecke.ml), so the map that takes f *)
(* to RESTRICTION upper_halfplane (T_n f) acts on the modules of             *)
(* Modular/modular_spaces.ml, and these maps commute.                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_HECKE_OPERATOR = prove
 (`!n k. ~(n = 0)
         ==> module_homomorphism complex_ring
              (modular_forms_module k (group_carrier modular_group),
               modular_forms_module k (group_carrier modular_group))
              (\f. RESTRICTION upper_halfplane (hecke_operator n k f))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              MODULAR_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `hecke_operator n k (f:complex->complex)` THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_MODULAR_FORMS; RESTRICTION_EXTENSION;
                 HECKE_OPERATOR_RESTRICTION];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_RESTRICTION;
                 HECKE_OPERATOR_ADD; ETA_AX];
    X_GEN_TAC `c:complex` THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_RESTRICTION;
                 HECKE_OPERATOR_CMUL; ETA_AX]]);;

let MODULE_HOMOMORPHISM_HECKE_OPERATOR_CUSP_FORMS = prove
 (`!n k. ~(n = 0)
         ==> module_homomorphism complex_ring
              (cusp_forms_module k (group_carrier modular_group),
               cusp_forms_module k (group_carrier modular_group))
              (\f. RESTRICTION upper_halfplane (hecke_operator n k f))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `hecke_operator n k (f:complex->complex)` THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_CUSP_FORMS; RESTRICTION_EXTENSION;
                 HECKE_OPERATOR_RESTRICTION];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_RESTRICTION;
                 HECKE_OPERATOR_ADD; ETA_AX];
    X_GEN_TAC `c:complex` THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; HECKE_OPERATOR_RESTRICTION;
                 HECKE_OPERATOR_CMUL; ETA_AX]]);;

let HECKE_OPERATOR_RESTRICTION_COMMUTE = prove
 (`!m n k f.
        ~(m = 0) /\ ~(n = 0) /\
        f IN modular_forms k (group_carrier modular_group)
        ==> RESTRICTION upper_halfplane
             (hecke_operator m k
               (RESTRICTION upper_halfplane (hecke_operator n k f))) =
            RESTRICTION upper_halfplane
             (hecke_operator n k
               (RESTRICTION upper_halfplane (hecke_operator m k f)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_RESTRICTION] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_COMMUTE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The normalized Hecke eigenforms of weight k and level one. The eigenvalue *)
(* of T_n is the n-th coefficient, and the coefficients are multiplicative,  *)
(* satisfy the recursion for prime powers and, more generally, the product   *)
(* formula of the Hecke operators.                                           *)
(* ------------------------------------------------------------------------- *)

let hecke_eigenforms = new_definition
 `hecke_eigenforms k =
        {f | f IN modular_forms k (group_carrier modular_group) /\
             qcoefficient (&1) f 1 = Cx(&1) /\
             !n. ~(n = 0)
                 ==> ?c. !z. z IN upper_halfplane
                             ==> hecke_operator n k f z = c * f z}`;;

let IN_HECKE_EIGENFORMS = prove
 (`!k f. f IN hecke_eigenforms k <=>
         f IN modular_forms k (group_carrier modular_group) /\
         qcoefficient (&1) f 1 = Cx(&1) /\
         !n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n k f z = qcoefficient (&1) f n * f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_eigenforms; IN_ELIM_THM] THEN
  EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `lam:num->complex`))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `lam:num->complex`]
    HECKE_EIGENFORM_QCOEFFICIENT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_SMT_TAC[]);;

let HECKE_EIGENFORMS_IMP_MODULAR_FORMS = prove
 (`!k f. f IN hecke_eigenforms k
         ==> f IN modular_forms k (group_carrier modular_group)`,
  SIMP_TAC[IN_HECKE_EIGENFORMS]);;

let HECKE_EIGENFORMS_QCOEFFICIENT_1 = prove
 (`!k f. f IN hecke_eigenforms k ==> qcoefficient (&1) f 1 = Cx(&1)`,
  SIMP_TAC[IN_HECKE_EIGENFORMS]);;

let HECKE_OPERATOR_HECKE_EIGENFORMS = prove
 (`!n k f z.
        f IN hecke_eigenforms k /\ ~(n = 0) /\ z IN upper_halfplane
        ==> hecke_operator n k f z = qcoefficient (&1) f n * f z`,
  SIMP_TAC[IN_HECKE_EIGENFORMS]);;

let HECKE_EIGENFORMS_QCOEFFICIENT_MUL = prove
 (`!k f m n.
        f IN hecke_eigenforms k /\ coprime(m,n)
        ==> qcoefficient (&1) f (m * n) =
            qcoefficient (&1) f m * qcoefficient (&1) f n`,
  REWRITE_TAC[IN_HECKE_EIGENFORMS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `qcoefficient (&1) f`]
    HECKE_EIGENFORM_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[]);;

let HECKE_EIGENFORMS_QCOEFFICIENT_PRIME_POWER = prove
 (`!k f p r.
        f IN hecke_eigenforms k /\ prime p /\ 1 <= r
        ==> qcoefficient (&1) f (p EXP (r + 1)) =
            qcoefficient (&1) f p * qcoefficient (&1) f (p EXP r) -
            complex_zpow (Cx(&p)) (k - &1) *
            qcoefficient (&1) f (p EXP (r - 1))`,
  REWRITE_TAC[IN_HECKE_EIGENFORMS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `qcoefficient (&1) f`]
    HECKE_EIGENFORM_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[]);;

let HECKE_EIGENFORMS_QCOEFFICIENT_PRODUCT = prove
 (`!k f m n.
        f IN hecke_eigenforms k /\ ~(m = 0)
        ==> qcoefficient (&1) f m * qcoefficient (&1) f n =
            vsum {d | d divides m /\ d divides n}
                 (\d. complex_zpow (Cx(&d)) (k - &1) *
                      qcoefficient (&1) f ((m DIV d) * (n DIV d)))`,
  REWRITE_TAC[IN_HECKE_EIGENFORMS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `k:int`; `f:complex->complex`;
                `qcoefficient (&1) f m`]
    HECKE_OPERATOR_EIGENFUNCTION_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[hecke_coefficient] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Membership depends only on the values on the upper half-plane, and a      *)
(* normalized eigenform is not identically 0 there.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORMS_EQ = prove
 (`!k f f'.
        f IN hecke_eigenforms k /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN hecke_eigenforms k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_eigenforms; IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    SUBGOAL_THEN `qcoefficient (&1) f' = qcoefficient (&1) f`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`;
                  `f':complex->complex`; `z:complex`] HECKE_OPERATOR_EQ) THEN
    ASM_SIMP_TAC[]]);;

let RESTRICTION_IN_HECKE_EIGENFORMS = prove
 (`!k f. RESTRICTION upper_halfplane f IN hecke_eigenforms k <=>
         f IN hecke_eigenforms k`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HECKE_EIGENFORMS_EQ THENL
   [EXISTS_TAC `RESTRICTION upper_halfplane (f:complex->complex)`;
    EXISTS_TAC `f:complex->complex`] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let HECKE_EIGENFORMS_NONZERO = prove
 (`!k f. f IN hecke_eigenforms k
         ==> ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REWRITE_TAC[IN_HECKE_EIGENFORMS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`;
                 `f:complex->complex`] MODULAR_FORMS_EQ_0) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
  DISCH_THEN(MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[CX_INJ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Examples: the discriminant, and the Eisenstein series of even weight      *)
(* k >= 4 divided by its coefficient of index 1, which is -(2 k) / B_k.      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_HECKE_EIGENFORM = prove
 (`modular_discriminant IN hecke_eigenforms (&12)`,
  REWRITE_TAC[hecke_eigenforms; IN_ELIM_THM;
              MODULAR_DISCRIMINANT_MODULAR_FORM;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1] THEN
  MESON_TAC[HECKE_OPERATOR_MODULAR_DISCRIMINANT]);;

let EISENSTEIN_E_HECKE_EIGENFORM = prove
 (`!k. EVEN k /\ 4 <= k
       ==> (\z. Cx(--(bernoulli k (&0)) / (&2 * &k)) * eisenstein_e k z) IN
           hecke_eigenforms (&k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_eigenforms; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
    ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; ETA_AX];
    MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                   `Cx(--(bernoulli k (&0)) / (&2 * &k))`;
                   `eisenstein_e k`; `1`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; ARITH_EQ; DIVISOR_SUM_1] THEN
    REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; CX_INJ] THEN
    SUBGOAL_THEN `~(bernoulli k (&0) = &0) /\ ~(&k = &0)` MP_TAC THENL
     [REWRITE_TAC[BERNOULLI_NUMBER_EQ_0; REAL_OF_NUM_EQ; GSYM NOT_EVEN] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      CONV_TAC REAL_FIELD];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXISTS_TAC `Cx(&(divisor_sum (k - 1) n))` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_CMUL; HECKE_OPERATOR_EISENSTEIN_E;
                 ARITH_RULE `4 <= k ==> 1 <= k`; ETA_AX] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Normalization. For a common eigenfunction f of the T_n the coefficient    *)
(* a_n(f) is the eigenvalue times a_1(f). So if a_1(f) = 0, then f is        *)
(* constant on the upper half-plane, hence 0 unless the weight is 0, where   *)
(* the constants are eigenfunctions (and the only cusp form is 0).           *)
(* Otherwise f / a_1(f) is a normalized eigenform.                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFUNCTION_QCOEFFICIENT = prove
 (`!n k f c.
        ~(n = 0) /\ f IN modular_forms k (group_carrier modular_group) /\
        (!z. z IN upper_halfplane ==> hecke_operator n k f z = c * f z)
        ==> qcoefficient (&1) f n = c * qcoefficient (&1) f 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`; `c:complex`]
    HECKE_OPERATOR_EIGENFUNCTION_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
  REWRITE_TAC[HECKE_COEFFICIENT_AT_1]);;

let HECKE_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) /\
         (~(k = &0) \/ f IN cusp_forms k (group_carrier modular_group)) /\
         (!n. ~(n = 0)
              ==> ?c. !z. z IN upper_halfplane
                          ==> hecke_operator n k f z = c * f z) /\
         ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
         ==> ~(qcoefficient (&1) f 1 = Cx(&0))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `k:int = &0` THENL
   [ASM_REWRITE_TAC[CUSP_FORMS_WEIGHT_ZERO] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:int`; `f:complex->complex`; `\z:complex. Cx(&0)`]
    MODULAR_FORMS_LEVEL_ONE_EQ_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[MODULAR_FORMS_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`; `c:complex`]
    HECKE_EIGENFUNCTION_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]);;

let HECKE_EIGENFORMS_NORMALIZE = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) /\
         (~(k = &0) \/ f IN cusp_forms k (group_carrier modular_group)) /\
         (!n. ~(n = 0)
              ==> ?c. !z. z IN upper_halfplane
                          ==> hecke_operator n k f z = c * f z) /\
         ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
         ==> (\z. f z / qcoefficient (&1) f 1) IN hecke_eigenforms k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    HECKE_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1 o CONJUNCT2) o check (is_conj o concl)) THEN
  ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `a / b:complex = inv b * a`] THEN
  REWRITE_TAC[hecke_eigenforms; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CMUL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`;
                   `inv(qcoefficient (&1) f 1)`;
                   `f:complex->complex`; `1`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; COMPLEX_MUL_LINV];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_CMUL] THEN CONV_TAC COMPLEX_RING]);;

let HECKE_EIGENFUNCTION_MULTIPLE = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) /\
         (~(k = &0) \/ f IN cusp_forms k (group_carrier modular_group)) /\
         (!n. ~(n = 0)
              ==> ?c. !z. z IN upper_halfplane
                          ==> hecke_operator n k f z = c * f z) /\
         ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
         ==> ?g. g IN hecke_eigenforms k /\
                 !z. z IN upper_halfplane
                     ==> f z = qcoefficient (&1) f 1 * g z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `\z. (f:complex->complex) z / qcoefficient (&1) f 1` THEN
  ASM_SIMP_TAC[HECKE_EIGENFORMS_NORMALIZE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    HECKE_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Multiplicity one. There are no normalized eigenforms of weight 0, and in  *)
(* the other weights a form is determined by its coefficients of positive    *)
(* index. More generally, the common eigenspaces of the Hecke operators are  *)
(* at most one-dimensional.                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORMS_WEIGHT_ZERO = prove
 (`hecke_eigenforms (&0) = {}`,
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_HECKE_EIGENFORMS;
              MODULAR_FORMS_WEIGHT_ZERO] THEN
  X_GEN_TAC `f:complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:complex`)
    (MP_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f = qcoefficient (&1) (\z:complex. c:complex)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; ARITH_EQ; CX_INJ] THEN
    REAL_ARITH_TAC]);;

let HECKE_EIGENFORMS_MULTIPLICITY_ONE = prove
 (`!k f g.
        f IN hecke_eigenforms k /\ g IN hecke_eigenforms k /\
        (!n. ~(n = 0) ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `k:int = &0` THEN
  ASM_REWRITE_TAC[HECKE_EIGENFORMS_WEIGHT_ZERO; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_EQ_QCOEFFICIENT THEN
  EXISTS_TAC `k:int` THEN
  ASM_SIMP_TAC[HECKE_EIGENFORMS_IMP_MODULAR_FORMS]);;

let HECKE_EIGENSPACE_MULTIPLICITY_ONE = prove
 (`!k f g lam.
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (~(k = &0) \/ g IN cusp_forms k (group_carrier modular_group)) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n k f z = lam n * f z) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n k g z = lam n * g z) /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0))
        ==> ?c. !z. z IN upper_halfplane ==> f z = c * g z`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `k:int = &0` THENL
   [ASM_REWRITE_TAC[CUSP_FORMS_WEIGHT_ZERO] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `qcoefficient (&1) f 1 / qcoefficient (&1) g 1` THEN
  MP_TAC(SPECL [`k:int`; `g:complex->complex`]
    HECKE_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `\z. qcoefficient (&1) g 1 * (f:complex->complex) z`;
    `\z. qcoefficient (&1) f 1 * (g:complex->complex) z`]
   MODULAR_FORMS_LEVEL_ONE_EQ_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CMUL] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`;
                  `(lam:num->complex) n`]
      HECKE_EIGENFUNCTION_QCOEFFICIENT) THEN
    MP_TAC(SPECL [`n:num`; `k:int`; `g:complex->complex`;
                  `(lam:num->complex) n`]
      HECKE_EIGENFUNCTION_QCOEFFICIENT) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(qcoefficient (&1) g 1 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson product. Normalized cuspidal eigenforms that differ on the  *)
(* upper half-plane are orthogonal, their coefficients are real, and the     *)
(* product of T_n f with an eigenform g is a_n(g) times that of f with g.    *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_HECKE_EIGENFORMS = prove
 (`!k f g.
        f IN hecke_eigenforms k /\ g IN hecke_eigenforms k /\
        f IN cusp_forms k (group_carrier modular_group) /\
        g IN cusp_forms k (group_carrier modular_group) /\
        ~(!z. z IN upper_halfplane ==> f z = g z)
        ==> petersson_product k f g = Cx(&0)`,
  REWRITE_TAC[IN_HECKE_EIGENFORMS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HECKE_EIGENFORMS_DISTINCT_ORTHOGONAL THEN
  MAP_EVERY EXISTS_TAC [`qcoefficient (&1) f`; `qcoefficient (&1) g`] THEN
  ASM_SIMP_TAC[]);;

let HECKE_EIGENFORMS_QCOEFFICIENT_REAL = prove
 (`!k f n.
        f IN hecke_eigenforms k /\
        f IN cusp_forms k (group_carrier modular_group)
        ==> real(qcoefficient (&1) f n)`,
  REWRITE_TAC[IN_HECKE_EIGENFORMS] THEN REPEAT STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC HECKE_EIGENFORM_QCOEFFICIENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `qcoefficient (&1) f`] THEN
  ASM_SIMP_TAC[]);;

let PETERSSON_PRODUCT_HECKE_OPERATOR_EIGENFORM = prove
 (`!n k f g.
        ~(n = 0) /\
        f IN cusp_forms k (group_carrier modular_group) /\
        g IN hecke_eigenforms k /\
        g IN cusp_forms k (group_carrier modular_group)
        ==> petersson_product k (hecke_operator n k f) g =
            qcoefficient (&1) g n * petersson_product k f g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_SELF_ADJOINT] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product k f (\z. qcoefficient (&1) g n * g z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_HECKE_EIGENFORMS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `qcoefficient (&1) g n`; `f:complex->complex`;
                `g:complex->complex`] PETERSSON_PRODUCT_RMUL) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN DISCH_THEN(K ALL_TAC) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_CNJ] THEN
  MATCH_MP_TAC HECKE_EIGENFORMS_QCOEFFICIENT_REAL THEN
  EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A cusp form that is orthogonal to all normalized cuspidal eigenforms is 0 *)
(* on the upper half-plane. These cusp forms are a submodule that the Hecke  *)
(* operators map into itself; a common eigenvector in it could be            *)
(* normalized, and would then be orthogonal to itself.                       *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_ORTHOGONAL_HECKE_EIGENFORMS = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group) /\
         (!g. g IN hecke_eigenforms k /\
              g IN cusp_forms k (group_carrier modular_group)
              ==> petersson_product k f g = Cx(&0))
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC
   `u = {x | x IN group_carrier
                 (FST(cusp_forms_module k (group_carrier modular_group))) /\
             !g. g IN hecke_eigenforms k /\
                 g IN cusp_forms k (group_carrier modular_group)
                 ==> petersson_product k x g = Cx(&0)}` THEN
  SUBGOAL_THEN
   `submodule complex_ring
     (cusp_forms_module k (group_carrier modular_group)) u`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `cusp_forms_module k (group_carrier modular_group)`;
      `ring_module complex_ring`;
      `{(\x. petersson_product k x g) | g |
        g IN hecke_eigenforms k /\
        g IN cusp_forms k (group_carrier modular_group)}`]
     SUBMODULE_COMMON_KERNEL) THEN
    REWRITE_TAC[MODULE_CUSP_FORMS_MODULE; MODULE_RING_MODULE] THEN
    REWRITE_TAC[FORALL_IN_GSPEC; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_PETERSSON_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN u <=>
        x IN cusp_forms k (group_carrier modular_group) /\
        x IN EXTENSIONAL upper_halfplane /\
        !g. g IN hecke_eigenforms k /\
            g IN cusp_forms k (group_carrier modular_group)
            ==> petersson_product k x g = Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    SIMP_TAC[IN_ELIM_THM; CARRIER_CUSP_FORMS_MODULE; SUBSET_REFL; IN_INTER;
             CONJ_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `cusp_forms_module k (group_carrier modular_group)`;
    `{(\x. RESTRICTION upper_halfplane (hecke_operator n k x)) | n |
      ~(n = 0)}`;
    `u:(complex->complex)->bool`]
   MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  MODULE_CUSP_FORMS_MODULE] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
    REWRITE_TAC[CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION_SHIFT];
    DISCH_THEN(MP_TAC o
      SPEC `RESTRICTION upper_halfplane (f:complex->complex)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_SING; CUSP_FORMS_MODULE; RESTRICTION_EXTENSION;
                    RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
      ASM_SIMP_TAC[SUBSET_REFL; RESTRICTION];
      X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `petersson_product k f g` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION]];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_HECKE_OPERATOR_CUSP_FORMS] THEN
    X_GEN_TAC `x:complex->complex` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_EQ THEN
      EXISTS_TAC `hecke_operator n k (x:complex->complex)` THEN
      ASM_SIMP_TAC[SUBSET_REFL; RESTRICTION; HECKE_OPERATOR_CUSP_FORMS];
      X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `petersson_product k (hecke_operator n k x) g` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION];
        ASM_SIMP_TAC[PETERSSON_PRODUCT_HECKE_OPERATOR_EIGENFORM;
                     COMPLEX_MUL_RZERO]]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN X_GEN_TAC `x:complex->complex` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_OPERATOR_RESTRICTION_COMMUTE THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  REWRITE_TAC[CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV;
              RESTRICTION_EXTENSION; NOT_EXISTS_THM] THEN
  X_GEN_TAC `v:complex->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(!z. z IN upper_halfplane ==> v z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(v = RESTRICTION upper_halfplane (\z. Cx(&0)))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `v = RESTRICTION upper_halfplane (v:complex->complex)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
      ASM_REWRITE_TAC[RESTRICTION_EXTENSION]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `v:complex->complex`]
    HECKE_EIGENFORMS_NORMALIZE) THEN
  MP_TAC(SPECL [`k:int`; `v:complex->complex`]
    HECKE_EIGENFUNCTION_QCOEFFICIENT_1_NONZERO) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. (v:complex->complex) z / qcoefficient (&1) v 1) =
    (\z. inv(qcoefficient (&1) v 1) * v z)`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; complex_div; COMPLEX_MUL_SYM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\z. inv(qcoefficient (&1) v 1) * (v:complex->complex) z` o
   check (fun th -> is_forall(concl th) &&
     free_in `v:complex->complex` (concl th) &&
     can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "petersson_product")) (concl th))) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CMUL] THEN
  MP_TAC(SPECL [`k:int`; `inv(qcoefficient (&1) v 1)`; `v:complex->complex`;
                `v:complex->complex`] PETERSSON_PRODUCT_RMUL) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[COMPLEX_ENTIRE; CNJ_EQ_0; COMPLEX_INV_EQ_0;
               PETERSSON_PRODUCT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The basis of eigenforms: the restrictions to the upper half-plane of the  *)
(* normalized eigenforms that are cusp forms are a basis of the module of    *)
(* the cusp forms, and the coordinates of x in it are the quotients of the   *)
(* Petersson products of x with g and of g with g. Their number is the       *)
(* dimension of the module.                                                  *)
(* ------------------------------------------------------------------------- *)

let IN_RESTRICTION_HECKE_EIGENFORMS_CUSP_FORMS = prove
 (`!k x. x IN {RESTRICTION upper_halfplane f |
               f IN hecke_eigenforms k /\
               f IN cusp_forms k (group_carrier modular_group)} <=>
         x IN hecke_eigenforms k /\
         x IN cusp_forms k (group_carrier modular_group) /\
         x IN EXTENSIONAL upper_halfplane`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_HECKE_EIGENFORMS;
                    RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[SUBSET_REFL; RESTRICTION];
    STRIP_TAC THEN EXISTS_TAC `x:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

let HECKE_EIGENFORMS_ORTHOGONAL_BASIS = prove
 (`!k. module_basis complex_ring
        (cusp_forms_module k (group_carrier modular_group))
        {RESTRICTION upper_halfplane f |
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)} /\
       !x. x IN group_carrier
                 (FST(cusp_forms_module k (group_carrier modular_group)))
           ==> x = group_sum
                    (FST(cusp_forms_module k (group_carrier modular_group)))
                    {RESTRICTION upper_halfplane f |
                     f IN hecke_eigenforms k /\
                     f IN cusp_forms k (group_carrier modular_group)}
                    (\g. SND(cusp_forms_module k (group_carrier modular_group))
                          (petersson_product k x g / petersson_product k g g)
                          g)`,
  GEN_TAC THEN
  MP_TAC(SPEC `k:int` IN_RESTRICTION_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane f |
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `cusp_forms_module k (group_carrier modular_group)`;
    `petersson_product k`; `b:(complex->complex)->bool`]
   MODULE_BASIS_ORTHOGONAL) THEN
  REWRITE_TAC[COMPLEX_RING_DIV; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE] THEN
  SIMP_TAC[CARRIER_CUSP_FORMS_MODULE; SUBSET_REFL; IN_INTER] THEN
  MATCH_MP_TAC(TAUT
   `(b /\ c /\ d /\ e) /\ (b /\ c /\ d /\ e ==> a) /\ f
    ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_INTER];
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PETERSSON_PRODUCT; ETA_AX];
    MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_HECKE_EIGENFORMS THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(x:complex->complex = y)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:complex->complex` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_EQ_0] THEN
    MATCH_MP_TAC HECKE_EIGENFORMS_NONZERO THEN ASM_MESON_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `FST(cusp_forms_module k (group_carrier modular_group))`;
      `SND(cusp_forms_module k (group_carrier modular_group))`;
      `b:(complex->complex)->bool`] MODULE_INDEPENDENT_CARD_LE_DIMENSION) THEN
    REWRITE_TAC[PAIR; FIELD_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
      REWRITE_TAC[CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION_SHIFT];
      MATCH_MP_TAC MODULE_INDEPENDENT_ORTHOGONAL THEN
      EXISTS_TAC `petersson_product k` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE;
                   CARRIER_CUSP_FORMS_MODULE; SUBSET_REFL;
                   COMPLEX_RING_CLAUSES]];
    X_GEN_TAC `x:complex->complex` THEN STRIP_TAC THEN
    REWRITE_TAC[CUSP_FORMS_MODULE] THEN
    SUBGOAL_THEN `x = RESTRICTION upper_halfplane (x:complex->complex)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    MATCH_MP_TAC CUSP_FORMS_ORTHOGONAL_HECKE_EIGENFORMS THEN
    EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson_product k x (RESTRICTION upper_halfplane g)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_HECKE_EIGENFORMS;
                      RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `g:complex->complex` THEN
      ASM_SIMP_TAC[SUBSET_REFL; RESTRICTION]]]);;

let HECKE_EIGENFORMS_BASIS = prove
 (`!k. module_basis complex_ring
        (cusp_forms_module k (group_carrier modular_group))
        {RESTRICTION upper_halfplane f |
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)}`,
  REWRITE_TAC[HECKE_EIGENFORMS_ORTHOGONAL_BASIS]);;

let HAS_SIZE_HECKE_EIGENFORMS_CUSP_FORMS = prove
 (`!k. {RESTRICTION upper_halfplane f |
        f IN hecke_eigenforms k /\
        f IN cusp_forms k (group_carrier modular_group)} HAS_SIZE
       module_dimension complex_ring
        (cusp_forms_module k (group_carrier modular_group))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_FREE_MODULE_DIMENSION THEN
  REWRITE_TAC[MODULE_CUSP_FORMS_MODULE; HECKE_EIGENFORMS_BASIS;
              CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION_SHIFT;
              COMPLEX_RING_CLAUSES; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let FINITE_HECKE_EIGENFORMS_CUSP_FORMS = prove
 (`!k. FINITE {RESTRICTION upper_halfplane f |
               f IN hecke_eigenforms k /\
               f IN cusp_forms k (group_carrier modular_group)}`,
  MESON_TAC[HAS_SIZE_HECKE_EIGENFORMS_CUSP_FORMS; HAS_SIZE]);;

let CARD_HECKE_EIGENFORMS_CUSP_FORMS = prove
 (`!k. CARD {RESTRICTION upper_halfplane f |
             f IN hecke_eigenforms (&k) /\
             f IN cusp_forms (&k) (group_carrier modular_group)} =
       (if ODD k then 0
        else if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1) - 1`,
  GEN_TAC THEN MP_TAC(SPEC `&k:int` HAS_SIZE_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  REWRITE_TAC[CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION] THEN
  SIMP_TAC[HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* The same in terms of functions: every cusp form is, on the upper          *)
(* half-plane, a linear combination of the eigenforms of the basis, with the *)
(* coefficients given by the Petersson products, and these coefficients are  *)
(* unique.                                                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORMS_EXPANSION = prove
 (`!k f z.
        f IN cusp_forms k (group_carrier modular_group) /\
        z IN upper_halfplane
        ==> f z =
            vsum {RESTRICTION upper_halfplane h |
                  h IN hecke_eigenforms k /\
                  h IN cusp_forms k (group_carrier modular_group)}
                 (\g. petersson_product k f g / petersson_product k g g *
                      g z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `RESTRICTION upper_halfplane (f:complex->complex)`
   (CONJUNCT2(SPEC `k:int` HECKE_EIGENFORMS_ORTHOGONAL_BASIS))) THEN
  ASM_SIMP_TAC[IN_CUSP_FORMS_MODULE] THEN
  MP_TAC(SPEC `k:int` FINITE_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  MP_TAC(SPEC `k:int` IN_RESTRICTION_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane f |
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)}` THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_sum")) (concl th))) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_CUSP_FORMS_MODULE o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
    REWRITE_TAC[last(CONJUNCTS CUSP_FORMS_MODULE)] THEN
    MATCH_MP_TAC IN_CUSP_FORMS_MODULE THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CUSP_FORMS_MODULE; RESTRICTION_DEFINED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION]);;

let HECKE_EIGENFORMS_INDEPENDENT = prove
 (`!k c. (!z. z IN upper_halfplane
              ==> vsum {RESTRICTION upper_halfplane h |
                        h IN hecke_eigenforms k /\
                        h IN cusp_forms k (group_carrier modular_group)}
                       (\g. c g * g z) = Cx(&0))
         ==> !g. g IN {RESTRICTION upper_halfplane h |
                       h IN hecke_eigenforms k /\
                       h IN cusp_forms k (group_carrier modular_group)}
                 ==> c g = Cx(&0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `k:int` HECKE_EIGENFORMS_BASIS) THEN
  MP_TAC(SPEC `k:int` FINITE_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  MP_TAC(SPEC `k:int` IN_RESTRICTION_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane f |
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)}` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBST1_TAC(SYM(ISPEC `cusp_forms_module k (group_carrier modular_group)`
    PAIR)) THEN
  REWRITE_TAC[module_basis; module_independent] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`b:(complex->complex)->bool`; `c:(complex->complex)->complex`] o
   CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MATCH_MP_TAC th) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_CUSP_FORMS_MODULE o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
    REWRITE_TAC[last(CONJUNCTS CUSP_FORMS_MODULE)] THEN
    MATCH_MP_TAC IN_CUSP_FORMS_MODULE THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED]);;

let HECKE_EIGENFORMS_EXPANSION_UNIQUE = prove
 (`!k f c.
        (!z. z IN upper_halfplane
             ==> f z =
                 vsum {RESTRICTION upper_halfplane h |
                       h IN hecke_eigenforms k /\
                       h IN cusp_forms k (group_carrier modular_group)}
                      (\g. c g * g z))
        ==> !g. g IN {RESTRICTION upper_halfplane h |
                      h IN hecke_eigenforms k /\
                      h IN cusp_forms k (group_carrier modular_group)}
                ==> c g = petersson_product k f g / petersson_product k g g`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:int`; `f:complex->complex`]
    HECKE_EIGENFORMS_EXPANSION) THEN
  MP_TAC(ISPECL
   [`k:int`;
    `\g. (c:(complex->complex)->complex) g -
         petersson_product k f g / petersson_product k g g`]
   HECKE_EIGENFORMS_INDEPENDENT) THEN
  MP_TAC(SPEC `k:int` FINITE_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  MP_TAC(SPEC `k:int` IN_RESTRICTION_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane f |
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)}` THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_imp(concl th) && is_forall(lhand(concl th)))) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB] THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN
  SUBGOAL_THEN `f IN cusp_forms k (group_carrier modular_group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC
     `\z. vsum b (\g. (c:(complex->complex)->complex) g * g z)` THEN
    ASM_SIMP_TAC[SUBSET_REFL] THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let CUSP_FORMS_HECKE_EIGENBASIS = prove
 (`!k. ?b. FINITE b /\
           CARD b =
           module_dimension complex_ring
            (cusp_forms_module k (group_carrier modular_group)) /\
           (!g. g IN b
                ==> g IN hecke_eigenforms k /\
                    g IN cusp_forms k (group_carrier modular_group)) /\
           (!g h. g IN b /\ h IN b /\
                  (!z. z IN upper_halfplane ==> g z = h z)
                  ==> g = h) /\
           (!g h. g IN b /\ h IN b /\ ~(g = h)
                  ==> petersson_product k g h = Cx(&0)) /\
           (!g n. g IN b ==> real(qcoefficient (&1) g n)) /\
           (!h. h IN hecke_eigenforms k /\
                h IN cusp_forms k (group_carrier modular_group)
                ==> ?g. g IN b /\ !z. z IN upper_halfplane ==> h z = g z) /\
           (!f z. f IN cusp_forms k (group_carrier modular_group) /\
                  z IN upper_halfplane
                  ==> f z =
                      vsum b (\g. petersson_product k f g /
                                  petersson_product k g g * g z)) /\
           (!f c. (!z. z IN upper_halfplane
                       ==> f z = vsum b (\g. c g * g z))
                  ==> !g. g IN b
                          ==> c g = petersson_product k f g /
                                    petersson_product k g g)`,
  GEN_TAC THEN
  EXISTS_TAC
   `{RESTRICTION upper_halfplane f |
     f IN hecke_eigenforms k /\
     f IN cusp_forms k (group_carrier modular_group)}` THEN
  REWRITE_TAC[FINITE_HECKE_EIGENFORMS_CUSP_FORMS; HECKE_EIGENFORMS_EXPANSION;
              HECKE_EIGENFORMS_EXPANSION_UNIQUE] THEN
  MP_TAC(SPEC `k:int` HAS_SIZE_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  MP_TAC(SPEC `k:int` IN_RESTRICTION_HECKE_EIGENFORMS_CUSP_FORMS) THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane f |
         f IN hecke_eigenforms k /\
         f IN cusp_forms k (group_carrier modular_group)}` THEN
  DISCH_TAC THEN SIMP_TAC[HAS_SIZE] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_HECKE_EIGENFORMS THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(g:complex->complex = h)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_EIGENFORMS_QCOEFFICIENT_REAL THEN
    EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION upper_halfplane (h:complex->complex)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_HECKE_EIGENFORMS; RESTRICTION_IN_EXTENSIONAL;
                 RESTRICTION] THEN
    MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `h:complex->complex` THEN
    ASM_SIMP_TAC[SUBSET_REFL; RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Eigenforms that are not cusp forms. If a_0(f) is not 0, comparing the     *)
(* coefficients of index 0 of T_n f and of a_n(f) f gives a_n(f) as the sum  *)
(* of the powers d^(k-1) of the divisors d of n. So there is at most one     *)
(* normalized eigenform of weight k that is not a cusp form, and for even    *)
(* k >= 4 it is the multiple of the Eisenstein series.                       *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORMS_QCOEFFICIENT_NONCUSP = prove
 (`!k f n.
        f IN hecke_eigenforms k /\
        ~(f IN cusp_forms k (group_carrier modular_group)) /\ ~(n = 0)
        ==> qcoefficient (&1) f n =
            vsum {d | d divides n} (\d. complex_zpow (Cx(&d)) (k - &1))`,
  REWRITE_TAC[IN_HECKE_EIGENFORMS; CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`;
                `qcoefficient (&1) f n`]
    HECKE_OPERATOR_EIGENFUNCTION_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_SIMP_TAC[HECKE_COEFFICIENT_AT_0] THEN
  REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN ASM_SMT_TAC[]);;

let HECKE_EIGENFORMS_NONCUSP_UNIQUE = prove
 (`!k f g.
        f IN hecke_eigenforms k /\ g IN hecke_eigenforms k /\
        ~(f IN cusp_forms k (group_carrier modular_group)) /\
        ~(g IN cusp_forms k (group_carrier modular_group))
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_EIGENFORMS_MULTIPLICITY_ONE THEN
  EXISTS_TAC `k:int` THEN
  ASM_SIMP_TAC[HECKE_EIGENFORMS_QCOEFFICIENT_NONCUSP]);;

let HECKE_EIGENFORMS_EISENSTEIN_E = prove
 (`!k f. EVEN k /\ 4 <= k
         ==> (f IN hecke_eigenforms (&k) /\
              ~(f IN cusp_forms (&k) (group_carrier modular_group)) <=>
              !z. z IN upper_halfplane
                  ==> f z = Cx(--(bernoulli k (&0)) / (&2 * &k)) *
                            eisenstein_e k z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `g = \z. Cx(--(bernoulli k (&0)) / (&2 * &k)) * eisenstein_e k z` THEN
  SUBGOAL_THEN
   `g IN hecke_eigenforms (&k) /\
    ~(g IN cusp_forms (&k) (group_carrier modular_group))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "g" THEN ASM_SIMP_TAC[EISENSTEIN_E_HECKE_EIGENFORM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      CUSP_FORMS_QCOEFFICIENT_0)) THEN
    REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                   `Cx(--(bernoulli k (&0)) / (&2 * &k))`;
                   `eisenstein_e k`; `0`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; COMPLEX_MUL_RID; CX_INJ] THEN
    SUBGOAL_THEN `~(bernoulli k (&0) = &0) /\ ~(&k = &0)` MP_TAC THENL
     [REWRITE_TAC[BERNOULLI_NUMBER_EQ_0; REAL_OF_NUM_EQ; GSYM NOT_EVEN] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
         ==> f z = Cx(--(bernoulli k (&0)) / (&2 * &k)) * eisenstein_e k z) <=>
    (!z. z IN upper_halfplane ==> (f:complex->complex) z = g z)`
  SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC HECKE_EIGENFORMS_NONCUSP_UNIQUE THEN
    EXISTS_TAC `&k:int` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_EIGENFORMS_EQ THEN
      EXISTS_TAC `g:complex->complex` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      UNDISCH_TAC `~(g IN cusp_forms (&k) (group_carrier modular_group))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORMS_EQ THEN
      EXISTS_TAC `f:complex->complex` THEN ASM_SIMP_TAC[SUBSET_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* For even k >= 4 the restrictions of all normalized eigenforms are a basis *)
(* of the module of the modular forms of weight k. The lemma on orthogonal   *)
(* families is applied with the coefficient of index 0 as the functional for *)
(* the multiple of the Eisenstein series, and for a cuspidal eigenform g     *)
(* with the Petersson product of the cusp form x - a_0(x) E_k with g.        *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_CUSP_PART = prove
 (`!k y. EVEN k /\ 4 <= k /\
         y IN cusp_forms (&k) (group_carrier modular_group)
         ==> module_homomorphism complex_ring
              (modular_forms_module (&k) (group_carrier modular_group),
               ring_module complex_ring)
              (\x. petersson_product (&k)
                    (\z. x z - qcoefficient (&1) x 0 * eisenstein_e k z) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN modular_forms (&k) (group_carrier modular_group)
        ==> (\z. f z - qcoefficient (&1) f 0 * eisenstein_e k z) IN
            cusp_forms (&k) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN
    SUBGOAL_THEN
     `(\z. qcoefficient (&1) f 0 * eisenstein_e k z) IN
      modular_forms (&k) (group_carrier modular_group)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
      ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                     `f:complex->complex`;
                     `\z. qcoefficient (&1) f 0 * eisenstein_e k z`]
        MODULAR_FORMS_SUB) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                     `f:complex->complex`;
                     `\z. qcoefficient (&1) f 0 * eisenstein_e k z`; `0`]
        QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                     `qcoefficient (&1) f 0`; `eisenstein_e k`; `0`]
        QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              MODULAR_FORMS_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_UNIV] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[QCOEFFICIENT_RESTRICTION_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [X_GEN_TAC `f1:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `f2:complex->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
       (\z. RESTRICTION upper_halfplane f1 z +
            RESTRICTION upper_halfplane f2 z) 0 =
      qcoefficient (&1) f1 0 + qcoefficient (&1) f2 0`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `qcoefficient (&1) (\z. (f1:complex->complex) z + f2 z) 0` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        SIMP_TAC[RESTRICTION];
        MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_ADD THEN
        ASM_MESON_TAC[MODULAR_GROUP_GENERATORS]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `petersson_product (&k)
       (\z. (\z. f1 z - qcoefficient (&1) f1 0 * eisenstein_e k z) z +
            (\z. f2 z - qcoefficient (&1) f2 0 * eisenstein_e k z) z) y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_LADD o
      lhand o snd) THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
    BINOP_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
    SIMP_TAC[RESTRICTION];
    X_GEN_TAC `c:complex` THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. c * RESTRICTION upper_halfplane f z) 0 =
      c * qcoefficient (&1) f 0`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `qcoefficient (&1) (\z. c * (f:complex->complex) z) 0` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        SIMP_TAC[RESTRICTION];
        MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
        ASM_MESON_TAC[MODULAR_GROUP_GENERATORS]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `petersson_product (&k)
       (\z. c * (\z. f z - qcoefficient (&1) f 0 * eisenstein_e k z) z) y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_LMUL o
      lhand o snd) THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
    SIMP_TAC[RESTRICTION]]);;

let HECKE_EIGENFORMS_BASIS_MODULAR_FORMS = prove
 (`!k. EVEN k /\ 4 <= k
       ==> module_basis complex_ring
            (modular_forms_module (&k) (group_carrier modular_group))
            {RESTRICTION upper_halfplane f | f IN hecke_eigenforms (&k)}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `b = {RESTRICTION upper_halfplane f | f IN hecke_eigenforms (&k)}` THEN
  SUBGOAL_THEN
   `!x. x IN b <=>
        x IN hecke_eigenforms (&k) /\ x IN EXTENSIONAL upper_halfplane`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:complex->complex` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_HECKE_EIGENFORMS;
                      RESTRICTION_IN_EXTENSIONAL];
      STRIP_TAC THEN EXISTS_TAC `x:complex->complex` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:num` HECKE_EIGENFORMS_EISENSTEIN_E) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. (!z. z IN upper_halfplane
             ==> f z = Cx(--(bernoulli k (&0)) / (&2 * &k)) *
                       eisenstein_e k z)
        ==> !z. z IN upper_halfplane
                ==> f z - qcoefficient (&1) f 0 * eisenstein_e k z = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1) f 0 = Cx(--(bernoulli k (&0)) / (&2 * &k))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `qcoefficient (&1)
         (\z. Cx(--(bernoulli k (&0)) / (&2 * &k)) * eisenstein_e k z) 0` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                       `Cx(--(bernoulli k (&0)) / (&2 * &k))`;
                       `eisenstein_e k`; `0`]
          QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
        ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; COMPLEX_MUL_RID]];
      ASM_SIMP_TAC[COMPLEX_SUB_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `modular_forms_module (&k) (group_carrier modular_group)`;
    `\x y. if y IN cusp_forms (&k) (group_carrier modular_group)
           then petersson_product (&k)
                 (\z. x z - qcoefficient (&1) x 0 * eisenstein_e k z) y
           else qcoefficient (&1) x 0`;
    `b:(complex->complex)->bool`] MODULE_BASIS_ORTHOGONAL) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE;
              COMPLEX_RING_CLAUSES] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SIMP_TAC[CARRIER_MODULAR_FORMS_MODULE; SUBSET_REFL; IN_INTER] THEN
  MATCH_MP_TAC(TAUT
   `(b /\ c /\ d /\ e) /\ (b /\ c /\ d /\ e ==> a) /\ f
    ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_INTER; HECKE_EIGENFORMS_IMP_MODULAR_FORMS];
    X_GEN_TAC `y:complex->complex` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `y IN cusp_forms (&k) (group_carrier modular_group)` THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_CUSP_PART THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_QCOEFFICIENT THEN
      REWRITE_TAC[MODULAR_GROUP_GENERATORS]];
    MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(!z. z IN upper_halfplane ==> (x:complex->complex) z = y z)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x:complex->complex = y)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [ASM_CASES_TAC `x IN cusp_forms (&k) (group_carrier modular_group)` THENL
       [TRANS_TAC EQ_TRANS `petersson_product (&k) x y` THEN CONJ_TAC THENL
         [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                         `x:complex->complex`] CUSP_FORMS_QCOEFFICIENT_0) THEN
          ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
          DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
          CONV_TAC COMPLEX_RING;
          MATCH_MP_TAC PETERSSON_PRODUCT_HECKE_EIGENFORMS THEN
          ASM_REWRITE_TAC[]];
        TRANS_TAC EQ_TRANS `petersson_product (&k) (\z. Cx(&0)) y` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN REWRITE_TAC[] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
          REWRITE_TAC[PETERSSON_PRODUCT_LZERO]]];
      ASM_CASES_TAC `x IN cusp_forms (&k) (group_carrier modular_group)` THENL
       [MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
        ASM_SMT_TAC[MODULAR_GROUP_GENERATORS];
        MP_TAC(ISPECL [`&k:int`; `x:complex->complex`; `y:complex->complex`]
          HECKE_EIGENFORMS_NONCUSP_UNIQUE) THEN
        ASM_REWRITE_TAC[]]];
    X_GEN_TAC `x:complex->complex` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `petersson_product (&k)
         (\z. x z - qcoefficient (&1) x 0 * eisenstein_e k z) x =
        petersson_product (&k) x x`
      SUBST1_TAC THENL
       [MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`;
                       `x:complex->complex`] CUSP_FORMS_QCOEFFICIENT_0) THEN
        ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
        DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
        CONV_TAC COMPLEX_RING;
        ASM_SIMP_TAC[PETERSSON_PRODUCT_EQ_0] THEN
        MATCH_MP_TAC HECKE_EIGENFORMS_NONZERO THEN ASM_MESON_TAC[]];
      FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE RAND_CONV [CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT]) THEN
      ASM_SIMP_TAC[HECKE_EIGENFORMS_IMP_MODULAR_FORMS]];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `FST(modular_forms_module (&k) (group_carrier modular_group))`;
      `SND(modular_forms_module (&k) (group_carrier modular_group))`;
      `b:(complex->complex)->bool`] MODULE_INDEPENDENT_CARD_LE_DIMENSION) THEN
    REWRITE_TAC[PAIR; FIELD_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
      REWRITE_TAC[MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION];
      MATCH_MP_TAC MODULE_INDEPENDENT_ORTHOGONAL THEN
      EXISTS_TAC
       `\x y. if y IN cusp_forms (&k) (group_carrier modular_group)
              then petersson_product (&k)
                    (\z. x z - qcoefficient (&1) x 0 * eisenstein_e k z) y
              else qcoefficient (&1) x 0` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE;
                   CARRIER_MODULAR_FORMS_MODULE; SUBSET_REFL;
                   COMPLEX_RING_CLAUSES]];
    X_GEN_TAC `x:complex->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `qcoefficient (&1) x 0 = Cx(&0)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `RESTRICTION upper_halfplane
         (\z. Cx(--(bernoulli k (&0)) / (&2 * &k)) * eisenstein_e k z) IN
        b /\
        ~(RESTRICTION upper_halfplane
           (\z. Cx(--(bernoulli k (&0)) / (&2 * &k)) * eisenstein_e k z) IN
          cusp_forms (&k) (group_carrier modular_group))`
      MP_TAC THENL
       [ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        SIMP_TAC[RESTRICTION];
        DISCH_THEN(fun th ->
          FIRST_ASSUM(MP_TAC o SPEC
           `RESTRICTION upper_halfplane
             (\z. Cx(--(bernoulli k (&0)) / (&2 * &k)) *
                  eisenstein_e k z)` o
           check (fun th -> free_in `x:complex->complex` (concl th) &&
                            is_forall(concl th))) THEN
          REWRITE_TAC[th])];
      ALL_TAC] THEN
    SUBGOAL_THEN `x IN cusp_forms (&k) (group_carrier modular_group)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT]; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_FORMS_MODULE] THEN
    SUBGOAL_THEN `x = RESTRICTION upper_halfplane (x:complex->complex)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    MATCH_MP_TAC CUSP_FORMS_ORTHOGONAL_HECKE_EIGENFORMS THEN
    EXISTS_TAC `&k:int` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `RESTRICTION upper_halfplane (h:complex->complex)` o
      check (fun th -> free_in `x:complex->complex` (concl th) &&
                       is_forall(concl th))) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_HECKE_EIGENFORMS;
                    RESTRICTION_IN_EXTENSIONAL] THEN
    SUBGOAL_THEN
     `RESTRICTION upper_halfplane h IN
      cusp_forms (&k) (group_carrier modular_group)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `h:complex->complex` THEN
      ASM_SIMP_TAC[SUBSET_REFL; RESTRICTION];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN ASM_SIMP_TAC[RESTRICTION] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

let HAS_SIZE_HECKE_EIGENFORMS_MODULAR_FORMS = prove
 (`!k. EVEN k /\ 4 <= k
       ==> {RESTRICTION upper_halfplane f | f IN hecke_eigenforms (&k)}
           HAS_SIZE (if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `modular_forms_module (&k) (group_carrier modular_group)`;
    `{RESTRICTION upper_halfplane f | f IN hecke_eigenforms (&k)}`]
   FINITE_FREE_MODULE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_MODULAR_FORMS_MODULE;
               HECKE_EIGENFORMS_BASIS_MODULAR_FORMS;
               MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION;
               COMPLEX_RING_CLAUSES; CX_INJ; GSYM NOT_EVEN] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The weights without normalized eigenforms, and the weights 12, 16, 18,    *)
(* 20, 22 and 26, in which the cusp forms are the multiples of one form: it  *)
(* is the only normalized cuspidal eigenform.                                *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORMS_EQ_EMPTY = prove
 (`!k. hecke_eigenforms k = {} <=> k < &4 \/ ~(&2 divides k)`,
  GEN_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM; INT_NOT_LT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?n. k:int = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [GSYM num_divides; DIVIDES_2; INT_OF_NUM_LE]) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[EISENSTEIN_E_HECKE_EIGENFORM];
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HECKE_EIGENFORMS_NONZERO) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_EIGENFORMS_IMP_MODULAR_FORMS) THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `&2 divides (k:int)` THENL
     [ALL_TAC;
      MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_ODD_WEIGHT THEN
      ASM_MESON_TAC[]] THEN
    ASM_CASES_TAC `k:int < &0` THENL
     [MATCH_MP_TAC MODULAR_FORMS_NEGATIVE_WEIGHT THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `k:int = &0 \/ k = &2` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (TAUT `p \/ q ==> ~q ==> p`)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&2 divides (k:int)` THEN
      UNDISCH_TAC `~(k:int < &0)` THEN
      SPEC_TAC(`k:int`,`k:int`) THEN
      REWRITE_TAC[INT_NOT_LT; GSYM INT_FORALL_POS; GSYM num_divides;
                  INT_OF_NUM_LT; INT_OF_NUM_EQ; DIVIDES_2; EVEN_EXISTS] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `2 * m = 0 <=> m = 0`;
                  ARITH_RULE `2 * m = 2 <=> m = 1`] THEN
      ARITH_TAC;
      ASM_MESON_TAC[HECKE_EIGENFORMS_WEIGHT_ZERO; NOT_IN_EMPTY];
      MATCH_MP_TAC MODULAR_FORMS_WEIGHT_TWO THEN ASM_MESON_TAC[]]]);;

let HECKE_EIGENFORMS_UNIQUE_CUSP_FORM = prove
 (`!k g. g IN cusp_forms k (group_carrier modular_group) /\
         qcoefficient (&1) g 1 = Cx(&1) /\
         (!f. f IN cusp_forms k (group_carrier modular_group)
              ==> ?c. !z. z IN upper_halfplane ==> f z = c * g z)
         ==> !f. f IN hecke_eigenforms k /\
                 f IN cusp_forms k (group_carrier modular_group) <=>
                 !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `g IN hecke_eigenforms k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[hecke_eigenforms; IN_ELIM_THM;
                 CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_CUSP_FORMS; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    SUBGOAL_THEN `c = Cx(&1)`
     (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_LID]) THEN
    SUBGOAL_THEN
     `qcoefficient (&1) f 1 = qcoefficient (&1) (\z. c * g z) 1`
    MP_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`; `c:complex`;
                   `g:complex->complex`; `1`]
      QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; CUSP_FORMS_IMP_MODULAR_FORMS;
                 HECKE_EIGENFORMS_QCOEFFICIENT_1; COMPLEX_MUL_RID] THEN
    MESON_TAC[];
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_EIGENFORMS_EQ;
      MATCH_MP_TAC CUSP_FORMS_EQ] THEN
    EXISTS_TAC `g:complex->complex` THEN ASM_REWRITE_TAC[SUBSET_REFL]]);;

let HECKE_EIGENFORMS_WEIGHT_TWELVE = prove
 (`!f. f IN hecke_eigenforms (&12) /\
       f IN cusp_forms (&12) (group_carrier modular_group) <=>
       !z. z IN upper_halfplane ==> f z = modular_discriminant z`,
  MATCH_MP_TAC HECKE_EIGENFORMS_UNIQUE_CUSP_FORM THEN
  REWRITE_TAC[MODULAR_DISCRIMINANT_CUSP_FORM;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1] THEN
  REWRITE_TAC[CUSP_FORMS_WEIGHT_TWELVE]);;

let HECKE_EIGENFORMS_DISCRIMINANT_MUL_EISENSTEIN = prove
 (`!k. k IN {16,18,20,22,26}
       ==> !f. f IN hecke_eigenforms (&k) /\
               f IN cusp_forms (&k) (group_carrier modular_group) <=>
               !z. z IN upper_halfplane
                   ==> f z = modular_discriminant z * eisenstein_e (k - 12) z`,
  let lemma = prove
   (`!j. EVEN j /\ 4 <= j /\ (j < 12 \/ j = 14)
         ==> !f. f IN hecke_eigenforms (&(j + 12)) /\
                 f IN cusp_forms (&(j + 12)) (group_carrier modular_group) <=>
                 !z. z IN upper_halfplane
                     ==> f z = modular_discriminant z * eisenstein_e j z`,
    GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`&(j + 12):int`; `\z. modular_discriminant z * eisenstein_e j z`]
     HECKE_EIGENFORMS_UNIQUE_CUSP_FORM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `&(j + 12) - &12:int = &j` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `eisenstein_e j IN modular_forms (&j) (group_carrier modular_group)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EISENSTEIN_E_MODULAR_FORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN
      EXISTS_TAC `eisenstein_e j` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`&12:int`; `&j:int`; `group_carrier modular_group`;
        `modular_discriminant`; `eisenstein_e j`; `1`]
       QCOEFFICIENT_MODULAR_FORMS_MUL) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS;
                      MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[num_CONV `1`; VSUM_CLAUSES_NUMSEG; LE_0] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
                  QCOEFFICIENT_MODULAR_DISCRIMINANT_1;
                  QCOEFFICIENT_EISENSTEIN_E; ARITH_EQ] THEN
      CONV_TAC COMPLEX_RING;
      X_GEN_TAC `f:complex->complex` THEN
      ASM_REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`&j:int`; `eisenstein_e j`]
        MODULAR_FORMS_LEVEL_ONE_MULTIPLES) THEN
      ASM_REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; INT_OF_NUM_LT;
                      INT_OF_NUM_EQ] THEN
      DISCH_THEN(MP_TAC o SPEC `h:complex->complex`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC COMPLEX_RING]) in
  GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THENL
   [MP_TAC(SPEC `4` lemma); MP_TAC(SPEC `6` lemma); MP_TAC(SPEC `8` lemma);
    MP_TAC(SPEC `10` lemma); MP_TAC(SPEC `14` lemma)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;
