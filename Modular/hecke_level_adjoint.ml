(* ========================================================================= *)
(* Hecke operators of level n and the Petersson product: adjoints, and       *)
(* orthogonal bases of eigenforms.                                           *)
(*                                                                           *)
(* Below, n > 0 is the level, G1 is congruence_subgroup_1 n, <f,g> is        *)
(* petersson_product_on G1 k f g of Modular/subgroup_petersson.ml (linear in *)
(* f, conjugate linear in g), T_m is hecke_operator_level n m k of           *)
(* Modular/hecke_level.ml, <d> is diamond_operator n k d of                  *)
(* Modular/congruence_forms.ml, W is fricke_involution n k of                *)
(* Modular/atkin_lehner.ml, and S is the module cusp_forms_module k G1 of    *)
(* Modular/modular_spaces.ml. Equations between functions hold on the upper  *)
(* half-plane, and in the adjoint relations f and g are modular forms on G1  *)
(* of which one is a cusp form.                                              *)
(*                                                                           *)
(* Adjoints:                                                                 *)
(*   DIAMOND_OPERATOR_ADJOINT, DIAMOND_OPERATOR_UNITARY: for                 *)
(*     d e == 1 (mod n), <<d> f, g> = <f, <e> g>; and <<d> f, <d> g> =       *)
(*     <f, g> for d coprime to n and all functions that are invariant        *)
(*     under G1.                                                             *)
(*   HECKE_OPERATOR_LEVEL_ADJOINT, _ADJOINT_ALT, _ADJOINT_CHARACTER: for m   *)
(*     coprime to n and m e == 1 (mod n),                                    *)
(*       <T_m f, g> = <f, <e> T_m g>,     <T_m f, <m> g> = <f, T_m g>,       *)
(*     so the adjoint of T_m is <m>^-1 T_m; and <T_m f, g> =                 *)
(*     c(m) <f, T_m g> if g has the Dirichlet character c.                   *)
(*   HECKE_OPERATOR_LEVEL_NORMAL: T_m commutes with <e> T_m.                 *)
(*   FRICKE_INVOLUTION_ADJOINT, FRICKE_INVOLUTION_UNITARY:                   *)
(*     <W f, g> = (-1)^k <f, W g> and <W f, W g> = <f, g>.                   *)
(*   FRICKE_INVOLUTION_HECKE_OPERATOR_LEVEL_ADJUGATE,                        *)
(*   FRICKE_INVOLUTION_HECKE_OPERATOR_LEVEL: for every m > 0 and every form  *)
(*     f on G1, W T_m f is m^(k-1) times the sum of the slashes of W f by    *)
(*     representatives of the adjugates of the matrices behind T_m; so       *)
(*     W T_m f = <e> T_m W f for m coprime to n and m e == 1 (mod n):        *)
(*     W T_m = T_m* W.                                                       *)
(*   ATKIN_LEHNER_INVOLUTION_SELF_ADJOINT: the Atkin-Lehner involutions on   *)
(*     the forms on Gamma_0(n) are self-adjoint for the Petersson product    *)
(*     of Gamma_0(n).                                                        *)
(*   ATKIN_LEHNER_INVOLUTION_HECKE_OPERATOR_LEVEL: the Atkin-Lehner          *)
(*     involutions commute with T_m, m coprime to n, on the forms on         *)
(*     Gamma_0(n); for q = n this is the Fricke involution                   *)
(*     (ATKIN_LEHNER_INVOLUTION_FRICKE). It rests on                         *)
(*     HECKE_MATRICES_ATKIN_LEHNER_PERMUTES: g x = h x (p g) for an          *)
(*     Atkin-Lehner matrix x, a permutation p of hecke_matrices m and        *)
(*     elements h of Gamma_0(n).                                             *)
(*   HECKE_OPERATOR_LEVEL_ADJOINT_FRICKE: for every m > 0 the adjoint of T_m *)
(*     is W T_m W^-1, that is, <T_m f, g> = (-1)^k <f, W T_m W g>. For m     *)
(*     coprime to n this is the operator <m>^-1 T_m of                       *)
(*     HECKE_OPERATOR_LEVEL_ADJOINT; for a prime p dividing n it gives the   *)
(*     adjoint of U_p.                                                       *)
(*                                                                           *)
(* Eigenvalues, for a cusp form f on G1 that is not 0:                       *)
(*   DIAMOND_OPERATOR_EIGENVALUE_NORM, HECKE_OPERATOR_LEVEL_EIGENVALUE,      *)
(*   HECKE_OPERATOR_LEVEL_EIGENVALUE_CHARACTER: if <d> f = b f, d coprime to *)
(*     n, then |b| = 1; if T_m f = a f and <m> f = b f, m coprime to n, then *)
(*     cnj a = cnj b * a; so cnj a = cnj(c m) * a if f has the character c.  *)
(*   DIAMOND_OPERATOR_EIGENFUNCTIONS_ORTHOGONAL,                             *)
(*   HECKE_OPERATOR_LEVEL_EIGENFUNCTIONS_ORTHOGONAL,                         *)
(*   MODULAR_FORMS_CHARACTER_ORTHOGONAL: eigenfunctions of <d> or of T_m     *)
(*     (d, m coprime to n) with different eigenvalues are orthogonal, and so *)
(*     are forms with different Dirichlet characters.                        *)
(*   HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_CNJ: the q-coefficients a(m), m      *)
(*     coprime to n, of a cusp form with character c that is an              *)
(*     eigenfunction of the T_m with m coprime to n and has a(1) = 1 satisfy *)
(*     a(m) = c(m) cnj(a(m)).                                                *)
(*   DIAMOND_OPERATOR_EIGENVALUE_CHARACTER,                                  *)
(*   DIAMOND_OPERATOR_EIGENVALUES_CHARACTER,                                 *)
(*   DIAMOND_OPERATOR_EIGENVALUES_CHARACTER_CUSP_FORMS: the eigenvalues of   *)
(*     the diamond operators on a form with character c, not 0, are the      *)
(*     values of c; and a form (a cusp form) f on G1, not 0, with            *)
(*     <d> f = mu(d) f for all d coprime to n has the character that is mu   *)
(*     on the numbers coprime to n and 0 elsewhere (that such a form has a   *)
(*     character is in Modular/congruence_forms.ml).                         *)
(*                                                                           *)
(* Bases of eigenforms:                                                      *)
(*   CUSP_FORMS_HECKE_EIGENBASIS_SUBMODULE: every submodule u of S that is   *)
(*     mapped to itself by the T_m and <d> with m, d coprime to n is spanned *)
(*     by a finite, linearly independent set b of pairwise orthogonal common *)
(*     eigenfunctions of these operators, each with a Dirichlet character,   *)
(*     and every f in u is the sum over g in b of (<f,g> / <g,g>) g, with    *)
(*     unique coefficients.                                                  *)
(*   CUSP_FORMS_MODULE_HECKE_EIGENBASIS, CUSP_FORMS_LEVEL_HECKE_EIGENBASIS:  *)
(*     the case u = S, as a module_basis of S and in terms of functions.     *)
(*   CUSP_FORMS_CHARACTER_HECKE_EIGENBASIS: the case of the cusp forms with  *)
(*     character c (cusp_forms_character k n c, for any function c).         *)
(*   Unlike in level one, the members of b cannot be normalized in general:  *)
(*     a common eigenfunction of the operators coprime to the level can have *)
(*     the q-coefficient 0 at the index 1, and the common eigenspaces can    *)
(*     have dimension greater than one.                                      *)
(*                                                                           *)
(* Orthogonal decomposition, for a subgroup G of finite index of the modular *)
(* group and the Petersson product of G:                                     *)
(*   CUSP_FORMS_ORTHOGONAL_DECOMPOSITION, _UNIQUE: if the set s of cusp      *)
(*     forms for G contains 0 and is closed under linear combinations, then  *)
(*     every cusp form f for G is x + y on the upper half-plane with x in s  *)
(*     and y a cusp form that is orthogonal to all elements of s, and x and  *)
(*     y are unique on the upper half-plane.                                 *)
(*   CUSP_FORMS_MODULE_ORTHOGONAL_DECOMPOSITION: the same for a submodule u  *)
(*     of cusp_forms_module k G in place of s.                               *)
(*                                                                           *)
(* Method. An element of Gamma_0(n) normalizes G1, which gives the adjoint   *)
(* of <d> by PETERSSON_PRODUCT_ON_SLASH_NORMALIZER. T_m f is m^(k-1) times   *)
(* the sum of the slashes of f by representatives of the cosets under G1 of  *)
(* the matrices of determinant m with n dividing x$2$1 and x$1$1 == 1 (mod   *)
(* n) (HECKE_OPERATOR_LEVEL_REPRESENTATIVES). This set is a union of double  *)
(* cosets of G1, so the adjoint of its operator is the operator of the set   *)
(* of the adjugates (PETERSSON_PRODUCT_ON_DOUBLE_COSETS_ADJOINT of           *)
(* Modular/subgroup_petersson.ml, the general statement on unions of double  *)
(* cosets, which needs no knowledge of them). The adjugates are the          *)
(* matrices of determinant m with n dividing x$2$1 and x$2$2 == 1 (mod n);   *)
(* for m coprime to n they are the products of the former matrices with an   *)
(* element of Gamma_0(n) whose lower right entry is inverse to m mod n, so   *)
(* the operator of this set is <e> T_m                                       *)
(* (HECKE_OPERATOR_LEVEL_ADJUGATE_REPRESENTATIVES); they are also the        *)
(* conjugates of the former matrices by the Fricke matrix, which gives the   *)
(* relation between W and T_m. The adjugate of the Fricke matrix is its      *)
(* negative. On Gamma_0(n), T_m is the sum of the slashes by the matrices of *)
(* hecke_matrices m (HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0), which an   *)
(* Atkin-Lehner matrix permutes up to elements of Gamma_0(n), as an element  *)
(* of Gamma_0(n) does in Modular/hecke_level.ml. For the bases, the          *)
(* operators <d> T_m with d and m coprime to n commute and are closed under  *)
(* adjoints, so the general theorem on orthogonal bases of common            *)
(* eigenvectors of Library/representations.ml applies: a set of commuting    *)
(* endomorphisms of a finitely generated module over an algebraically closed *)
(* field that is closed under adjoints for a definite form has an orthogonal *)
(* basis of common eigenvectors in every submodule that the endomorphisms    *)
(* map to itself. For the orthogonal decomposition, the same                 *)
(* theorem with the empty set of operators gives an orthogonal basis b of    *)
(* the submodule, MODULE_ORTHOGONAL_PROJECTION gives the projection x of f,  *)
(* and the elements of the submodule that are orthogonal to f - x are a      *)
(* submodule that contains b. The statements follow Diamond and Shurman, A   *)
(* First Course in Modular Forms, section 5.5.                               *)
(* ========================================================================= *)

needs "Modular/hecke_level.ml";;
needs "Modular/subgroup_petersson.ml";;
needs "Modular/atkin_lehner.ml";;
needs "Modular/hecke_eigenforms.ml";;
needs "Library/prime_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The diamond operators. An element of Gamma_0(n) normalizes Gamma_1(n), so *)
(* the slash by it is unitary, and its adjoint is the slash by the inverse:  *)
(* the adjoint of <d> is <e> for d e == 1 (mod n).                           *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_ADJOINT = prove
 (`!n k d e f g.
        ~(n = 0) /\ (d * e == 1) (mod n) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        g IN modular_forms k (congruence_subgroup_1 n) /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (diamond_operator n k d f) g =
            petersson_product_on (congruence_subgroup_1 n) k
              f (diamond_operator n k e g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(d:num,n)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d * e == 1) (mod n)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `d:num`] DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\
    group_inv modular_group x IN congruence_subgroup_0 n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k
      f (modular_slash k (group_inv modular_group x) g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_SLASH_NORMALIZER THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 CONGRUENCE_SUBGROUP_1_CONJUGATION];
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_GROUP_INV_COMPONENT] THEN
    MP_TAC(SPECL [`n:num`; `x:int^2^2`] CONGRUENCE_SUBGROUP_0_DIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(d * e == 1) (mod n)` THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `((x:int^2^2)$2$2 == &d) (mod &n)` THEN
    CONV_TAC INTEGER_RULE]);;

let DIAMOND_OPERATOR_UNITARY = prove
 (`!n k d f g.
        ~(n = 0) /\ coprime(d,n) /\
        (!x z. x IN congruence_subgroup_1 n /\ z IN upper_halfplane
               ==> modular_slash k x f z = f z) /\
        (!x z. x IN congruence_subgroup_1 n /\ z IN upper_halfplane
               ==> modular_slash k x g z = g z)
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (diamond_operator n k d f) (diamond_operator n k d g) =
            petersson_product_on (congruence_subgroup_1 n) k f g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:num`] DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_SLASH_UNITARY THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CONGRUENCE_SUBGROUP_1_CONJUGATION] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONGRUENCE_SUBGROUP_1_CONJUGATION THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

(* ------------------------------------------------------------------------- *)
(* The matrices behind T_m and their adjugates. The cosets under Gamma_1(n)  *)
(* of the matrices of determinant m with n dividing x$2$1 and                *)
(* x$1$1 == 1 (mod n) have a finite set of representatives. The adjugates of *)
(* these matrices are the matrices of determinant m with n dividing x$2$1    *)
(* and x$2$2 == 1 (mod n); for m coprime to n they are the products x y of   *)
(* the former matrices y with any x in Gamma_0(n) whose lower right entry is *)
(* inverse to m mod n, so that the sum of the slashes of f by                *)
(* representatives of their cosets is T_m applied to <e> f, m e == 1         *)
(* (mod n).                                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_LEVEL_ADJUGATE_LMUL = prove
 (`!n m x y.
        x IN congruence_subgroup_0 n /\ (x$2$2 * &m == &1) (mod &n)
        ==> (ring_matrix_det integer_ring y = &m /\
             &n divides y$2$1 /\ (y$1$1 == &1) (mod &n)
             ==> ring_matrix_det integer_ring
                   (ring_matrix_mul integer_ring x y) = &m /\
                 &n divides (ring_matrix_mul integer_ring x y)$2$1 /\
                 ((ring_matrix_mul integer_ring x y)$2$2 == &1) (mod &n)) /\
            (ring_matrix_det integer_ring y = &m /\
             &n divides y$2$1 /\ (y$2$2 == &1) (mod &n)
             ==> ring_matrix_det integer_ring
                   (ring_matrix_mul integer_ring
                     (group_inv modular_group x) y) = &m /\
                 &n divides
                 (ring_matrix_mul integer_ring
                   (group_inv modular_group x) y)$2$1 /\
                 ((ring_matrix_mul integer_ring
                    (group_inv modular_group x) y)$1$1 == &1) (mod &n))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`;
    `a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; INTEGER_MATRIX_MUL_MAT2;
               INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  CONJ_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let HECKE_OPERATOR_LEVEL_ADJUGATE_REPRESENTATIVES = prove
 (`!n m k e r f z.
        ~(m = 0) /\ (m * e == 1) (mod n) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        (!x. x IN r
             ==> ring_matrix_det integer_ring x = &m /\
                 &n divides x$2$1 /\ (x$2$2 == &1) (mod &n)) /\
        (!x. ring_matrix_det integer_ring x = &m /\
             &n divides x$2$1 /\ (x$2$2 == &1) (mod &n)
             ==> ?!y. y IN r /\
                      ?h. h IN congruence_subgroup_1 n /\
                          x = ring_matrix_mul integer_ring h y) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k (diamond_operator n k e f) z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum r (\x. modular_slash k x f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r")
     (CONJUNCTS_THEN2 (LABEL_TAC "rep") ASSUME_TAC))))) THEN
  SUBGOAL_THEN `coprime(e:num,n)` ASSUME_TAC THENL
   [UNDISCH_TAC `(m * e == 1) (mod n)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `e:num`] DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
          ==> modular_slash k g (modular_slash k x f) w =
              modular_slash k x f w`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_INVARIANT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\
    group_inv modular_group x IN group_carrier modular_group /\
    group_inv modular_group x IN congruence_subgroup_0 n /\
    (x$2$2 * &m == &1) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `p /\ (p ==> q) /\ r /\ s ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      SIMP_TAC[GROUP_INV];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
      UNDISCH_TAC `(m * e == 1) (mod n)` THEN
      REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
      UNDISCH_TAC `((x:int^2^2)$2$2 == &e) (mod &n)` THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `group_inv modular_group x:int^2^2`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$2$2 == &1) (mod &n)}`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$1$1 == &1) (mod &n)}`;
    `r:int^2^2->bool`] MODULAR_COSET_REPRESENTATIVES_LMUL) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_INV; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 CONGRUENCE_SUBGROUP_1_CONJUGATION] THEN
    CONJ_TAC THEN GEN_TAC THEN
    ASM_SMT_TAC[HECKE_MATRICES_LEVEL_ADJUGATE_LMUL];
    STRIP_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`;
    `IMAGE (ring_matrix_mul integer_ring (group_inv modular_group x))
           (r:int^2^2->bool)`;
    `modular_slash k x f`; `z:complex`]
   HECKE_OPERATOR_LEVEL_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_mul integer_ring (x:int^2^2):int^2^2->int^2^2`;
    `ring_matrix_mul integer_ring (group_inv modular_group x):
     int^2^2->int^2^2`] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[MODULAR_GROUP_MATRIX_MUL_CANCEL; FUN_IN_IMAGE] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `x:int^2^2`;
    `ring_matrix_mul integer_ring (group_inv modular_group x) (y:int^2^2)`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_SIMP_TAC[MODULAR_GROUP_MATRIX_MUL_CANCEL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (x:int^2^2) = &1 /\
    ring_matrix_det integer_ring (group_inv modular_group x) = &1 /\
    ring_matrix_det integer_ring (y:int^2^2) = &m`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_LID; INT_LT_01;
                  INT_OF_NUM_LT; LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of T_m for m coprime to n: it is <e> T_m with m e == 1        *)
(* (mod n), that is, <m>^-1 T_m. Both T_m f and <e> T_m g are sums of        *)
(* slashes over sets of representatives, for the matrices behind T_m and for *)
(* their adjugates.                                                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_ADJOINT = prove
 (`!n m k e f g.
        ~(n = 0) /\ ~(m = 0) /\ (m * e == 1) (mod n) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        g IN modular_forms k (congruence_subgroup_1 n) /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (hecke_operator_level n m k f) g =
            petersson_product_on (congruence_subgroup_1 n) k
              f (diamond_operator n k e (hecke_operator_level n m k g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(e:num,n)` ASSUME_TAC THENL
   [UNDISCH_TAC `(m * e == 1) (mod n)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `&e:int`] CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\
    group_inv modular_group x IN congruence_subgroup_0 n /\
    (x$2$2 * &m == &1) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(m * e == 1) (mod n)` THEN
      REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h w. h IN congruence_subgroup_1 n /\ w IN upper_halfplane
           ==> modular_slash k h f w = f w) /\
    (!h w. h IN congruence_subgroup_1 n /\ w IN upper_halfplane
           ==> modular_slash k h g w = g w)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`] HECKE_MATRICES_LEVEL_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "rep")))) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `x:int^2^2`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$1$1 == &1) (mod &n)}`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$2$2 == &1) (mod &n)}`;
    `r:int^2^2->bool`] MODULAR_COSET_REPRESENTATIVES_LMUL) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 CONGRUENCE_SUBGROUP_1_CONJUGATION] THEN
    CONJ_TAC THEN GEN_TAC THEN
    ASM_SMT_TAC[HECKE_MATRICES_LEVEL_ADJUGATE_LMUL];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r'") (LABEL_TAC "rep'"))] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
         ==> hecke_operator_level n m k f z =
             complex_zpow (Cx(&m)) (k - &1) *
             vsum r (\y. modular_slash k y f z)) /\
    (!z. z IN upper_halfplane
         ==> diamond_operator n k e (hecke_operator_level n m k g) z =
             complex_zpow (Cx(&m)) (k - &1) *
             vsum (IMAGE (ring_matrix_mul integer_ring (x:int^2^2))
                         (r:int^2^2->bool))
                  (\y. modular_slash k y g z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_REPRESENTATIVES THEN
      ASM_REWRITE_TAC[];
      TRANS_TAC EQ_TRANS
       `hecke_operator_level n m k (diamond_operator n k e g) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_ADJUGATE_REPRESENTATIVES THEN
        ASM_REWRITE_TAC[FORALL_IN_IMAGE]]];
    ALL_TAC] THEN
  ABBREV_TAC `c = complex_zpow (Cx(&m)) (k - &1)` THEN
  SUBGOAL_THEN `~(c = Cx(&0)) /\ cnj c = c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CNJ_ZPOW; CNJ_CX; CX_INJ;
                    REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    congruence_subgroup_1 n SUBSET group_carrier modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. vsum r (\y. modular_slash k y f z)) IN
    modular_forms k (congruence_subgroup_1 n) /\
    (\z. vsum (IMAGE (ring_matrix_mul integer_ring (x:int^2^2))
                     (r:int^2^2->bool))
              (\y. modular_slash k y g z)) IN
    modular_forms k (congruence_subgroup_1 n) /\
    (f IN cusp_forms k (congruence_subgroup_1 n)
     ==> (\z. vsum r (\y. modular_slash k y f z)) IN
         cusp_forms k (congruence_subgroup_1 n)) /\
    (g IN cusp_forms k (congruence_subgroup_1 n)
     ==> (\z. vsum (IMAGE (ring_matrix_mul integer_ring (x:int^2^2))
                          (r:int^2^2->bool))
                   (\y. modular_slash k y g z)) IN
         cusp_forms k (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY DISCH_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_EQ THEN
      EXISTS_TAC `\z. inv c * hecke_operator_level n m k f z`;
      MATCH_MP_TAC MODULAR_FORMS_EQ THEN
      EXISTS_TAC
       `\z. inv c *
            diamond_operator n k e (hecke_operator_level n m k g) z`;
      MATCH_MP_TAC CUSP_FORMS_EQ THEN
      EXISTS_TAC `\z. inv c * hecke_operator_level n m k f z`;
      MATCH_MP_TAC CUSP_FORMS_EQ THEN
      EXISTS_TAC
       `\z. inv c *
            diamond_operator n k e (hecke_operator_level n m k g) z`] THEN
    ASM_SIMP_TAC[] THEN
    (CONJ_TAC THENL
      [(MATCH_MP_TAC MODULAR_FORMS_CMUL ORELSE
        MATCH_MP_TAC CUSP_FORMS_CMUL) THEN
       REWRITE_TAC[ETA_AX] THEN
       ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS;
                    HECKE_OPERATOR_LEVEL_CUSP_FORMS;
                    DIAMOND_OPERATOR_MODULAR_FORMS;
                    DIAMOND_OPERATOR_CUSP_FORMS];
       REPEAT STRIP_TAC THEN UNDISCH_TAC `~(c = Cx(&0))` THEN
       CONV_TAC COMPLEX_FIELD]);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k
     (\z. c * vsum r (\y. modular_slash k y f z)) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k
     f (\z. c * vsum (IMAGE (ring_matrix_mul integer_ring (x:int^2^2))
                            (r:int^2^2->bool))
                     (\y. modular_slash k y g z))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_DOUBLE_COSETS_ADJOINT THEN
  MAP_EVERY EXISTS_TAC
   [`{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$1$1 == &1) (mod &n)}`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$2$2 == &1) (mod &n)}`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[HECKE_MATRICES_LEVEL_LMUL; HECKE_MATRICES_LEVEL_RMUL;
               INT_OF_NUM_LT; LT_NZ] THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
              INT_DIVIDES_RNEG] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `d * a - --b * --c:int = a * d - b * c`]);;

let HECKE_OPERATOR_LEVEL_ADJOINT_ALT = prove
 (`!n m k f g.
        ~(n = 0) /\ ~(m = 0) /\ coprime(m,n) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        g IN modular_forms k (congruence_subgroup_1 n) /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (hecke_operator_level n m k f) (diamond_operator n k m g) =
            petersson_product_on (congruence_subgroup_1 n) k
              f (hecke_operator_level n m k g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:num`; `1`; `n:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `e:num`; `f:complex->complex`;
    `diamond_operator n k m g`] HECKE_OPERATOR_LEVEL_ADJOINT) THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[DIAMOND_OPERATOR_CUSP_FORMS]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!h w. h IN congruence_subgroup_1 n /\ w IN upper_halfplane
          ==> modular_slash k h g w = g w`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `diamond_operator n k e
      (diamond_operator n k m (hecke_operator_level n m k g)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC DIAMOND_OPERATOR_INVERSE THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_INVARIANT] THEN
    UNDISCH_TAC `(m * e == 1) (mod n)` THEN CONV_TAC NUMBER_RULE]);;

let HECKE_OPERATOR_LEVEL_ADJOINT_CHARACTER = prove
 (`!n m k c f g.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\ coprime(m,n) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        g IN modular_forms_character k n c /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (hecke_operator_level n m k f) g =
            c m * petersson_product_on (congruence_subgroup_1 n) k
                    f (hecke_operator_level n m k g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
   HECKE_OPERATOR_LEVEL_ADJOINT_ALT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `c m * petersson_product_on (congruence_subgroup_1 n) k
            (hecke_operator_level n m k f) (\z. c(m:num) * g z)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    AP_TERM_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN ASM_REWRITE_TAC[]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 HECKE_OPERATOR_LEVEL_MODULAR_FORMS] THEN
    ASM_MESON_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `m:num`]
    DIRICHLET_CHARACTER_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[COMPLEX_MUL_CNJ; COMPLEX_POW_2]
   `norm(z:complex) = &1 ==> z * cnj z = Cx(&1) pow 2`)) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* T_m commutes with its adjoint <e> T_m, since it commutes with the diamond *)
(* operators: T_m is a normal operator on the cusp forms.                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_NORMAL = prove
 (`!n m k e f z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k
              (diamond_operator n k e (hecke_operator_level n m k f)) z =
            diamond_operator n k e
              (hecke_operator_level n m k (hecke_operator_level n m k f)) z`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution. The Fricke matrix normalizes Gamma_1(n), and its   *)
(* adjugate is its negative, so the adjoint of W_n is (-1)^k W_n, and W_n is *)
(* unitary.                                                                  *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_ADJOINT = prove
 (`!n k f g.
        ~(n = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        g IN modular_forms k (congruence_subgroup_1 n) /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (fricke_involution n k f) g =
            complex_zpow (--Cx(&1)) k *
            petersson_product_on (congruence_subgroup_1 n) k
              f (fricke_involution n k g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    congruence_subgroup_1 n SUBSET group_carrier modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  ABBREV_TAC `h:int^2^2 = ring_mat2 (&0) (-- &1) (&n) (&0)` THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (h:int^2^2) /\
    (!x. x IN congruence_subgroup_1 n
         ==> ?x'. x' IN congruence_subgroup_1 n /\
                  ring_matrix_mul integer_ring h x =
                  ring_matrix_mul integer_ring x' h) /\
    (!x. x IN congruence_subgroup_1 n
         ==> ?x'. x' IN congruence_subgroup_1 n /\
                  ring_matrix_mul integer_ring h x' =
                  ring_matrix_mul integer_ring x h)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ] THEN
    CONJ_TAC THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THENL
     [MP_TAC(SPECL [`n:num`; `x:int^2^2`] CONGRUENCE_SUBGROUP_1_FRICKE);
      MP_TAC(SPECL [`n:num`; `x:int^2^2`]
        CONGRUENCE_SUBGROUP_1_FRICKE_ALT)] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash k h f IN modular_forms k (congruence_subgroup_1 n) /\
    modular_slash k h g IN modular_forms k (congruence_subgroup_1 n) /\
    (f IN cusp_forms k (congruence_subgroup_1 n)
     ==> modular_slash k h f IN cusp_forms k (congruence_subgroup_1 n)) /\
    (g IN cusp_forms k (congruence_subgroup_1 n)
     ==> modular_slash k h g IN cusp_forms k (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
    (MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS ORELSE
     MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS) THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash k (ring_mat2 (&0) (-- -- &1) (-- &n) (&0)) g =
    \z. complex_zpow (--Cx(&1)) k * modular_slash k h g z`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    MP_TAC(SPECL
     [`k:int`; `&0:int`; `-- &1:int`; `&n:int`; `&0:int`;
      `g:complex->complex`; `z:complex`] MODULAR_SLASH_NEG) THEN
    ASM_REWRITE_TAC[INT_NEG_0];
    ALL_TAC] THEN
  REWRITE_TAC[fricke_involution] THEN ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
    lhand o snd) THEN
  REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o rand o snd) THEN
  REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`; `congruence_subgroup_1 n`; `k:int`;
    `&0:int`; `-- &1:int`; `&n:int`; `&0:int`;
    `f:complex->complex`; `g:complex->complex`]
   PETERSSON_PRODUCT_ON_SLASH_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&0 < ring_matrix_det integer_ring (h:int^2^2)` THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[INTEGER_MATRIX_DET_MAT2];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o lhand o snd) THEN
  REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CNJ_ZPOW; CNJ_NEG; CNJ_CX] THEN CONV_TAC COMPLEX_RING);;

let FRICKE_INVOLUTION_UNITARY = prove
 (`!n k f g.
        ~(n = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        g IN modular_forms k (congruence_subgroup_1 n) /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (fricke_involution n k f) (fricke_involution n k g) =
            petersson_product_on (congruence_subgroup_1 n) k f g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `f:complex->complex`; `fricke_involution n k g`]
   FRICKE_INVOLUTION_ADJOINT) THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_MODULAR_FORMS_1] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[FRICKE_INVOLUTION_CUSP_FORMS_1]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `complex_zpow (--Cx(&1)) k *
    petersson_product_on (congruence_subgroup_1 n) k
      f (\z. complex_zpow (--Cx(&1)) k * g z)` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FRICKE_INVOLUTION_SQUARE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CNJ_ZPOW; CNJ_NEG; CNJ_CX; COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL] THEN
  REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
              COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution and T_m. Conjugation with the Fricke matrix h maps  *)
(* the matrices behind T_m to their adjugates: for y with n dividing y$2$1,  *)
(* y h = h y' with y' = (y$2$2, -y$2$1 / n; -n y$1$2, y$1$1). So, for all    *)
(* m > 0, W_n T_m f is m^(k-1) times the sum of the slashes of W_n f by      *)
(* representatives of the adjugates, that is, W_n T_m = T_m* W_n, where T_m* *)
(* is the operator of the adjugates; and for m coprime to n this is          *)
(* W_n T_m = <e> T_m W_n with m e == 1 (mod n).                              *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_HECKE_OPERATOR_LEVEL_ADJUGATE = prove
 (`!n m. ~(n = 0) /\ ~(m = 0)
         ==> ?r. FINITE r /\
                 (!x. x IN r
                      ==> ring_matrix_det integer_ring x = &m /\
                          &n divides x$2$1 /\ (x$2$2 == &1) (mod &n)) /\
                 (!x. ring_matrix_det integer_ring x = &m /\
                      &n divides x$2$1 /\ (x$2$2 == &1) (mod &n)
                      ==> ?!y. y IN r /\
                               ?h. h IN congruence_subgroup_1 n /\
                                   x = ring_matrix_mul integer_ring h y) /\
                 !k f z. f IN modular_forms k (congruence_subgroup_1 n) /\
                         z IN upper_halfplane
                         ==> fricke_involution n k
                               (hecke_operator_level n m k f) z =
                             complex_zpow (Cx(&m)) (k - &1) *
                             vsum r (\y. modular_slash k y
                                           (fricke_involution n k f) z)`,
  let lemma = prove
   (`!n (p:int^2^2->int^2^2).
          ~(n = 0) /\
          (!y. p y = ring_mat2 (y$2$2) (--(y$2$1 div &n))
                               (--(&n * y$1$2)) (y$1$1))
          ==> (!y. &n divides y$2$1
                   ==> ring_matrix_mul integer_ring
                         (ring_mat2 (&0) (-- &1) (&n) (&0)) (p y) =
                       ring_matrix_mul integer_ring
                         y (ring_mat2 (&0) (-- &1) (&n) (&0)) /\
                       ring_matrix_mul integer_ring
                         (p y) (ring_mat2 (&0) (-- &1) (&n) (&0)) =
                       ring_matrix_mul integer_ring
                         (ring_mat2 (&0) (-- &1) (&n) (&0)) y /\
                       ring_matrix_det integer_ring (p y) =
                       ring_matrix_det integer_ring y /\
                       &n divides (p y)$2$1 /\
                       (p y)$1$1 = y$2$2 /\ (p y)$2$2 = y$1$1) /\
              (!u v:int^2^2.
                     ring_matrix_mul integer_ring
                       (ring_mat2 (&0) (-- &1) (&n) (&0)) u =
                     ring_matrix_mul integer_ring
                       (ring_mat2 (&0) (-- &1) (&n) (&0)) v
                     ==> u = v) /\
              (!g (y:int^2^2).
                     g IN congruence_subgroup_1 n /\ &n divides y$2$1
                     ==> &n divides (ring_matrix_mul integer_ring g y)$2$1)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                IN_CONGRUENCE_SUBGROUP_1_MAT2; INTEGER_MATRIX_MUL_MAT2;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST1_TAC o
        REWRITE_RULE[int_divides]) THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
      REPEAT CONJ_TAC THEN TRY INT_ARITH_TAC THEN
      CONV_TAC INTEGER_RULE;
      REPEAT GEN_TAC THEN
      REWRITE_TAC[INT_MUL_LZERO; INT_ADD_LID; INT_ADD_RID; INT_MUL_LNEG;
                  INT_MUL_LID; INT_EQ_NEG2; INT_EQ_MUL_LCANCEL;
                  INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE]) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h:int^2^2 = ring_mat2 (&0) (-- &1) (&n) (&0)` THEN
  ABBREV_TAC
   `p = \y:int^2^2. ring_mat2 (y$2$2) (--(y$2$1 div &n))
                             (--(&n * y$1$2)) (y$1$1)` THEN
  MP_TAC(SPECL [`n:num`; `p:int^2^2->int^2^2`] lemma) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P") (CONJUNCTS_THEN2
     (LABEL_TAC "LC") (LABEL_TAC "div")))] THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (h:int^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. &n divides y$2$1 ==> (p:int^2^2->int^2^2) (p y) = y) /\
    (!g (y:int^2^2).
           g IN congruence_subgroup_1 n /\ &n divides y$2$1
           ==> ?g'. g' IN congruence_subgroup_1 n /\
                    (p:int^2^2->int^2^2) (ring_matrix_mul integer_ring g y) =
                    ring_matrix_mul integer_ring g' (p y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "pp") (LABEL_TAC "pm")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "LC" MATCH_MP_TAC THEN
      USE_THEN "P" (STRIP_ASSUME_TAC o C MATCH_MP
       (ASSUME `&n divides (y:int^2^2)$2$1`)) THEN
      USE_THEN "P" (MP_TAC o C MATCH_MP
       (ASSUME `&n divides ((p:int^2^2->int^2^2) y)$2$1`)) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`g:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `g:int^2^2`]
        CONGRUENCE_SUBGROUP_1_FRICKE_ALT) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `g':int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "LC" MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `&n divides
        (ring_matrix_mul integer_ring (g:int^2^2) (y:int^2^2))$2$1`
      (fun th -> USE_THEN "P" (MP_TAC o C MATCH_MP th)) THENL
       [USE_THEN "div" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      USE_THEN "P" (MP_TAC o C MATCH_MP
       (ASSUME `&n divides (y:int^2^2)$2$1`)) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
      SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`] HECKE_MATRICES_LEVEL_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "rep")))) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 n`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$1$1 == &1) (mod &n)}`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$2$2 == &1) (mod &n)}`;
    `p:int^2^2->int^2^2`; `p:int^2^2->int^2^2`; `r:int^2^2->bool`]
   MODULAR_COSET_REPRESENTATIVES_IMAGE) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
      USE_THEN "P" (MP_TAC o C MATCH_MP
       (ASSUME `&n divides (y:int^2^2)$2$1`)) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
      USE_THEN "P" (MP_TAC o C MATCH_MP
       (ASSUME `&n divides (y:int^2^2)$2$1`)) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
      USE_THEN "pp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
      USE_THEN "pp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`g:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
      USE_THEN "pm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`g:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
      USE_THEN "pm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "r" ACCEPT_TAC;
      USE_THEN "rep" ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r'") (LABEL_TAC "rep'"))] THEN
  EXISTS_TAC `IMAGE (p:int^2^2->int^2^2) r` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `f:complex->complex`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
          ==> modular_slash k g f w = f w`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN r
        ==> &n divides (y:int^2^2)$2$1 /\
            &0 < ring_matrix_det integer_ring y /\
            &0 < ring_matrix_det integer_ring ((p:int^2^2->int^2^2) y)`
  (LABEL_TAC "ry") THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "r" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(y:int^2^2) IN r`)) THEN
    USE_THEN "r'" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(y:int^2^2) IN r`)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `c = complex_zpow (Cx(&m)) (k - &1)` THEN
  ABBREV_TAC `s = complex_zpow (Cx(sqrt(&n))) k` THEN
  TRANS_TAC EQ_TRANS
   `s * c * vsum r (\y. modular_slash k ((p:int^2^2->int^2^2) y)
                          (modular_slash k h f) z)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[fricke_involution] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `modular_slash k h
        (\w. c * vsum r (\y. modular_slash k y f w)) z` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC(RAND_CONV BETA_CONV) THEN
      EXPAND_TAC "c" THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_REPRESENTATIVES THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_SLASH_CMUL; MODULAR_SLASH_VSUM] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "ry" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(y:int^2^2) IN r`)) THEN
    MP_TAC(SPECL
     [`k:int`; `y:int^2^2`; `h:int^2^2`; `f:complex->complex`; `z:complex`]
     MODULAR_SLASH_MUL) THEN
    MP_TAC(SPECL
     [`k:int`; `h:int^2^2`; `(p:int^2^2->int^2^2) y`; `f:complex->complex`;
      `z:complex`] MODULAR_SLASH_MUL) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    USE_THEN "P" (MP_TAC o C MATCH_MP
     (ASSUME `&n divides (y:int^2^2)$2$1`)) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REFL_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  REWRITE_TAC[COMPLEX_RING `c * x = s * c * y <=> c * x = c * s * y`] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`u:int^2^2`; `v:int^2^2`] THEN STRIP_TAC THEN
    USE_THEN "ry" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u:int^2^2) IN r`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v:int^2^2) IN r`))) THEN
    USE_THEN "pp" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `&n divides (u:int^2^2)$2$1`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `&n divides (v:int^2^2)$2$1`))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; fricke_involution; MODULAR_SLASH_CMUL] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let FRICKE_INVOLUTION_HECKE_OPERATOR_LEVEL = prove
 (`!n m k e f z.
        ~(n = 0) /\ ~(m = 0) /\ (m * e == 1) (mod n) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        z IN upper_halfplane
        ==> fricke_involution n k (hecke_operator_level n m k f) z =
            diamond_operator n k e
              (hecke_operator_level n m k (fricke_involution n k f)) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
          ==> modular_slash k g (fricke_involution n k f) w =
              fricke_involution n k f w`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
      FRICKE_INVOLUTION_MODULAR_FORMS_1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`]
    FRICKE_INVOLUTION_HECKE_OPERATOR_LEVEL_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(int^2^2)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:int`; `f:complex->complex`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `hecke_operator_level n m k
      (diamond_operator n k e (fricke_involution n k f)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_ADJUGATE_REPRESENTATIVES THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involutions W_q on the forms on Gamma_0(n) are           *)
(* self-adjoint for the Petersson product of Gamma_0(n): the adjugate of an  *)
(* Atkin-Lehner matrix for q is again one.                                   *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_INVOLUTION_SELF_ADJOINT = prove
 (`!n q k f g.
        ~(n = 0) /\ q divides n /\ coprime(q,n DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        g IN modular_forms k (congruence_subgroup_0 n) /\
        (f IN cusp_forms k (congruence_subgroup_0 n) \/
         g IN cusp_forms k (congruence_subgroup_0 n))
        ==> petersson_product_on (congruence_subgroup_0 n) k
              (atkin_lehner_involution n q k f) g =
            petersson_product_on (congruence_subgroup_0 n) k
              f (atkin_lehner_involution n q k g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COPRIME_DIV_NONZERO) THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 n subgroup_of modular_group /\
    congruence_subgroup_0 n SUBSET group_carrier modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_0 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_RING_MAT2; LEFT_IMP_EXISTS_THM; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "W"))))) THEN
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
  SUBGOAL_THEN
   `!x:int^2^2.
        x = ring_mat2 a b c d \/ x = ring_mat2 d (--b) (--c) a
        ==> &0 < ring_matrix_det integer_ring x /\
            (!h. h IN congruence_subgroup_0 n
                 ==> ?h'. h' IN congruence_subgroup_0 n /\
                          ring_matrix_mul integer_ring x h =
                          ring_matrix_mul integer_ring h' x) /\
            (!h. h IN congruence_subgroup_0 n
                 ==> ?h'. h' IN congruence_subgroup_0 n /\
                          ring_matrix_mul integer_ring x h' =
                          ring_matrix_mul integer_ring h x)`
  (LABEL_TAC "N") THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "AL" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `x:int^2^2 = ring_mat2 a b c d \/
      x = ring_mat2 d (--b) (--c) a`)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN CONJ_TAC THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THENL
     [MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER;
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER_ALT] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "N" (MP_TAC o SPEC `ring_mat2 a b c d:int^2^2`) THEN
  USE_THEN "N" (MP_TAC o SPEC `ring_mat2 d (--b) (--c) a:int^2^2`) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash k (ring_mat2 a b c d) f IN
    modular_forms k (congruence_subgroup_0 n) /\
    modular_slash k (ring_mat2 d (--b) (--c) a) g IN
    modular_forms k (congruence_subgroup_0 n) /\
    (f IN cusp_forms k (congruence_subgroup_0 n)
     ==> modular_slash k (ring_mat2 a b c d) f IN
         cusp_forms k (congruence_subgroup_0 n)) /\
    (g IN cusp_forms k (congruence_subgroup_0 n)
     ==> modular_slash k (ring_mat2 d (--b) (--c) a) g IN
         cusp_forms k (congruence_subgroup_0 n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
    (MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS ORELSE
     MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS) THEN
    EXISTS_TAC `congruence_subgroup_0 n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_0 n) k
     f (\z. complex_zpow (Cx(sqrt(&q))) k *
            modular_slash k (ring_mat2 d (--b) (--c) a) g z)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "AL" MATCH_MP_TAC THEN
    REWRITE_TAC[]] THEN
  USE_THEN "W" (fun th -> REWRITE_TAC[th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
    lhand o snd) THEN
  REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o snd) THEN
  REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CNJ_ZPOW; CNJ_CX] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_SLASH_ADJOINT THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involutions commute with the T_m, m coprime to n, on the *)
(* forms on Gamma_0(n). For an Atkin-Lehner matrix x for q and an upper      *)
(* triangular matrix g, the matrix y with x y = g x is integral and n        *)
(* divides y$2$1. For g in hecke_matrices m and m coprime to n, y = h g'     *)
(* with g' in hecke_matrices m and h in Gamma_0(n), and x h = h' x with h'   *)
(* in Gamma_0(n): so g x = h' x g', and g |-> g' permutes hecke_matrices m.  *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_ATKIN_LEHNER_PERMUTES = prove
 (`!n q m (x:int^2^2).
        ~(m = 0) /\ coprime(m,n) /\ ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring x = &q /\
        &q divides x$1$1 /\ &n divides x$2$1 /\ &q divides x$2$2
        ==> ?p. p permutes hecke_matrices m /\
                !g. g IN hecke_matrices m
                    ==> ?h. h IN congruence_subgroup_0 n /\
                            ring_matrix_mul integer_ring g x =
                            ring_matrix_mul integer_ring h
                              (ring_matrix_mul integer_ring x (p g))`,
  let lemma1 = prove
   (`!n q (x:int^2^2) (g:int^2^2).
          ~(q = 0) /\ q divides n /\
          ring_matrix_det integer_ring x = &q /\
          &q divides x$1$1 /\ &n divides x$2$1 /\ &q divides x$2$2 /\
          g$2$1 = &0
          ==> ?y:int^2^2.
                  &n divides y$2$1 /\
                  ring_matrix_mul integer_ring x y =
                  ring_matrix_mul integer_ring g x`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`x1:int`; `x2:int`; `x3:int`; `x4:int`;
      `a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    UNDISCH_THEN `c:int = &0` SUBST_ALL_TAC THEN
    UNDISCH_TAC `q divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `(&q:int) divides x1` THEN
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `(&(q * r):int) divides x3` THEN
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `(&q:int) divides x4` THEN
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST_ALL_TAC) THEN
    EXISTS_TAC
     `ring_mat2
       (a * &q * s * u + b * (&q * &r) * t * u - d * x2 * &r * t)
       (u * (a * x2 + b * &q * u - d * x2))
       ((&q * &r) * t * (d * s - a * s - b * &r * t))
       (d * &q * s * u - a * x2 * &r * t - b * (&q * &r) * t * u):int^2^2` THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    UNDISCH_TAC `~(q = 0)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN `&q * s * u - x2 * &r * t:int = &1` MP_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
      CONV_TAC INT_RING])
  and lemma2 = prove
   (`!n m (h:int^2^2) (g:int^2^2).
          ~(m = 0) /\ coprime(m,n) /\
          h IN group_carrier modular_group /\ g IN hecke_matrices m /\
          &n divides (ring_matrix_mul integer_ring h g)$2$1
          ==> h IN congruence_subgroup_0 n`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_HECKE_MATRICES_MAT2;
                 IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
                 RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[num_coprime] THEN
    MAP_EVERY X_GEN_TAC
     [`h1:int`; `h2:int`; `h3:int`; `h4:int`;
      `a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `c:int = &0` SUBST_ALL_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(&n:int) divides h3 * a + h4 * &0`; `a * d:int = &m`;
      `coprime(&m:int,&n)`] THEN
    CONV_TAC INTEGER_RULE) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN hecke_matrices m
        ==> ?g'. g' IN hecke_matrices m /\
                 ?h. h IN congruence_subgroup_0 n /\
                     ring_matrix_mul integer_ring g x =
                     ring_matrix_mul integer_ring h
                       (ring_matrix_mul integer_ring x g')`
  MP_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `q:num`; `x:int^2^2`; `g:int^2^2`] lemma1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `g IN hecke_matrices m` THEN
      REWRITE_TAC[IN_HECKE_MATRICES] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
      DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (y:int^2^2) = &m`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`x:int^2^2`; `y:int^2^2`] INTEGER_MATRIX_DET_MUL) THEN
      MP_TAC(SPECL [`g:int^2^2`; `x:int^2^2`] INTEGER_MATRIX_DET_MUL) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `~(q = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`m:num`; `y:int^2^2`] HECKE_MATRICES_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` (X_CHOOSE_THEN `g':int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST_ALL_TAC)))) THEN
    SUBGOAL_THEN `(h:int^2^2) IN congruence_subgroup_0 n` ASSUME_TAC THENL
     [MATCH_MP_TAC lemma2 THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `g':int^2^2`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `q:num`; `x:int^2^2`; `h:int^2^2`]
      CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g':int^2^2` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `h':int^2^2` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul integer_ring (x:int^2^2)
        (ring_matrix_mul integer_ring (h:int^2^2) (g':int^2^2))` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` (LABEL_TAC "p"))] THEN
  SUBGOAL_THEN
   `!g1 g2. g1 IN hecke_matrices m /\ g2 IN hecke_matrices m /\
            (p:int^2^2->int^2^2) g1 = p g2
            ==> g1 = g2`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "p" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(g1:int^2^2) IN hecke_matrices m`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(g2:int^2^2) IN hecke_matrices m`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h2:int^2^2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `h1:int^2^2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `h1 IN group_carrier modular_group /\
      h2 IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(h1:int^2^2) IN congruence_subgroup_0 n`;
        UNDISCH_TAC `(h2:int^2^2) IN congruence_subgroup_0 n`] THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`m:num`; `ring_matrix_1 integer_ring:int^2^2`;
      `group_mul modular_group h1 (group_inv modular_group h2):int^2^2`;
      `g1:int^2^2`; `g2:int^2^2`] HECKE_MATRICES_UNIQUE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MODULAR_GROUP_ID; GROUP_ID];
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_GROUP_MUL] THEN
    MP_TAC(ISPECL
     [`g1:int^2^2`;
      `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (h1:int^2^2)
          (group_inv modular_group h2))
        (g2:int^2^2)`;
      `x:int^2^2`] INTEGER_MATRIX_MUL_RCANCEL) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MODULAR_GROUP_MATRIX_MUL_CANCEL];
    ALL_TAC] THEN
  EXISTS_TAC
   `\g. if g IN hecke_matrices m then (p:int^2^2->int^2^2) g else g` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) PERMUTES_FINITE_INJECTIVE o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; DISCH_THEN SUBST1_TAC] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "p" (MP_TAC o C MATCH_MP
       (ASSUME `(g:int^2^2) IN hecke_matrices m`)) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`g1:int^2^2`; `g2:int^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "p" (MP_TAC o C MATCH_MP
     (ASSUME `(g:int^2^2) IN hecke_matrices m`)) THEN
    SIMP_TAC[]]);;

let ATKIN_LEHNER_INVOLUTION_HECKE_OPERATOR_LEVEL = prove
 (`!n q m k f z.
        q divides n /\ coprime(q,n DIV q) /\ ~(m = 0) /\ coprime(m,n) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k (hecke_operator_level n m k f) z =
            hecke_operator_level n m k (atkin_lehner_involution n q k f) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COPRIME_DIV_NONZERO) THEN
  SUBGOAL_THEN
   `{g:int^2^2 | g IN hecke_matrices m /\ coprime(g$1$1,&n)} =
    hecke_matrices m`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:int^2^2` THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> (p /\ q <=> p)`) THEN
    REWRITE_TAC[IN_HECKE_MATRICES] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
     (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; GSYM num_coprime] THEN
    UNDISCH_TAC `coprime(a * d:num,n)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(hecke_matrices m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g w. g IN congruence_subgroup_0 n /\ w IN upper_halfplane
           ==> modular_slash k g f w = f w) /\
    (!g w. g IN congruence_subgroup_0 n /\ w IN upper_halfplane
           ==> modular_slash k g (atkin_lehner_involution n q k f) w =
               atkin_lehner_involution n q k f w)`
  (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "invW")) THENL
   [MP_TAC(SPECL [`n:num`; `q:num`; `k:int`; `f:complex->complex`]
      ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `f IN modular_forms k (congruence_subgroup_0 n)` THEN
    SIMP_TAC[IN_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `atkin_lehner_involution n q k f`;
    `z:complex`] HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `atkin_lehner_involution n q k
     (\w. complex_zpow (Cx(&m)) (k - &1) *
          vsum {g:int^2^2 | g IN hecke_matrices m /\ coprime(g$1$1,&n)}
               (\g. modular_slash k g f w)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `w:complex`]
     HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_CMUL] THEN
  ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_VSUM] THEN
  REWRITE_TAC[ETA_AX] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])))))) THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `m:num`; `x:int^2^2`]
    HECKE_MATRICES_ATKIN_LEHNER_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "perm") (LABEL_TAC "conj"))) THEN
  TRANS_TAC EQ_TRANS
   `vsum (hecke_matrices m)
         ((\g. complex_zpow (Cx(sqrt(&q))) k *
               modular_slash k g (modular_slash k x f) z) o
          (p:int^2^2->int^2^2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_INJECTION THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "perm" (fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th;
                  MATCH_MP PERMUTES_INJECTIVE th]) THEN
    SIMP_TAC[]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  USE_THEN "conj" (MP_TAC o C MATCH_MP
   (ASSUME `(g:int^2^2) IN hecke_matrices m`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:int^2^2->int^2^2) g IN hecke_matrices m` ASSUME_TAC THENL
   [USE_THEN "perm" (fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (g:int^2^2) = &m /\
    ring_matrix_det integer_ring ((p:int^2^2->int^2^2) g) = &m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HECKE_MATRICES_DET THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `x:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  MP_TAC(SPECL
   [`k:int`; `x:int^2^2`; `(p:int^2^2->int^2^2) g`; `f:complex->complex`;
    `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULAR_SLASH_MUL_INVARIANT_GEN THEN
  EXISTS_TAC `congruence_subgroup_0 n` THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_OF_NUM_MUL; INT_OF_NUM_LT;
                  LT_MULT; LT_NZ] THEN
  MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvalues. On a cusp form f that is not 0, an eigenvalue b of <d> has   *)
(* absolute value 1, and an eigenvalue a of T_m, m coprime to n, satisfies   *)
(* cnj a = cnj b * a if <m> f = b f; for a form with character c this is     *)
(* cnj a = cnj(c m) * a. Eigenfunctions with different eigenvalues are       *)
(* orthogonal, and so are forms with different characters.                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_EIGENVALUE_NORM = prove
 (`!n k d f b.
        ~(n = 0) /\ coprime(d,n) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> diamond_operator n k d f z = b * f z)
        ==> norm b = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `f:complex->complex`; `f:complex->complex`]
   DIAMOND_OPERATOR_UNITARY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 n) k
      (diamond_operator n k d f) (diamond_operator n k d f) =
    petersson_product_on (congruence_subgroup_1 n) k
      (\z. b * f z) (\z. b * f z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LMUL; PETERSSON_PRODUCT_ON_RMUL;
               MODULAR_FORMS_CMUL] THEN
  MP_TAC(SPECL
   [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`]
   PETERSSON_PRODUCT_ON_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
   `b * c * p = p ==> ~(p = Cx(&0)) ==> b * c = Cx(&1)`)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN
  REWRITE_TAC[REAL_RING `x pow 2 = &1 <=> x = &1 \/ x = -- &1`] THEN
  MP_TAC(ISPEC `b:complex` NORM_POS_LE) THEN REAL_ARITH_TAC);;

let HECKE_OPERATOR_LEVEL_EIGENVALUE = prove
 (`!n m k f a b.
        ~(n = 0) /\ ~(m = 0) /\ coprime(m,n) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n m k f z = a * f z) /\
        (!z. z IN upper_halfplane ==> diamond_operator n k m f z = b * f z)
        ==> norm b = &1 /\ cnj a = cnj b * a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_EIGENVALUE_NORM THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `k:int`; `m:num`; `f:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `f:complex->complex`]
   HECKE_OPERATOR_LEVEL_ADJOINT_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 n) k
      (hecke_operator_level n m k f) (diamond_operator n k m f) =
    petersson_product_on (congruence_subgroup_1 n) k
      (\z. a * f z) (\z. b * f z) /\
    petersson_product_on (congruence_subgroup_1 n) k
      f (hecke_operator_level n m k f) =
    petersson_product_on (congruence_subgroup_1 n) k f (\z. a * f z)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LMUL; PETERSSON_PRODUCT_ON_RMUL;
               MODULAR_FORMS_CMUL] THEN
  MP_TAC(SPECL
   [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`]
   PETERSSON_PRODUCT_ON_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let HECKE_OPERATOR_LEVEL_EIGENVALUE_CHARACTER = prove
 (`!n m k c f a.
        ~(n = 0) /\ dirichlet_character n c /\ ~(m = 0) /\ coprime(m,n) /\
        f IN cusp_forms_character k n c /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n m k f z = a * f z)
        ==> cnj a = cnj(c m) * a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `a:complex`;
    `(c:num->complex) m`] HECKE_OPERATOR_LEVEL_EIGENVALUE) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER]);;

let DIAMOND_OPERATOR_EIGENFUNCTIONS_ORTHOGONAL = prove
 (`!n k d f g b b'.
        ~(n = 0) /\ coprime(d,n) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        g IN cusp_forms k (congruence_subgroup_1 n) /\
        (!z. z IN upper_halfplane ==> diamond_operator n k d f z = b * f z) /\
        (!z. z IN upper_halfplane
             ==> diamond_operator n k d g z = b' * g z) /\
        ~(b = b')
        ==> petersson_product_on (congruence_subgroup_1 n) k f g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `!z. z IN upper_halfplane ==> (g:complex->complex) z = Cx(&0)`
  THENL
   [MP_TAC(ISPECL
     [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
      `f:complex->complex`; `\z:complex. Cx(&0)`; `g:complex->complex`]
     PETERSSON_PRODUCT_ON_EQ) THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_RZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `g:complex->complex`; `b':complex`]
   DIAMOND_OPERATOR_EIGENVALUE_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `f:complex->complex`; `g:complex->complex`]
   DIAMOND_OPERATOR_UNITARY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_CUSP_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 n) k
      (diamond_operator n k d f) (diamond_operator n k d g) =
    petersson_product_on (congruence_subgroup_1 n) k
      (\z. b * f z) (\z. b' * g z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LMUL; PETERSSON_PRODUCT_ON_RMUL;
               MODULAR_FORMS_CMUL; CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[COMPLEX_MUL_CNJ; COMPLEX_POW_2]
   `norm(z:complex) = &1 ==> z * cnj z = Cx(&1) pow 2`)) THEN
  UNDISCH_TAC `~(b:complex = b')` THEN CONV_TAC COMPLEX_FIELD);;

let HECKE_OPERATOR_LEVEL_EIGENFUNCTIONS_ORTHOGONAL = prove
 (`!n m k f g a a' b.
        ~(n = 0) /\ ~(m = 0) /\ coprime(m,n) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        g IN cusp_forms k (congruence_subgroup_1 n) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n m k f z = a * f z) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level n m k g z = a' * g z) /\
        (!z. z IN upper_halfplane ==> diamond_operator n k m g z = b * g z) /\
        ~(a = a')
        ==> petersson_product_on (congruence_subgroup_1 n) k f g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `!z. z IN upper_halfplane ==> (g:complex->complex) z = Cx(&0)`
  THENL
   [MP_TAC(ISPECL
     [`congruence_subgroup_1 n`; `k:int`; `f:complex->complex`;
      `f:complex->complex`; `\z:complex. Cx(&0)`; `g:complex->complex`]
     PETERSSON_PRODUCT_ON_EQ) THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_RZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `g:complex->complex`; `a':complex`;
    `b:complex`] HECKE_OPERATOR_LEVEL_EIGENVALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
   HECKE_OPERATOR_LEVEL_ADJOINT_ALT) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 n) k
      (hecke_operator_level n m k f) (diamond_operator n k m g) =
    petersson_product_on (congruence_subgroup_1 n) k
      (\z. a * f z) (\z. b * g z) /\
    petersson_product_on (congruence_subgroup_1 n) k
      f (hecke_operator_level n m k g) =
    petersson_product_on (congruence_subgroup_1 n) k f (\z. a' * g z)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LMUL; PETERSSON_PRODUCT_ON_RMUL;
               MODULAR_FORMS_CMUL; CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[COMPLEX_MUL_CNJ; COMPLEX_POW_2]
   `norm(z:complex) = &1 ==> z * cnj z = Cx(&1) pow 2`)) THEN
  UNDISCH_TAC `~(a:complex = a')` THEN CONV_TAC COMPLEX_FIELD);;

let MODULAR_FORMS_CHARACTER_ORTHOGONAL = prove
 (`!n k c c' f g.
        ~(n = 0) /\ dirichlet_character n c /\ dirichlet_character n c' /\
        ~(c = c') /\
        f IN modular_forms_character k n c /\
        g IN modular_forms_character k n c' /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k f g = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n)) /\
    f IN modular_forms k (congruence_subgroup_1 n) /\
    g IN modular_forms k (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN `?d. ~((c:num->complex) d = c' d)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d:num,n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_SYM]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `f:complex->complex`; `g:complex->complex`]
   DIAMOND_OPERATOR_UNITARY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on (congruence_subgroup_1 n) k
      (diamond_operator n k d f) (diamond_operator n k d g) =
    petersson_product_on (congruence_subgroup_1 n) k
      (\z. c d * f z) (\z. c' d * g z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORMS_CMUL] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[CUSP_FORMS_CMUL];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o lhand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`n:num`; `c':num->complex`; `d:num`]
    DIRICHLET_CHARACTER_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[COMPLEX_MUL_CNJ; COMPLEX_POW_2]
   `norm(z:complex) = &1 ==> z * cnj z = Cx(&1) pow 2`)) THEN
  UNDISCH_TAC `~((c:num->complex) d = c' d)` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Two consequences for eigenfunctions. The q-coefficients a(m), m coprime   *)
(* to n, of a cusp form with character c that is a normalized eigenfunction  *)
(* of the T_m with m coprime to n satisfy a(m) = c(m) cnj(a(m)). A form on   *)
(* Gamma_1(n), not 0, that is an eigenfunction of all <d> with d coprime to  *)
(* n has a Dirichlet character: the eigenvalues are multiplicative in d,     *)
(* depend only on d mod n and do not vanish.                                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_CNJ = prove
 (`!n k c f lam m.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_forms_character k n c /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!m z. ~(m = 0) /\ coprime(m,n) /\ z IN upper_halfplane
               ==> hecke_operator_level n m k f z = lam m * f z) /\
        ~(m = 0) /\ coprime(m,n)
        ==> qcoefficient (&1) f m = c m * cnj(qcoefficient (&1) f m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `lam:num->complex`] HECKE_EIGENFORM_LEVEL_QCOEFFICIENT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `k:int`; `c:num->complex`; `f:complex->complex`;
    `(lam:num->complex) m`] HECKE_OPERATOR_LEVEL_EIGENVALUE_CHARACTER) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(SPECL
     [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`]
     MODULAR_FORMS_EQ_0) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    ASM_REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `m:num`]
    DIRICHLET_CHARACTER_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[COMPLEX_MUL_CNJ]
   `norm(z:complex) = &1 ==> z * cnj z = Cx(&1) pow 2`)) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The basis of eigenforms. Let u be a submodule of the module of the cusp   *)
(* forms on Gamma_1(n) that T_m and <d> map into itself for m and d coprime  *)
(* to n. Then u is spanned by a finite set b of pairwise orthogonal common   *)
(* eigenfunctions of these operators, every f in u is the sum over g in b of *)
(* (<f,g> / <g,g>) g, and each g in b has a Dirichlet character. The         *)
(* operators <d> T_m with d and m coprime to n commute, and the adjoint of   *)
(* <d> T_m is <e> T_m with d m e == 1 (mod n), so the general theorem on     *)
(* commuting families that are closed under adjoints applies.                *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_HECKE_EIGENBASIS_SUBMODULE = prove
 (`!n k u.
        ~(n = 0) /\
        submodule complex_ring
          (cusp_forms_module k (congruence_subgroup_1 n)) u /\
        (!f m. f IN u /\ ~(m = 0) /\ coprime(m,n)
               ==> RESTRICTION upper_halfplane
                     (hecke_operator_level n m k f) IN u) /\
        (!f d. f IN u /\ coprime(d,n)
               ==> RESTRICTION upper_halfplane
                     (diamond_operator n k d f) IN u)
        ==> ?b. FINITE b /\ b SUBSET u /\
                module_independent complex_ring
                  (cusp_forms_module k (congruence_subgroup_1 n)) b /\
                module_span complex_ring
                  (cusp_forms_module k (congruence_subgroup_1 n)) b = u /\
                (!g. g IN b
                     ==> ~(!z. z IN upper_halfplane ==> g z = Cx(&0))) /\
                (!g m. g IN b /\ ~(m = 0) /\ coprime(m,n)
                       ==> ?a. !z. z IN upper_halfplane
                                   ==> hecke_operator_level n m k g z =
                                       a * g z) /\
                (!g d. g IN b /\ coprime(d,n)
                       ==> ?a. !z. z IN upper_halfplane
                                   ==> diamond_operator n k d g z =
                                       a * g z) /\
                (!g. g IN b
                     ==> ?c. dirichlet_character n c /\
                             g IN cusp_forms_character k n c) /\
                (!g h. g IN b /\ h IN b /\ ~(g = h)
                       ==> petersson_product_on (congruence_subgroup_1 n) k
                             g h = Cx(&0)) /\
                (!f z. f IN u /\ z IN upper_halfplane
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
  let lemma1 = prove
   (`!n k d d' m m' f z.
          ~(m = 0) /\ ~(m' = 0) /\
          f IN modular_forms k (congruence_subgroup_1 n) /\
          z IN upper_halfplane
          ==> diamond_operator n k d
                (hecke_operator_level n m k
                  (RESTRICTION upper_halfplane
                    (diamond_operator n k d'
                      (hecke_operator_level n m' k f)))) z =
              diamond_operator n k (d * d')
                (hecke_operator_level n m k
                  (hecke_operator_level n m' k f)) z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
            ==> modular_slash k g (hecke_operator_level n m' k f) w =
                hecke_operator_level n m' k f w`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN
      ASM_SMT_TAC[IN_MODULAR_FORMS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `diamond_operator n k d
        (diamond_operator n k d'
          (hecke_operator_level n m k (hecke_operator_level n m' k f))) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_RESTRICTION] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIAMOND_OPERATOR_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    congruence_subgroup_1 n SUBSET group_carrier modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN u
        ==> x IN cusp_forms k (congruence_subgroup_1 n) /\
            x IN modular_forms k (congruence_subgroup_1 n) /\
            x IN EXTENSIONAL upper_halfplane /\
            (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
                   ==> modular_slash k g x w = x w)`
  (LABEL_TAC "u") THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
      `SND(cusp_forms_module k (congruence_subgroup_1 n))`;
      `u:(complex->complex)->bool`] SUBMODULE_IMP_SUBSET) THEN
    ASM_SIMP_TAC[PAIR; CARRIER_CUSP_FORMS_MODULE; SUBSET; IN_INTER] THEN
    SMT_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; IN_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `cusp_forms_module k (congruence_subgroup_1 n)`;
    `petersson_product_on (congruence_subgroup_1 n) k`;
    `{(\f. RESTRICTION upper_halfplane
             (diamond_operator n k d (hecke_operator_level n m k f))) |
      d,m | coprime(d,n) /\ ~(m = 0) /\ coprime(m,n)}`;
    `u:(complex->complex)->bool`]
   MODULE_ORTHOGONAL_EIGENBASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  MODULE_CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV;
                  COMPLEX_RING_DIV] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
      ASM_SIMP_TAC[CUSP_FORMS_MODULE_FINITE_DIMENSION];
      X_GEN_TAC `y:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_ON THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`congruence_subgroup_1 n`; `k:int`; `x:complex->complex`;
        `y:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
      ASM_SIMP_TAC[CNJ_CX];
      X_GEN_TAC `x:complex->complex` THEN STRIP_TAC THEN
      REWRITE_TAC[CUSP_FORMS_MODULE] THEN
      SUBGOAL_THEN `x = RESTRICTION upper_halfplane (x:complex->complex)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RESTRICTION_FIXPOINT];
        ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      MP_TAC(ISPECL
       [`congruence_subgroup_1 n`; `k:int`; `x:complex->complex`]
       PETERSSON_PRODUCT_ON_EQ_0) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`d:num`; `m:num`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\f. RESTRICTION upper_halfplane
                 (diamond_operator n k d (hecke_operator_level n m k f))) =
          (\f. RESTRICTION upper_halfplane (diamond_operator n k d f)) o
          (\f. RESTRICTION upper_halfplane (hecke_operator_level n m k f))`
        SUBST1_TAC THENL
         [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
          REWRITE_TAC[o_THM; RESTRICTION_EXTENSION] THEN
          SIMP_TAC[DIAMOND_OPERATOR_RESTRICTION];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `cusp_forms_module k (congruence_subgroup_1 n)` THEN
          ASM_SIMP_TAC[MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL_CUSP_FORMS;
                       MODULE_HOMOMORPHISM_DIAMOND_OPERATOR_CUSP_FORMS]];
        X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `RESTRICTION upper_halfplane
            (diamond_operator n k d (hecke_operator_level n m k x)) =
          RESTRICTION upper_halfplane
            (diamond_operator n k d
              (RESTRICTION upper_halfplane (hecke_operator_level n m k x)))`
        SUBST1_TAC THENL
         [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
          SIMP_TAC[DIAMOND_OPERATOR_RESTRICTION];
          ASM_SIMP_TAC[]]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[lemma1] THEN
      SUBST1_TAC(SPECL [`d':num`; `d:num`] MULT_SYM) THEN
      MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_COMMUTE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`d:num`; `m:num`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`d:num`; `1`; `n:num`] CONG_SOLVE) THEN
      MP_TAC(SPECL [`m:num`; `1`; `n:num`] CONG_SOLVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `m1:num`) THEN
      DISCH_THEN(X_CHOOSE_TAC `d1:num`) THEN
      EXISTS_TAC
       `\f. RESTRICTION upper_halfplane
              (diamond_operator n k (m1 * d1)
                (hecke_operator_level n m k f))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`m1 * d1:num`; `m:num`] THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`(d * d1 == 1) (mod n)`; `(m * m1 == 1) (mod n)`] THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `petersson_product_on (congruence_subgroup_1 n) k
         (diamond_operator n k d (hecke_operator_level n m k x)) y` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[RESTRICTION];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `petersson_product_on (congruence_subgroup_1 n) k
         x (diamond_operator n k (m1 * d1)
             (hecke_operator_level n m k y))` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
        ASM_SIMP_TAC[RESTRICTION]] THEN
      MP_TAC(SPECL
       [`n:num`; `k:int`; `d:num`; `d1:num`;
        `hecke_operator_level n m k x`; `y:complex->complex`]
       DIAMOND_OPERATOR_ADJOINT) THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL
       [`n:num`; `m:num`; `k:int`; `m1:num`; `x:complex->complex`;
        `diamond_operator n k d1 y`] HECKE_OPERATOR_LEVEL_ADJOINT) THEN
      ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `diamond_operator n k m1
          (diamond_operator n k d1 (hecke_operator_level n m k y)) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC DIAMOND_OPERATOR_HECKE_OPERATOR_LEVEL THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC DIAMOND_OPERATOR_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(complex->complex)->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "eig")
         (LABEL_TAC "exp" o GSYM)))))))) THEN
  EXISTS_TAC `b:(complex->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN b
        ==> g IN cusp_forms k (congruence_subgroup_1 n) /\
            g IN modular_forms k (congruence_subgroup_1 n) /\
            g IN EXTENSIONAL upper_halfplane /\
            (!x w. x IN congruence_subgroup_1 n /\ w IN upper_halfplane
                   ==> modular_slash k x g w = g w) /\
            ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
            ~(petersson_product_on (congruence_subgroup_1 n) k g g = Cx(&0))`
  (LABEL_TAC "b") THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:complex->complex) IN u` ASSUME_TAC THENL
     [UNDISCH_TAC `(b:(complex->complex)->bool) SUBSET u` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(g:complex->complex) IN u`)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "nz" (MP_TAC o C MATCH_MP
       (ASSUME `(g:complex->complex) IN b`)) THEN
      REWRITE_TAC[CUSP_FORMS_MODULE] THEN
      SUBGOAL_THEN `g = RESTRICTION upper_halfplane (g:complex->complex)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
        ASM_REWRITE_TAC[RESTRICTION_EXTENSION]];
      MP_TAC(ISPECL
       [`congruence_subgroup_1 n`; `k:int`; `g:complex->complex`]
       PETERSSON_PRODUCT_ON_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g d. g IN b /\ coprime(d,n)
          ==> ?a. !z. z IN upper_halfplane
                      ==> diamond_operator n k d g z = a * g z`
  (LABEL_TAC "eD") THENL
   [MAP_EVERY X_GEN_TAC [`g:complex->complex`; `d:num`] THEN STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPECL
     [`g:complex->complex`;
      `\f. RESTRICTION upper_halfplane
             (diamond_operator n k d (hecke_operator_level n 1 k f))`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`d:num`; `1`] THEN
      ASM_REWRITE_TAC[COPRIME_1; ARITH_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:complex` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_1 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `m:num`] THEN STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPECL
     [`g:complex->complex`;
      `\f. RESTRICTION upper_halfplane
             (diamond_operator n k 1 (hecke_operator_level n m k f))`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`1`; `m:num`] THEN
      ASM_REWRITE_TAC[COPRIME_1];
      ALL_TAC] THEN
    REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:complex` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIAMOND_OPERATOR_1 THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_INVARIANT THEN ASM_SIMP_TAC[];
    USE_THEN "eD" ACCEPT_TAC;
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER_CUSP_FORMS THEN
    USE_THEN "b" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(g:complex->complex) IN b`)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "eD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "exp" (MP_TAC o C MATCH_MP
     (ASSUME `(f:complex->complex) IN u`)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_CUSP_FORMS_MODULE o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[last(CONJUNCTS CUSP_FORMS_MODULE)] THEN
      MATCH_MP_TAC IN_CUSP_FORMS_MODULE THEN
      MATCH_MP_TAC CUSP_FORMS_CMUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `z:complex`) THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[CUSP_FORMS_MODULE; RESTRICTION_DEFINED];
    MAP_EVERY X_GEN_TAC
     [`f:complex->complex`; `c:(complex->complex)->complex`] THEN
    DISCH_TAC THEN X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `petersson_product_on (congruence_subgroup_1 n) k f h =
      c h * petersson_product_on (congruence_subgroup_1 n) k h h`
    MP_TAC THENL
     [ALL_TAC;
      USE_THEN "b" (MP_TAC o last o CONJUNCTS o C MATCH_MP
       (ASSUME `(h:complex->complex) IN b`)) THEN
      CONV_TAC COMPLEX_FIELD] THEN
    TRANS_TAC EQ_TRANS
     `petersson_product_on (congruence_subgroup_1 n) k
       (\z. vsum b (\g. (c:(complex->complex)->complex) g * g z)) h` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`congruence_subgroup_1 n`; `k:int`;
      `\g z. (c:(complex->complex)->complex) g * g z`;
      `h:complex->complex`; `b:(complex->complex)->bool`]
     PETERSSON_PRODUCT_ON_LVSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FORMS_CMUL; CUSP_FORMS_CMUL];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum b (\g. if g = h
                  then (c:(complex->complex)->complex) h *
                       petersson_product_on (congruence_subgroup_1 n) k h h
                  else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]]]);;

(* ------------------------------------------------------------------------- *)
(* The cusp forms on Gamma_1(n): a basis of the module, and the same in      *)
(* terms of functions.                                                       *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_MODULE_HECKE_EIGENBASIS = prove
 (`!n k. ~(n = 0)
         ==> ?b. module_basis complex_ring
                   (cusp_forms_module k (congruence_subgroup_1 n)) b /\
                 (!g h. g IN b /\ h IN b /\ ~(g = h)
                        ==> petersson_product_on (congruence_subgroup_1 n) k
                              g h = Cx(&0)) /\
                 (!g m. g IN b /\ ~(m = 0) /\ coprime(m,n)
                        ==> ?a. !z. z IN upper_halfplane
                                    ==> hecke_operator_level n m k g z =
                                        a * g z) /\
                 (!g d. g IN b /\ coprime(d,n)
                        ==> ?a. !z. z IN upper_halfplane
                                    ==> diamond_operator n k d g z =
                                        a * g z) /\
                 (!g. g IN b
                      ==> ?c. dirichlet_character n c /\
                              g IN cusp_forms_character k n c) /\
                 (!x. x IN group_carrier
                       (FST(cusp_forms_module k (congruence_subgroup_1 n)))
                      ==> x = group_sum
                               (FST(cusp_forms_module k
                                     (congruence_subgroup_1 n))) b
                               (\g. SND(cusp_forms_module k
                                         (congruence_subgroup_1 n))
                                     (petersson_product_on
                                        (congruence_subgroup_1 n) k x g /
                                      petersson_product_on
                                        (congruence_subgroup_1 n) k g g)
                                     g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n SUBSET group_carrier modular_group`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `group_carrier(FST(cusp_forms_module k (congruence_subgroup_1 n)))`]
   CUSP_FORMS_HECKE_EIGENBASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`;
        `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
        `SND(cusp_forms_module k (congruence_subgroup_1 n))`]
       SUBMODULE_CARRIER) THEN
      REWRITE_TAC[PAIR; MODULE_CUSP_FORMS_MODULE];
      ASM_SIMP_TAC[CARRIER_CUSP_FORMS_MODULE; IN_INTER;
                   RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_EQ THENL
       [EXISTS_TAC `hecke_operator_level n m k f`;
        EXISTS_TAC `diamond_operator n k d f`] THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS;
                   DIAMOND_OPERATOR_CUSP_FORMS; RESTRICTION]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(complex->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bu")
   (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 (LABEL_TAC "span")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "eT")
     (CONJUNCTS_THEN2 (LABEL_TAC "eD") (CONJUNCTS_THEN2 (LABEL_TAC "ch")
      (CONJUNCTS_THEN2 (LABEL_TAC "orth")
       (CONJUNCTS_THEN2 (LABEL_TAC "exp") (K ALL_TAC))))))))))) THEN
  SUBGOAL_THEN
   `!g. g IN b ==> g IN cusp_forms k (congruence_subgroup_1 n)`
  (LABEL_TAC "bc") THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "bu" (MP_TAC o SPEC `g:complex->complex` o
      REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_INTER; MATCH_MP CARRIER_CUSP_FORMS_MODULE (ASSUME
     `congruence_subgroup_1 n SUBSET group_carrier modular_group`)] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "span" MP_TAC THEN REMOVE_THEN "ind" MP_TAC THEN
    SPEC_TAC(`cusp_forms_module k (congruence_subgroup_1 n)`,
             `M:((complex->complex)group)#
                (complex->(complex->complex)->(complex->complex))`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_basis; FST] THEN SIMP_TAC[];
    USE_THEN "orth" ACCEPT_TAC;
    USE_THEN "eT" ACCEPT_TAC;
    USE_THEN "eD" ACCEPT_TAC;
    USE_THEN "ch" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_CUSP_FORMS_MODULE o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[last(CONJUNCTS CUSP_FORMS_MODULE)] THEN
    MATCH_MP_TAC IN_CUSP_FORMS_MODULE THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN USE_THEN "bc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `x = RESTRICTION upper_halfplane (x:complex->complex)`
   (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
  THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
    UNDISCH_TAC
     `x IN
      group_carrier(FST(cusp_forms_module k (congruence_subgroup_1 n)))` THEN
    REWRITE_TAC[IN_INTER; MATCH_MP CARRIER_CUSP_FORMS_MODULE (ASSUME
     `congruence_subgroup_1 n SUBSET group_carrier modular_group`)] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "exp" (MP_TAC o SPECL [`x:complex->complex`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION] THEN
  ASM_REWRITE_TAC[]);;

let CUSP_FORMS_LEVEL_HECKE_EIGENBASIS = prove
 (`!n k. ~(n = 0)
         ==> ?b. FINITE b /\
                 CARD b =
                 module_dimension complex_ring
                  (cusp_forms_module k (congruence_subgroup_1 n)) /\
                 (!g. g IN b
                      ==> g IN cusp_forms k (congruence_subgroup_1 n) /\
                          ~(!z. z IN upper_halfplane ==> g z = Cx(&0))) /\
                 (!g m. g IN b /\ ~(m = 0) /\ coprime(m,n)
                        ==> ?a. !z. z IN upper_halfplane
                                    ==> hecke_operator_level n m k g z =
                                        a * g z) /\
                 (!g d. g IN b /\ coprime(d,n)
                        ==> ?a. !z. z IN upper_halfplane
                                    ==> diamond_operator n k d g z =
                                        a * g z) /\
                 (!g. g IN b
                      ==> ?c. dirichlet_character n c /\
                              g IN cusp_forms_character k n c) /\
                 (!g h. g IN b /\ h IN b /\
                        (!z. z IN upper_halfplane ==> g z = h z)
                        ==> g = h) /\
                 (!g h. g IN b /\ h IN b /\ ~(g = h)
                        ==> petersson_product_on (congruence_subgroup_1 n) k
                              g h = Cx(&0)) /\
                 (!f z. f IN cusp_forms k (congruence_subgroup_1 n) /\
                        z IN upper_halfplane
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
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    congruence_subgroup_1 n SUBSET group_carrier modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `group_carrier(FST(cusp_forms_module k (congruence_subgroup_1 n)))`]
   CUSP_FORMS_HECKE_EIGENBASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`;
        `FST(cusp_forms_module k (congruence_subgroup_1 n))`;
        `SND(cusp_forms_module k (congruence_subgroup_1 n))`]
       SUBMODULE_CARRIER) THEN
      REWRITE_TAC[PAIR; MODULE_CUSP_FORMS_MODULE];
      ASM_SIMP_TAC[CARRIER_CUSP_FORMS_MODULE; IN_INTER;
                   RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_EQ THENL
       [EXISTS_TAC `hecke_operator_level n m k f`;
        EXISTS_TAC `diamond_operator n k d f`] THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS;
                   DIAMOND_OPERATOR_CUSP_FORMS; RESTRICTION]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_CUSP_FORMS_MODULE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(complex->complex)->bool` THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 (LABEL_TAC "span")
    (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "eT")
     (CONJUNCTS_THEN2 (LABEL_TAC "eD") (CONJUNCTS_THEN2 (LABEL_TAC "ch")
      (CONJUNCTS_THEN2 (LABEL_TAC "orth")
       (CONJUNCTS_THEN2 (LABEL_TAC "exp") (LABEL_TAC "uniq"))))))))))) THEN
  SUBGOAL_THEN
   `module_basis complex_ring
     (cusp_forms_module k (congruence_subgroup_1 n)) b`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:int`; `congruence_subgroup_1 n`]
      CARRIER_CUSP_FORMS_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "span" (fun th ->
      DISCH_THEN(fun car -> MP_TAC(TRANS th (SYM car)))) THEN
    REMOVE_THEN "ind" MP_TAC THEN
    SPEC_TAC(`cusp_forms_module k (congruence_subgroup_1 n)`,
             `M:((complex->complex)group)#
                (complex->(complex->complex)->(complex->complex))`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_basis; FST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`complex_ring`; `cusp_forms_module k (congruence_subgroup_1 n)`;
      `b:(complex->complex)->bool`] FINITE_FREE_MODULE_DIMENSION) THEN
    ASM_REWRITE_TAC[MODULE_CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES; CX_INJ;
                    HAS_SIZE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPECL [`k:int`; `congruence_subgroup_1 n`]
      CUSP_FORMS_MODULE_FINITE_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "bc" (ACCEPT_TAC o CONJUNCT1 o C MATCH_MP
       (ASSUME `(g:complex->complex) IN b`));
      USE_THEN "nz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "eT" ACCEPT_TAC;
    USE_THEN "eD" ACCEPT_TAC;
    USE_THEN "ch" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `h:complex->complex`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "bc" (ACCEPT_TAC o CONJUNCT2 o C MATCH_MP
       (ASSUME `(g:complex->complex) IN b`));
      USE_THEN "bc" (ACCEPT_TAC o CONJUNCT2 o C MATCH_MP
       (ASSUME `(h:complex->complex) IN b`))];
    USE_THEN "orth" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "exp" (MP_TAC o SPECL
     [`RESTRICTION upper_halfplane (f:complex->complex)`; `z:complex`]) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `RESTRICTION upper_halfplane (f:complex->complex) z = f z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RESTRICTION_DEFINED THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RESTRICTION];
    USE_THEN "uniq" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The cusp forms with character c, for any function c.                      *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_CHARACTER_HECKE_EIGENBASIS = prove
 (`!n k c.
        ~(n = 0)
        ==> ?b. FINITE b /\
                module_independent complex_ring
                  (cusp_forms_module k (congruence_subgroup_1 n)) b /\
                module_span complex_ring
                  (cusp_forms_module k (congruence_subgroup_1 n)) b =
                {RESTRICTION upper_halfplane f |
                 f IN cusp_forms_character k n c} /\
                (!g. g IN b
                     ==> g IN cusp_forms_character k n c /\
                         ~(!z. z IN upper_halfplane ==> g z = Cx(&0))) /\
                (!g m. g IN b /\ ~(m = 0) /\ coprime(m,n)
                       ==> ?a. !z. z IN upper_halfplane
                                   ==> hecke_operator_level n m k g z =
                                       a * g z) /\
                (!g h. g IN b /\ h IN b /\
                       (!z. z IN upper_halfplane ==> g z = h z)
                       ==> g = h) /\
                (!g h. g IN b /\ h IN b /\ ~(g = h)
                       ==> petersson_product_on (congruence_subgroup_1 n) k
                             g h = Cx(&0)) /\
                (!f z. f IN cusp_forms_character k n c /\
                       z IN upper_halfplane
                       ==> f z =
                           vsum b
                            (\g. petersson_product_on
                                   (congruence_subgroup_1 n) k f g /
                                 petersson_product_on
                                   (congruence_subgroup_1 n) k g g *
                                 g z)) /\
                (!f a. (!z. z IN upper_halfplane
                            ==> f z = vsum b (\g. a g * g z))
                       ==> !g. g IN b
                               ==> a g =
                                   petersson_product_on
                                     (congruence_subgroup_1 n) k f g /
                                   petersson_product_on
                                     (congruence_subgroup_1 n) k g g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`;
    `{RESTRICTION upper_halfplane f | f IN cusp_forms_character k n c}`]
   CUSP_FORMS_HECKE_EIGENBASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[SUBMODULE_CUSP_FORMS_CHARACTER] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    CONJ_TAC THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THENL
     [EXISTS_TAC `hecke_operator_level n m k f`;
      EXISTS_TAC `diamond_operator n k d f`] THEN
    ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER;
                 DIAMOND_OPERATOR_CUSP_FORMS_CHARACTER;
                 RESTRICTION_EXTENSION; HECKE_OPERATOR_LEVEL_RESTRICTION;
                 DIAMOND_OPERATOR_RESTRICTION];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(complex->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bu")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "eT")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "orth")
       (CONJUNCTS_THEN2 (LABEL_TAC "exp") (LABEL_TAC "uniq"))))))))))) THEN
  SUBGOAL_THEN
   `!g. g IN b
        ==> g IN cusp_forms_character k n c /\
            g IN EXTENSIONAL upper_halfplane`
  (LABEL_TAC "bc") THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "bu" (MP_TAC o SPEC `g:complex->complex` o
      REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "bc" (ACCEPT_TAC o CONJUNCT1 o C MATCH_MP
       (ASSUME `(g:complex->complex) IN b`));
      USE_THEN "nz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "eT" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `h:complex->complex`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "bc" (ACCEPT_TAC o CONJUNCT2 o C MATCH_MP
       (ASSUME `(g:complex->complex) IN b`));
      USE_THEN "bc" (ACCEPT_TAC o CONJUNCT2 o C MATCH_MP
       (ASSUME `(h:complex->complex) IN b`))];
    USE_THEN "orth" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "exp" (MP_TAC o SPECL
     [`RESTRICTION upper_halfplane (f:complex->complex)`; `z:complex`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `RESTRICTION upper_halfplane (f:complex->complex) z = f z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RESTRICTION_DEFINED THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    SIMP_TAC[RESTRICTION];
    USE_THEN "uniq" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The orthogonal decomposition of the cusp forms for G with respect to a    *)
(* subspace: every cusp form f is x + y on the upper half-plane with x in    *)
(* the subspace and y orthogonal to it, and x and y are unique there. The    *)
(* subspace is a submodule u of cusp_forms_module k G, or a set s of cusp    *)
(* forms that contains 0 and is closed under linear combinations. A basis b  *)
(* of pairwise orthogonal elements of u is given by the theorem on           *)
(* eigenbases for the empty set of operators; x is the sum over g in b of    *)
(* (<f,g> / <g,g>) g, and the elements of u that are orthogonal to f - x     *)
(* are a submodule that contains b.                                          *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_MODULE_ORTHOGONAL_DECOMPOSITION = prove
 (`!G k u f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        submodule complex_ring (cusp_forms_module k G) u /\
        f IN cusp_forms k G
        ==> ?x y. x IN u /\ y IN cusp_forms k G /\
                  (!g. g IN u ==> petersson_product_on G k y g = Cx(&0)) /\
                  (!z. z IN upper_halfplane ==> f z = x z + y z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!x. x IN u
        ==> x IN cusp_forms k G /\ x IN modular_forms k G /\
            x IN EXTENSIONAL upper_halfplane`
  (LABEL_TAC "u") THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `FST(cusp_forms_module k G)`;
      `SND(cusp_forms_module k G)`; `u:(complex->complex)->bool`]
     SUBMODULE_IMP_SUBSET) THEN
    ASM_SIMP_TAC[PAIR; CARRIER_CUSP_FORMS_MODULE; SUBSET; IN_INTER] THEN
    MESON_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN u /\ ~(x = group_id(FST(cusp_forms_module k G)))
        ==> ~(petersson_product_on G k x x = Cx(&0))`
  (LABEL_TAC "def") THENL
   [X_GEN_TAC `x:complex->complex` THEN STRIP_TAC THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(x:complex->complex) IN u`)) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CUSP_FORMS_MODULE] THEN
    SUBGOAL_THEN `x = RESTRICTION upper_halfplane (x:complex->complex)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:int`; `x:complex->complex`]
      PETERSSON_PRODUCT_ON_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `cusp_forms_module k G`; `petersson_product_on G k`;
    `{}:((complex->complex)->(complex->complex))->bool`;
    `u:(complex->complex)->bool`]
   MODULE_ORTHOGONAL_EIGENBASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  MODULE_CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV;
                  COMPLEX_RING_DIV; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
      ASM_SIMP_TAC[CUSP_FORMS_MODULE_FINITE_DIMENSION];
      X_GEN_TAC `y:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_ON THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "u" (MP_TAC o C MATCH_MP
       (ASSUME `(y:complex->complex) IN u`)) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN
      USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP
       (ASSUME `(x:complex->complex) IN u`)) THEN
      USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP
       (ASSUME `(y:complex->complex) IN u`)) THEN
      MP_TAC(ISPECL
       [`G:int^2^2->bool`; `k:int`; `x:complex->complex`;
        `y:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CNJ_CX];
      X_GEN_TAC `x:complex->complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "def" (MP_TAC o C MATCH_MP (CONJ
       (ASSUME `(x:complex->complex) IN u`)
       (ASSUME `~(x = group_id(FST(cusp_forms_module k G)))`))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "bu" o REWRITE_RULE[SUBSET])
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "span")
       (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "orth")
         (K ALL_TAC)))))))) THEN
  SUBGOAL_THEN
   `?t. t IN u /\
        !y. y IN b
            ==> petersson_product_on G k
                  (group_div (FST(cusp_forms_module k G))
                     (RESTRICTION upper_halfplane f) t) y = Cx(&0)`
  (X_CHOOSE_THEN `t:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "perp"))) THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `cusp_forms_module k G`; `petersson_product_on G k`;
      `b:(complex->complex)->bool`;
      `RESTRICTION upper_halfplane (f:complex->complex)`]
     MODULE_ORTHOGONAL_PROJECTION) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE;
                 IN_CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES;
                 COMPLEX_RING_DIV] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `y:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "bu" (ASSUME_TAC o C MATCH_MP
       (ASSUME `(y:complex->complex) IN b`)) THEN
      MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`]
        CARRIER_CUSP_FORMS_MODULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_INTER] THEN
      USE_THEN "u" (MP_TAC o C MATCH_MP
       (ASSUME `(y:complex->complex) IN u`)) THEN
      SIMP_TAC[];
      X_GEN_TAC `y:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "bu" (ASSUME_TAC o C MATCH_MP
       (ASSUME `(y:complex->complex) IN b`)) THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_ON THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "u" (MP_TAC o C MATCH_MP
       (ASSUME `(y:complex->complex) IN u`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(t:complex->complex) IN u`)) THEN
  SUBGOAL_THEN
   `?d. d IN cusp_forms k G /\
        !z. d z = (f:complex->complex) z - t z`
  (X_CHOOSE_THEN `d:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d"))) THENL
   [EXISTS_TAC `\z. (f:complex->complex) z - t z` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORMS_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS o
    check (fun th -> rand(rator(concl th)) = `d:complex->complex`)) THEN
  SUBGOAL_THEN
   `!y. y IN b ==> petersson_product_on G k y d = Cx(&0)`
  (LABEL_TAC "bd") THENL
   [X_GEN_TAC `y:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "bu" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(y:complex->complex) IN b`)) THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(y:complex->complex) IN u`)) THEN
    MP_TAC(ISPECL
     [`G:int^2^2->bool`; `k:int`; `d:complex->complex`;
      `y:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `petersson_product_on G k d y = Cx(&0)`
     (fun th -> REWRITE_TAC[th; CNJ_CX]) THEN
    USE_THEN "perp" (MP_TAC o C MATCH_MP
     (ASSUME `(y:complex->complex) IN b`)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_div; CUSP_FORMS_MODULE] THEN
    SIMP_TAC[RESTRICTION_DEFINED] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN u ==> petersson_product_on G k g d = Cx(&0)`
  (LABEL_TAC "ud") THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `cusp_forms_module k G`; `ring_module complex_ring`;
      `{(\x. petersson_product_on G k x d)}`]
     SUBMODULE_COMMON_KERNEL) THEN
    REWRITE_TAC[MODULE_CUSP_FORMS_MODULE; MODULE_RING_MODULE;
                FORALL_IN_INSERT; NOT_IN_EMPTY; RING_MODULE_FST_SND;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_ON THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `FST(cusp_forms_module k G)`;
      `SND(cusp_forms_module k G)`; `b:(complex->complex)->bool`;
      `{x | x IN group_carrier(FST(cusp_forms_module k G)) /\
            petersson_product_on G k x d = Cx(&0)}`]
     MODULE_SPAN_MINIMAL) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `y:complex->complex` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "bd" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`t:complex->complex`; `d:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(g:complex->complex) IN u`)) THEN
    MP_TAC(ISPECL
     [`G:int^2^2->bool`; `k:int`; `g:complex->complex`;
      `d:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ud" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(g:complex->complex) IN u`);
                  CNJ_CX]);
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

let CUSP_FORMS_ORTHOGONAL_DECOMPOSITION = prove
 (`!G k s f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        s SUBSET cusp_forms k G /\ (\z. Cx(&0)) IN s /\
        (!a b x y. x IN s /\ y IN s ==> (\z. a * x z + b * y z) IN s) /\
        f IN cusp_forms k G
        ==> ?x y. x IN s /\ y IN cusp_forms k G /\
                  (!g. g IN s ==> petersson_product_on G k y g = Cx(&0)) /\
                  (!z. z IN upper_halfplane ==> f z = x z + y z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`;
    `{RESTRICTION upper_halfplane g | (g:complex->complex) IN s}`;
    `f:complex->complex`] CUSP_FORMS_MODULE_ORTHOGONAL_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[cusp_forms_module] THEN
    SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_PRODUCT_MODULE;
             MODULE_RING_MODULE; SUBMODULE_CUSP_FORMS] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUBMODULE_OF_SUBGROUP_GENERATED o
      snd) THEN
    REWRITE_TAC[PAIR; SUBMODULE_CUSP_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_PRODUCT_MODULE_RESTRICTIONS THEN
      REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`Cx(&1)`; `Cx(&1)`; `x:complex->complex`; `y:complex->complex`]) THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LID];
        MAP_EVERY X_GEN_TAC [`a:complex`; `x:complex->complex`] THEN
        DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`a:complex`; `Cx(&0)`; `x:complex->complex`;
          `x:complex->complex`]) THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `g:complex->complex` THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC `s SUBSET cusp_forms k G` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:complex->complex`
   (X_CHOOSE_THEN `y:complex->complex`
     (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "orth") (LABEL_TAC "sum")))))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x:complex->complex`; `y:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "orth" (MP_TAC o C MATCH_MP
     (ASSUME `(g:complex->complex) IN s`)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "sum" (MP_TAC o C MATCH_MP
     (ASSUME `z IN upper_halfplane`)) THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED]]);;

let CUSP_FORMS_ORTHOGONAL_DECOMPOSITION_UNIQUE = prove
 (`!G k s x x' y y'.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        s SUBSET cusp_forms k G /\
        (!a b x y. x IN s /\ y IN s ==> (\z. a * x z + b * y z) IN s) /\
        x IN s /\ x' IN s /\
        y IN cusp_forms k G /\ y' IN cusp_forms k G /\
        (!g. g IN s ==> petersson_product_on G k y g = Cx(&0)) /\
        (!g. g IN s ==> petersson_product_on G k y' g = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> x z + y z = x' z + y' z)
        ==> (!z. z IN upper_halfplane ==> x z = x' z) /\
            (!z. z IN upper_halfplane ==> y z = y' z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sub" o REWRITE_RULE[SUBSET])
    (CONJUNCTS_THEN2 (LABEL_TAC "lin") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "y")
       (CONJUNCTS_THEN2 (LABEL_TAC "y'") (LABEL_TAC "eq"))))))))))) THEN
  SUBGOAL_THEN
   `?w. w IN s /\ !z. w z = (x:complex->complex) z - x' z`
  (X_CHOOSE_THEN `w:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w"))) THENL
   [EXISTS_TAC
     `\z. Cx(&1) * (x:complex->complex) z + --Cx(&1) * x' z` THEN
    CONJ_TAC THENL
     [USE_THEN "lin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  USE_THEN "sub" (ASSUME_TAC o C MATCH_MP
   (ASSUME `(w:complex->complex) IN s`)) THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> w z = Cx(&0)`
  (LABEL_TAC "w0") THENL
   [MP_TAC(ISPECL [`G:int^2^2->bool`; `k:int`; `w:complex->complex`]
      PETERSSON_PRODUCT_ON_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `petersson_product_on G k (\z. (y':complex->complex) z - y z) w` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "eq" (MP_TAC o C MATCH_MP
       (ASSUME `z IN upper_halfplane`)) THEN
      CONV_TAC COMPLEX_RING;
      MP_TAC(ISPECL
       [`G:int^2^2->bool`; `k:int`; `y':complex->complex`;
        `y:complex->complex`; `w:complex->complex`]
       PETERSSON_PRODUCT_ON_LSUB) THEN
      ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "y" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(w:complex->complex) IN s`)]) THEN
      USE_THEN "y'" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(w:complex->complex) IN s`)]) THEN
      REWRITE_TAC[COMPLEX_SUB_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "w0" (MP_TAC o C MATCH_MP (ASSUME `z IN upper_halfplane`)) THEN
  USE_THEN "eq" (MP_TAC o C MATCH_MP (ASSUME `z IN upper_halfplane`)) THEN
  USE_THEN "w" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Hence the adjoint of T_m, for every m > 0, is W_n T_m W_n^-1, where       *)
(* W_n^-1 = (-1)^k W_n. For m coprime to n this is the operator <m>^-1 T_m   *)
(* of HECKE_OPERATOR_LEVEL_ADJOINT; for a prime p dividing n it gives the    *)
(* adjoint of U_p.                                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_ADJOINT_FRICKE = prove
 (`!n m k f g.
        ~(n = 0) /\ ~(m = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        g IN modular_forms k (congruence_subgroup_1 n) /\
        (f IN cusp_forms k (congruence_subgroup_1 n) \/
         g IN cusp_forms k (congruence_subgroup_1 n))
        ==> petersson_product_on (congruence_subgroup_1 n) k
              (hecke_operator_level n m k f) g =
            complex_zpow (--Cx(&1)) k *
            petersson_product_on (congruence_subgroup_1 n) k
              f (fricke_involution n k
                   (hecke_operator_level n m k (fricke_involution n k g)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!h w. h IN congruence_subgroup_1 n /\ w IN upper_halfplane
          ==> modular_slash k h f w = f w`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`] HECKE_MATRICES_LEVEL_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "rep")))) THEN
  MP_TAC(SPECL [`n:num`; `m:num`]
    FRICKE_INVOLUTION_HECKE_OPERATOR_LEVEL_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':int^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "r'") (CONJUNCTS_THEN2
     (LABEL_TAC "rep'") (LABEL_TAC "W" o SPEC `k:int`))))) THEN
  SUBGOAL_THEN
   `~(complex_zpow (Cx(&m)) (k - &1) = Cx(&0)) /\
    cnj(complex_zpow (Cx(&m)) (k - &1)) = complex_zpow (Cx(&m)) (k - &1) /\
    complex_zpow (--Cx(&1)) k * complex_zpow (--Cx(&1)) k = Cx(&1) /\
    cnj(complex_zpow (--Cx(&1)) k) = complex_zpow (--Cx(&1)) k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CNJ_ZPOW; CNJ_CX; CNJ_NEG; CX_INJ;
                    REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
                COMPLEX_ZPOW_ONE];
    ALL_TAC] THEN
  ABBREV_TAC `c = complex_zpow (Cx(&m)) (k - &1)` THEN
  ABBREV_TAC `e = complex_zpow (--Cx(&1)) k` THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 n subgroup_of modular_group /\
    congruence_subgroup_1 n SUBSET group_carrier modular_group /\
    FINITE(group_cosets modular_group (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
         ==> hecke_operator_level n m k f z =
             c * vsum r (\y. modular_slash k y f z)) /\
    (!z. z IN upper_halfplane
         ==> fricke_involution n k
               (hecke_operator_level n m k (fricke_involution n k g)) z =
             (c * e) * vsum r' (\y. modular_slash k y g z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [EXPAND_TAC "c" THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_REPRESENTATIVES THEN
      ASM_REWRITE_TAC[];
      USE_THEN "W" (MP_TAC o SPECL
       [`fricke_involution n k g`; `z:complex`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FRICKE_INVOLUTION_MODULAR_FORMS_1];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `modular_slash k y (\w. e * g w) z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [USE_THEN "r'" (STRIP_ASSUME_TAC o C MATCH_MP
           (ASSUME `(y:int^2^2) IN r'`)) THEN
          ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
          X_GEN_TAC `w:complex` THEN DISCH_TAC THEN EXPAND_TAC "e" THEN
          MATCH_MP_TAC FRICKE_INVOLUTION_SQUARE THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[MODULAR_SLASH_CMUL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. vsum r (\y. modular_slash k y f z)) IN
    modular_forms k (congruence_subgroup_1 n) /\
    (\z. vsum r' (\y. modular_slash k y g z)) IN
    modular_forms k (congruence_subgroup_1 n) /\
    (f IN cusp_forms k (congruence_subgroup_1 n)
     ==> (\z. vsum r (\y. modular_slash k y f z)) IN
         cusp_forms k (congruence_subgroup_1 n)) /\
    (g IN cusp_forms k (congruence_subgroup_1 n)
     ==> (\z. vsum r' (\y. modular_slash k y g z)) IN
         cusp_forms k (congruence_subgroup_1 n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY DISCH_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_EQ THEN
      EXISTS_TAC `\z. inv c * hecke_operator_level n m k f z`;
      MATCH_MP_TAC MODULAR_FORMS_EQ THEN
      EXISTS_TAC
       `\z. inv(c * e) *
            fricke_involution n k
              (hecke_operator_level n m k (fricke_involution n k g)) z`;
      MATCH_MP_TAC CUSP_FORMS_EQ THEN
      EXISTS_TAC `\z. inv c * hecke_operator_level n m k f z`;
      MATCH_MP_TAC CUSP_FORMS_EQ THEN
      EXISTS_TAC
       `\z. inv(c * e) *
            fricke_involution n k
              (hecke_operator_level n m k (fricke_involution n k g)) z`] THEN
    ASM_SIMP_TAC[] THEN
    (CONJ_TAC THENL
      [(MATCH_MP_TAC MODULAR_FORMS_CMUL ORELSE
        MATCH_MP_TAC CUSP_FORMS_CMUL) THEN
       REWRITE_TAC[ETA_AX] THEN
       ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_MODULAR_FORMS;
                    HECKE_OPERATOR_LEVEL_CUSP_FORMS;
                    FRICKE_INVOLUTION_MODULAR_FORMS_1;
                    FRICKE_INVOLUTION_CUSP_FORMS_1];
       REPEAT STRIP_TAC THEN
       MAP_EVERY UNDISCH_TAC [`~(c = Cx(&0))`; `e * e = Cx(&1)`] THEN
       CONV_TAC COMPLEX_FIELD]);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `petersson_product_on (congruence_subgroup_1 n) k
     (\z. c * vsum r (\y. modular_slash k y f z)) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `e * petersson_product_on (congruence_subgroup_1 n) k
          f (\z. (c * e) * vsum r' (\y. modular_slash k y g z))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    AP_TERM_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_SIMP_TAC[]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
    rand o rand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[CNJ_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `e * e = Cx(&1) /\ x = y ==> c * x = e * (c * e) * y`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_DOUBLE_COSETS_ADJOINT THEN
  MAP_EVERY EXISTS_TAC
   [`{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$1$1 == &1) (mod &n)}`;
    `{y:int^2^2 | ring_matrix_det integer_ring y = &m /\
                  &n divides y$2$1 /\ (y$2$2 == &1) (mod &n)}`] THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[HECKE_MATRICES_LEVEL_LMUL; HECKE_MATRICES_LEVEL_RMUL;
               INT_OF_NUM_LT; LT_NZ] THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
              INT_DIVIDES_RNEG] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `d * a - --b * --c:int = a * d - b * c`]);;

(* ------------------------------------------------------------------------- *)
(* The eigenvalues of the diamond operators on a form with character are the *)
(* values of the character; so a form f for Gamma_1(n), not 0 on the upper   *)
(* half-plane, with <d> f = mu(d) f for all d coprime to n has the character *)
(* that is mu on the numbers coprime to n and 0 elsewhere.                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_EIGENVALUE_CHARACTER = prove
 (`!n k c d f b.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> diamond_operator n k d f z = b * f z)
        ==> b = c d`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `d:num`; `f:complex->complex`;
    `z:complex`] DIAMOND_OPERATOR_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~((f:complex->complex) z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let DIAMOND_OPERATOR_EIGENVALUES_CHARACTER = prove
 (`!n k f mu.
        ~(n = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!d z. coprime(d,n) /\ z IN upper_halfplane
               ==> diamond_operator n k d f z = mu d * f z)
        ==> dirichlet_character n
              (\d. if coprime(d,n) then mu d else Cx(&0)) /\
            f IN modular_forms_character k n
              (\d. if coprime(d,n) then mu d else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\d. if coprime(d,n) then mu d else Cx(&0)) = (c:num->complex)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `d:num` THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_EIGENVALUE_CHARACTER THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `k:int`; `f:complex->complex`] THEN
    ASM_SIMP_TAC[];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]]);;

let DIAMOND_OPERATOR_EIGENVALUES_CHARACTER_CUSP_FORMS = prove
 (`!n k f mu.
        ~(n = 0) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!d z. coprime(d,n) /\ z IN upper_halfplane
               ==> diamond_operator n k d f z = mu d * f z)
        ==> dirichlet_character n
              (\d. if coprime(d,n) then mu d else Cx(&0)) /\
            f IN cusp_forms_character k n
              (\d. if coprime(d,n) then mu d else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_EIGENVALUES_CHARACTER THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;
