(* ========================================================================= *)
(* The Fricke involution and the Atkin-Lehner involutions on modular forms   *)
(* for the congruence subgroups.                                             *)
(*                                                                           *)
(* For a level n and an integer weight k the Fricke involution is            *)
(*                                                                           *)
(*   fricke_involution n k f =                                               *)
(*     \z. complex_zpow (Cx(sqrt(&n))) k *                                   *)
(*         modular_slash k (ring_mat2 (&0) (-- &1) (&n) (&0)) f z            *)
(*                                                                           *)
(* that is, (W_n f)(z) = (sqrt(n) z)^-k f(-1 / (n z)) (FRICKE_INVOLUTION).   *)
(* The slash operator has no power of the determinant, hence the factor      *)
(* n^(k/2). For a divisor q of n that is coprime to n / q ("an exact         *)
(* divisor": q divides n /\ coprime(q,n DIV q)) the Atkin-Lehner involution  *)
(* is                                                                        *)
(*                                                                           *)
(*   atkin_lehner_involution n q k f =                                       *)
(*     \z. complex_zpow (Cx(sqrt(&q))) k * modular_slash k g f z             *)
(*                                                                           *)
(* with g chosen among the Atkin-Lehner matrices for (n,q). These are the    *)
(* integer matrices g of determinant q such that q divides g$1$1 and g$2$2   *)
(* and n divides g$2$1, that is, g = ring_mat2 (&q * x) y (&n * u) (&q * v)  *)
(* with q x v - (n / q) y u = 1 (ATKIN_LEHNER_MATRIX_EXPLICIT). No constant  *)
(* is defined for them: the four conditions                                  *)
(*                                                                           *)
(*   ring_matrix_det integer_ring g = &q /\                                  *)
(*   &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2                *)
(*                                                                           *)
(* are written out. On the forms for Gamma_0(n) the operator is the same for *)
(* every Atkin-Lehner matrix g (ATKIN_LEHNER_INVOLUTION). Equations between  *)
(* forms are equations of values on the upper half-plane.                    *)
(*                                                                           *)
(* The Fricke involution, for n > 0 unless stated otherwise:                 *)
(*   FRICKE_INVOLUTION_SQUARE, FRICKE_INVOLUTION_INVOLUTION: W_n W_n f =     *)
(*     (-1)^k f for every f; so W_n is an involution on the forms for        *)
(*     Gamma_0(n), which vanish for odd k. FRICKE_INVOLUTION_EQ, _INJECTIVE, *)
(*     _EQ_0: W_n f depends only on the values of f on the upper half-plane  *)
(*     and determines them. FRICKE_INVOLUTION_0, _ADD, _SUB, _CMUL, _NEG,    *)
(*     _VSUM: linearity (for all n).                                         *)
(*   FRICKE_INVOLUTION_IN_MODULAR_FORMS_0, _1, FRICKE_INVOLUTION_IN_CUSP_    *)
(*     FORMS_0, _1: W_n f is a modular form (a cusp form) for Gamma_0(n) or  *)
(*     Gamma_1(n) iff f is one; FRICKE_INVOLUTION_MODULAR_FORMS_0, _1,       *)
(*     FRICKE_INVOLUTION_CUSP_FORMS_0, _1 are the implications, and          *)
(*     FRICKE_INVOLUTION_SURJECTIVE says that W_n maps each of the four      *)
(*     spaces onto itself. FRICKE_INVOLUTION_MODULAR_FORMS_GEN and           *)
(*     FRICKE_INVOLUTION_CUSP_FORMS_GEN are the same for any set G of        *)
(*     matrices of the modular group that the Fricke matrix normalizes.      *)
(*     FRICKE_INVOLUTION_QSERIES: for f on Gamma_0(n), W_n f is the sum of   *)
(*     its q-series in nome (&1); this is the expansion of f at the cusp 0.  *)
(*     CUSP_FORMS_PRIME_LEVEL_QCOEFFICIENT: for a prime p, a modular form f  *)
(*     for Gamma_0(p) is a cusp form iff the q-coefficients of index 0 of f  *)
(*     and of W_p f are 0.                                                   *)
(*   FRICKE_INVOLUTION_MODULAR_FORMS_CHARACTER, FRICKE_INVOLUTION_CUSP_      *)
(*     FORMS_CHARACTER: W_n maps the forms with the Dirichlet character c    *)
(*     mod n to those with the conjugate character.                          *)
(*     FRICKE_INVOLUTION_DIAMOND_OPERATOR: W_n <d> f = <e> W_n f for forms   *)
(*     on Gamma_1(n) and d e == 1 (mod n).                                   *)
(*   FRICKE_INVOLUTION_DILATION, FRICKE_INVOLUTION_LEVEL_MUL: for g(z) =     *)
(*     f(d z), W_(m d) g = d^(-k/2) W_m f; and (W_(m d) f)(z) =              *)
(*     d^(k/2) (W_m f)(d z).                                                 *)
(*   FRICKE_INVOLUTION_1, FRICKE_INVOLUTION_LEVEL_ONE,                       *)
(*     FRICKE_INVOLUTION_MODULAR_DISCRIMINANT: W_1 is the slash by sl2_s;    *)
(*     for a form f of level one, (W_n f)(z) = n^(k/2) f(n z), for every n;  *)
(*     in particular W_n Delta is n^6 Delta(n z).                            *)
(*   FRICKE_INVOLUTION_EIGENVALUE, FRICKE_INVOLUTION_EIGENVALUE_MODULAR_     *)
(*     FORMS, FRICKE_INVOLUTION_EIGENSPACES (and _CUSP_FORMS): if            *)
(*     W_n f = a f and f is not zero then a^2 = (-1)^k, and a is 1 or -1     *)
(*     for a form on Gamma_0(n); every form for Gamma_0(n) is the sum of a   *)
(*     form with W_n f = f and one with W_n f = -f.                          *)
(*                                                                           *)
(* Atkin-Lehner matrices, for q dividing n and q > 0:                        *)
(*   ATKIN_LEHNER_MATRIX_EXISTS, ATKIN_LEHNER_MATRIX_IMP_COPRIME: there is   *)
(*     an Atkin-Lehner matrix for (n,q) iff q is coprime to n / q.           *)
(*     ATKIN_LEHNER_MATRIX_FRICKE, ATKIN_LEHNER_MATRIX_1: the Fricke matrix  *)
(*     is one for (n,n), and those for (n,1) are the elements of Gamma_0(n). *)
(*   CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER (and _ALT): for an Atkin-Lehner      *)
(*     matrix g and h in Gamma_0(n) there are h' and h'' in Gamma_0(n) with  *)
(*     g h = h' g and h g = g h''. ATKIN_LEHNER_MATRIX_COSET: the            *)
(*     Atkin-Lehner matrices for (n,q) are the matrices h g, h in            *)
(*     Gamma_0(n), for any one of them g.                                    *)
(*   ATKIN_LEHNER_MATRIX_MUL: the product of Atkin-Lehner matrices for       *)
(*     (n,q) and (n,q') is gcd(q,q') times an Atkin-Lehner matrix for        *)
(*     (n,lcm(q,q') DIV gcd(q,q')). ATKIN_LEHNER_MATRIX_MUL_COPRIME,         *)
(*     ATKIN_LEHNER_MATRIX_SQUARE: for coprime q and q' it is an             *)
(*     Atkin-Lehner matrix for (n,q q'), and for q = q' it is q times an     *)
(*     element of Gamma_0(n).                                                *)
(*                                                                           *)
(* The Atkin-Lehner involutions, for exact divisors q and q' of n and f in   *)
(* modular_forms k (congruence_subgroup_0 n):                                *)
(*   ATKIN_LEHNER_INVOLUTION: W_q f is q^(k/2) times the slash of f by any   *)
(*     Atkin-Lehner matrix for (n,q). ATKIN_LEHNER_INVOLUTION_MATRIX: for    *)
(*     all f, it is the slash by one such matrix.                            *)
(*   ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS, _CUSP_FORMS: W_q f is again a    *)
(*     modular form (a cusp form) for Gamma_0(n).                            *)
(*   ATKIN_LEHNER_INVOLUTION_MUL: W_q W_q' f = W_q'' f with                  *)
(*     q'' = lcm(q,q') DIV gcd(q,q'). Hence ATKIN_LEHNER_INVOLUTION_         *)
(*     INVOLUTION (W_q W_q f = f), ATKIN_LEHNER_INVOLUTION_MUL_COPRIME       *)
(*     (W_q W_q' f = W_(q q') f for coprime q and q') and                    *)
(*     ATKIN_LEHNER_INVOLUTION_COMMUTE.                                      *)
(*   ATKIN_LEHNER_INVOLUTION_1, ATKIN_LEHNER_INVOLUTION_FRICKE,              *)
(*     ATKIN_LEHNER_INVOLUTION_MUL_FRICKE: W_1 f = f, W_n is the Fricke      *)
(*     involution, and so is W_q W_(n / q).                                  *)
(*   ATKIN_LEHNER_INVOLUTION_0, _ADD, _SUB, _CMUL, _NEG, _VSUM, _EQ:         *)
(*     linearity, and W_q f depends only on the values of f on the upper     *)
(*     half-plane (for all functions f).                                     *)
(*   ATKIN_LEHNER_INVOLUTION_EIGENVALUE, ATKIN_LEHNER_INVOLUTION_EIGENSPACES *)
(*     (and _CUSP_FORMS): the eigenvalues are 1 and -1, and every form is    *)
(*     the sum of two eigenforms.                                            *)
(*   ATKIN_LEHNER_INVOLUTION_LEVEL, ATKIN_LEHNER_INVOLUTION_DILATION,        *)
(*     ATKIN_LEHNER_INVOLUTION_LEVEL_COPRIME (and _DILATION): changes of the *)
(*     level. W_q of level m and W_q of level n agree on the forms of level  *)
(*     n if n divides m; W_q of level n d applied to f(d z) is (W_q f)(d z)  *)
(*     with W_q of level n; and for q coprime to m and f of level m, W_q of  *)
(*     level m q maps f to q^(k/2) f(q z) and f(q z) to q^(-k/2) f.          *)
(*   ATKIN_LEHNER_TRACE_MODULAR_FORMS, ATKIN_LEHNER_TRACE_CUSP_FORMS: the    *)
(*     trace. For a prime p not dividing m and f on Gamma_0(m p), the        *)
(*     function f(z) + p^(-k/2) sum_(j < p) (W_p f)((z + j) / p) is a        *)
(*     modular form (a cusp form) for Gamma_0(m); by                         *)
(*     ATKIN_LEHNER_TRACE_REPRESENTATIVES it is the sum of the slashes of f  *)
(*     by a set of representatives of the cosets of Gamma_0(m p) in          *)
(*     Gamma_0(m): the identity and the matrices x_j with                    *)
(*     p x_j = g (1 j; 0 p), g an Atkin-Lehner matrix for (m p,p).           *)
(*                                                                           *)
(* Atkin-Lehner matrices and characters, for an Atkin-Lehner matrix g for    *)
(* (n,q), q > 0 dividing n:                                                  *)
(*   CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER_DIAGONAL,                            *)
(*     CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER, ATKIN_LEHNER_MATRIX_COPRIME: for  *)
(*     h in Gamma_0(n), g h = h' g with h' in Gamma_0(n),                    *)
(*     h'$2$2 == h$2$2 (mod n DIV q) and h'$2$2 == h$1$1 (mod q); so g       *)
(*     normalizes Gamma_1(n). The diagonal entries of g are coprime to       *)
(*     n DIV q.                                                              *)
(*   MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_1,                             *)
(*     MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_1,                              *)
(*     MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER,                   *)
(*     MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_CHARACTER: the slash by g maps  *)
(*     the forms (the cusp forms) for Gamma_1(n) to themselves, and the      *)
(*     forms with character c if c is induced by a character mod n DIV q     *)
(*     (agrees with it on the numbers coprime to n).                         *)
(*   MODULAR_SLASH_ATKIN_LEHNER_DILATION,                                    *)
(*     MODULAR_SLASH_ATKIN_LEHNER_DILATION_COPRIME,                          *)
(*     MODULAR_SLASH_ATKIN_LEHNER_LEVEL_COPRIME,                             *)
(*     MODULAR_SLASH_ATKIN_LEHNER_SQUARE: the slash by g of f(q z), f of     *)
(*     level n DIV q with character c', is cnj(c'(g$1$1)) q^-k f; for p      *)
(*     dividing n the slash by g of f(p z) is the slash of f by an           *)
(*     Atkin-Lehner matrix for (n DIV p,q), taken at p z; the slash of f of  *)
(*     level n with character c by an Atkin-Lehner matrix g for (n q,q) is   *)
(*     c(g$2$2) f(q z); and the slash by g twice, on a form with a character *)
(*     induced by c' mod n DIV q, is c'(g$2$2) cnj(c'(g$1$1)) q^-k times the *)
(*     identity.                                                             *)
(*   MODULAR_FORMS_CHARACTER_TRACE, CUSP_FORMS_CHARACTER_TRACE: the trace    *)
(*     with character. For m dividing n, c' mod m inducing c and a finite    *)
(*     set r of representatives of the cosets of Gamma_0(n) in Gamma_0(m),   *)
(*     the sum over y in r of cnj(c'(y$2$2)) modular_slash k y f is a form   *)
(*     of level m with character c', for a form f of level n with character  *)
(*     c.                                                                    *)
(*   ATKIN_LEHNER_COSET_REPRESENTATIVES: for a prime p not dividing m and an *)
(*     Atkin-Lehner matrix g for (m p,p), the identity and the matrices x_j, *)
(*     j < p, with p x_j = g (1 j; 0 p) are distinct representatives of the  *)
(*     cosets of Gamma_0(m p) in Gamma_0(m) (those of                        *)
(*     ATKIN_LEHNER_TRACE_REPRESENTATIVES, written out).                     *)
(*                                                                           *)
(* More on the Fricke involution, for arbitrary functions f and n > 0:       *)
(*   FRICKE_INVOLUTION_II_CX: f(i / (sqrt(n) t)) =                           *)
(*     i^k t^k (W_n f)(i t / sqrt(n)) for t > 0.                             *)
(*   QCOEFFICIENT_FRICKE_INVOLUTION_SQUARE: the q-coefficients of            *)
(*     W_n (W_n f) are (-1)^k times those of f, for a form f on a set of     *)
(*     matrices that contains T.                                             *)
(*   HOLOMORPHIC_ON_FRICKE_INVOLUTION: W_n f is holomorphic on the upper     *)
(*     half-plane if f is.                                                   *)
(*   FRICKE_INVOLUTION_1_INVERSION, FRICKE_INVOLUTION_SWAP: f = (-1)^k W_1 f *)
(*     gives f(-1/z) = z^k f(z); and W_n f = g gives f = (-1)^k W_n g.       *)
(*   MODULAR_SLASH_FRICKE_INVOLUTION: W_n intertwines the slash by           *)
(*     (a, b; n c, d) with the slash by (d, -c; -n b, a): the slash of W_n f *)
(*     by the first matrix is W_n of the slash of f by the second.           *)
(*   MODULAR_SLASH_FRICKE_INVOLUTION_LOWER,                                  *)
(*     MODULAR_SLASH_FRICKE_INVOLUTION_FIRST_ROW,                            *)
(*     MODULAR_SLASH_FRICKE_INVOLUTION_FIRST_ROW_MOD: if f has the period 1, *)
(*     W_n f is invariant under the matrices (1, 0; n j, 1), the slash of    *)
(*     W_n f by a matrix of Gamma_0(n) depends only on the first row of the  *)
(*     matrix, and for the first row (p,b), p > 0, its value at z - b / p    *)
(*     depends only on b mod p.                                              *)
(*   MODULAR_SLASH_FRICKE_INVOLUTION_CHARACTER_REV: if W_n f = g and g       *)
(*     transforms under Gamma_0(n) with the conjugate of a character c mod   *)
(*     n, then f transforms with c.                                          *)
(*                                                                           *)
(* Method. All statements on spaces of forms come from the general slash     *)
(* MODULAR_SLASH_MODULAR_FORMS of Modular/subgroup_forms.ml and the          *)
(* relations between the matrices, which are identities between polynomials  *)
(* in the entries (INT_RING, INTEGER_RULE): w g = g' w for the Fricke matrix *)
(* (CONGRUENCE_SUBGROUP_0_FRICKE of Modular/congruence.ml, which exchanges   *)
(* the diagonal entries of g; these are inverse to each other mod n, hence   *)
(* the conjugate character), and the product formula for Atkin-Lehner        *)
(* matrices, which gives the composition law of the W_q in one step. The     *)
(* trace is MODULAR_FORMS_TRACE_GEN of the same file for explicit            *)
(* representatives.                                                          *)
(* ========================================================================= *)

needs "Modular/congruence_forms.ml";;
needs "Library/prime_lemmas.ml";;
needs "Multivariate/transcendentals_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution W_n of weight k.                                    *)
(* ------------------------------------------------------------------------- *)

let fricke_involution = new_definition
 `fricke_involution n (k:int) (f:complex->complex) =
        \z. complex_zpow (Cx(sqrt(&n))) k *
            modular_slash k (ring_mat2 (&0) (-- &1) (&n) (&0)) f z`;;

let FRICKE_INVOLUTION = prove
 (`!n k f z.
        fricke_involution n k f z =
        complex_zpow (Cx(sqrt(&n)) * z) (--k) * f(--inv(Cx(&n) * z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[fricke_involution; modular_slash; FRACTIONAL_LINEAR_FRICKE;
              AUTOMORPHY_FACTOR_FRICKE] THEN
  SUBGOAL_THEN
   `inv(Cx(sqrt(&n)) * z) = Cx(sqrt(&n)) * inv(Cx(&n) * z)`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(SPEC `n:num` CX_SQRT_NUM_MUL)) THEN
    REWRITE_TAC[COMPLEX_INV_MUL] THEN
    ASM_CASES_TAC `Cx(sqrt(&n)) = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_INV_0; COMPLEX_MUL_LZERO] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[COMPLEX_ZPOW_NEG; COMPLEX_INV_ZPOW; complex_div] THEN
    ASM_REWRITE_TAC[COMPLEX_ZPOW_MUL] THEN REWRITE_TAC[COMPLEX_MUL_AC]]);;

let FRICKE_INVOLUTION_EQ = prove
 (`!n k f f' z.
        ~(n = 0) /\ (!w. w IN upper_halfplane ==> f' w = f w) /\
        z IN upper_halfplane
        ==> fricke_involution n k f' z = fricke_involution n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRICKE_IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* Linearity.                                                                *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_0 = prove
 (`!n k. fricke_involution n k (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_0; COMPLEX_MUL_RZERO]);;

let FRICKE_INVOLUTION_ADD = prove
 (`!n k f1 f2.
        fricke_involution n k (\z. f1 z + f2 z) =
        \z. fricke_involution n k f1 z + fricke_involution n k f2 z`,
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_ADD; COMPLEX_ADD_LDISTRIB]);;

let FRICKE_INVOLUTION_SUB = prove
 (`!n k f1 f2.
        fricke_involution n k (\z. f1 z - f2 z) =
        \z. fricke_involution n k f1 z - fricke_involution n k f2 z`,
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_SUB; COMPLEX_SUB_LDISTRIB]);;

let FRICKE_INVOLUTION_CMUL = prove
 (`!n k c f.
        fricke_involution n k (\z. c * f z) =
        \z. c * fricke_involution n k f z`,
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_CMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let FRICKE_INVOLUTION_NEG = prove
 (`!n k f. fricke_involution n k (\z. --(f z)) =
           \z. --(fricke_involution n k f z)`,
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_NEGATION; COMPLEX_MUL_RNEG]);;

let FRICKE_INVOLUTION_VSUM = prove
 (`!n k (f:A->complex->complex) s.
        FINITE s
        ==> fricke_involution n k (\z. vsum s (\i. f i z)) =
            \z. vsum s (\i. fricke_involution n k (f i) z)`,
  SIMP_TAC[fricke_involution; MODULAR_SLASH_VSUM; VSUM_COMPLEX_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* W_n applied twice is the multiplication by (-1)^k, so W_n is an           *)
(* involution on the forms for Gamma_0(n); and W_n f depends only on the     *)
(* values of f on the upper half-plane.                                      *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_SQUARE = prove
 (`!n k f z.
        ~(n = 0) /\ z IN upper_halfplane
        ==> fricke_involution n k (fricke_involution n k f) z =
            complex_zpow (--Cx(&1)) k * f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[UPPER_HALFPLANE_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(sqrt(&n)) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_SQRT_NUM_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[FRICKE_INVOLUTION] THEN
  SUBGOAL_THEN `--inv(Cx(&n) * --inv(Cx(&n) * z)) = z` SUBST1_TAC THENL
   [SUBST1_TAC(SYM(SPEC `n:num` CX_SQRT_NUM_MUL)) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL] THEN
  SUBGOAL_THEN
   `(Cx(sqrt(&n)) * z) * Cx(sqrt(&n)) * --inv(Cx(&n) * z) = --Cx(&1)`
  SUBST1_TAC THENL
   [SUBST1_TAC(SYM(SPEC `n:num` CX_SQRT_NUM_MUL)) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[COMPLEX_ZPOW_MINUS_ONE; INT_DIVIDES_RNEG]]);;

let FRICKE_INVOLUTION_INVOLUTION = prove
 (`!n k f z.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> fricke_involution n k (fricke_involution n k f) z = f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE] THEN
  REWRITE_TAC[COMPLEX_ZPOW_MINUS_ONE] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN
  MP_TAC(SPECL
   [`k:int`; `congruence_subgroup_0 n`; `f:complex->complex`; `z:complex`]
   MODULAR_FORMS_ODD_WEIGHT) THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_NEG_1] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]);;

let FRICKE_INVOLUTION_INJECTIVE = prove
 (`!n k f f'.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
             ==> fricke_involution n k f z = fricke_involution n k f' z)
        ==> !z. z IN upper_halfplane ==> f z = f' z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `fricke_involution n k f'`; `fricke_involution n k f`;
    `z:complex`] FRICKE_INVOLUTION_EQ) THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE] THEN
  REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; COMPLEX_ZPOW_EQ_0] THEN
  REWRITE_TAC[COMPLEX_RING `~(--Cx(&1) = Cx(&0))`]);;

let FRICKE_INVOLUTION_EQ_0 = prove
 (`!n k f.
        ~(n = 0)
        ==> ((!z. z IN upper_halfplane
                  ==> fricke_involution n k f z = Cx(&0)) <=>
             (!z. z IN upper_halfplane ==> f z = Cx(&0)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL
     [`n:num`; `k:int`; `f:complex->complex`; `\z:complex. Cx(&0)`]
     FRICKE_INVOLUTION_INJECTIVE) THEN
    ASM_SIMP_TAC[FRICKE_INVOLUTION_0];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION] THEN
    ASM_SIMP_TAC[FRICKE_IN_UPPER_HALFPLANE; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The spaces of forms. For a set G of matrices of the modular group that    *)
(* is normalized by the Fricke matrix w (for g in G there is g' in G with    *)
(* w g = g' w), f is a form for G iff W_n f is one. This applies to          *)
(* Gamma_0(n) and Gamma_1(n).                                                *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_MODULAR_FORMS_GEN = prove
 (`!n k G f.
        ~(n = 0) /\ G SUBSET group_carrier modular_group /\
        (!g. g IN G
             ==> ?g'. g' IN G /\
                      ring_matrix_mul integer_ring
                        (ring_mat2 (&0) (-- &1) (&n) (&0)) g =
                      ring_matrix_mul integer_ring
                        g' (ring_mat2 (&0) (-- &1) (&n) (&0)))
        ==> (fricke_involution n k f IN modular_forms k G <=>
             f IN modular_forms k G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN modular_forms k G
        ==> fricke_involution n k f IN modular_forms k G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[fricke_involution] THEN
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
    EXISTS_TAC `G:int^2^2->bool` THEN
    ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  EQ_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_EQ THEN
  EXISTS_TAC
   `\z. complex_zpow (--Cx(&1)) k *
        fricke_involution n k (fricke_involution n k f) z` THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_ZPOW_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
                COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]]);;

let FRICKE_INVOLUTION_CUSP_FORMS_GEN = prove
 (`!n k G f.
        ~(n = 0) /\ G SUBSET group_carrier modular_group /\
        (!g. g IN G
             ==> ?g'. g' IN G /\
                      ring_matrix_mul integer_ring
                        (ring_mat2 (&0) (-- &1) (&n) (&0)) g =
                      ring_matrix_mul integer_ring
                        g' (ring_mat2 (&0) (-- &1) (&n) (&0)))
        ==> (fricke_involution n k f IN cusp_forms k G <=>
             f IN cusp_forms k G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN cusp_forms k G
        ==> fricke_involution n k f IN cusp_forms k G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[fricke_involution] THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
    EXISTS_TAC `G:int^2^2->bool` THEN
    ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  EQ_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_EQ THEN
  EXISTS_TAC
   `\z. complex_zpow (--Cx(&1)) k *
        fricke_involution n k (fricke_involution n k f) z` THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_ZPOW_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
                COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]]);;

let FRICKE_INVOLUTION_IN_MODULAR_FORMS_0 = prove
 (`!n k f.
        ~(n = 0)
        ==> (fricke_involution n k f IN
             modular_forms k (congruence_subgroup_0 n) <=>
             f IN modular_forms k (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_GEN THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0];
    MESON_TAC[CONGRUENCE_SUBGROUP_0_FRICKE]]);;

let FRICKE_INVOLUTION_IN_MODULAR_FORMS_1 = prove
 (`!n k f.
        ~(n = 0)
        ==> (fricke_involution n k f IN
             modular_forms k (congruence_subgroup_1 n) <=>
             f IN modular_forms k (congruence_subgroup_1 n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_GEN THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_1];
    MESON_TAC[CONGRUENCE_SUBGROUP_1_FRICKE]]);;

let FRICKE_INVOLUTION_IN_CUSP_FORMS_0 = prove
 (`!n k f.
        ~(n = 0)
        ==> (fricke_involution n k f IN
             cusp_forms k (congruence_subgroup_0 n) <=>
             f IN cusp_forms k (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_FORMS_GEN THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0];
    MESON_TAC[CONGRUENCE_SUBGROUP_0_FRICKE]]);;

let FRICKE_INVOLUTION_IN_CUSP_FORMS_1 = prove
 (`!n k f.
        ~(n = 0)
        ==> (fricke_involution n k f IN
             cusp_forms k (congruence_subgroup_1 n) <=>
             f IN cusp_forms k (congruence_subgroup_1 n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_FORMS_GEN THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_1];
    MESON_TAC[CONGRUENCE_SUBGROUP_1_FRICKE]]);;

let FRICKE_INVOLUTION_MODULAR_FORMS_0 = prove
 (`!n k f.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n)
        ==> fricke_involution n k f IN
            modular_forms k (congruence_subgroup_0 n)`,
  SIMP_TAC[FRICKE_INVOLUTION_IN_MODULAR_FORMS_0]);;

let FRICKE_INVOLUTION_MODULAR_FORMS_1 = prove
 (`!n k f.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> fricke_involution n k f IN
            modular_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[FRICKE_INVOLUTION_IN_MODULAR_FORMS_1]);;

let FRICKE_INVOLUTION_CUSP_FORMS_0 = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n)
        ==> fricke_involution n k f IN
            cusp_forms k (congruence_subgroup_0 n)`,
  SIMP_TAC[FRICKE_INVOLUTION_IN_CUSP_FORMS_0]);;

let FRICKE_INVOLUTION_CUSP_FORMS_1 = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> fricke_involution n k f IN
            cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[FRICKE_INVOLUTION_IN_CUSP_FORMS_1]);;

(* ------------------------------------------------------------------------- *)
(* W_n maps each of the four spaces onto itself.                             *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_SURJECTIVE = prove
 (`!n k.
        ~(n = 0)
        ==> (!g. g IN modular_forms k (congruence_subgroup_0 n)
                 ==> ?f. f IN modular_forms k (congruence_subgroup_0 n) /\
                         !z. z IN upper_halfplane
                             ==> fricke_involution n k f z = g z) /\
            (!g. g IN modular_forms k (congruence_subgroup_1 n)
                 ==> ?f. f IN modular_forms k (congruence_subgroup_1 n) /\
                         !z. z IN upper_halfplane
                             ==> fricke_involution n k f z = g z) /\
            (!g. g IN cusp_forms k (congruence_subgroup_0 n)
                 ==> ?f. f IN cusp_forms k (congruence_subgroup_0 n) /\
                         !z. z IN upper_halfplane
                             ==> fricke_involution n k f z = g z) /\
            (!g. g IN cusp_forms k (congruence_subgroup_1 n)
                 ==> ?f. f IN cusp_forms k (congruence_subgroup_1 n) /\
                         !z. z IN upper_halfplane
                             ==> fricke_involution n k f z = g z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  EXISTS_TAC
   `\z. complex_zpow (--Cx(&1)) k * fricke_involution n k g z` THEN
  REWRITE_TAC[FRICKE_INVOLUTION_CMUL; ETA_AX] THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE] THEN
  (CONJ_TAC THENL
    [(MATCH_MP_TAC MODULAR_FORMS_CMUL ORELSE
      MATCH_MP_TAC CUSP_FORMS_CMUL) THEN
     REWRITE_TAC[ETA_AX] THEN
     ASM_SIMP_TAC[FRICKE_INVOLUTION_MODULAR_FORMS_0;
                  FRICKE_INVOLUTION_MODULAR_FORMS_1;
                  FRICKE_INVOLUTION_CUSP_FORMS_0;
                  FRICKE_INVOLUTION_CUSP_FORMS_1];
     REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_ZPOW_MUL] THEN
     REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
                 COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]]));;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of W_n f, which is the expansion of f at the cusp 0.      *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_QSERIES = prove
 (`!n k f z.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> ((\m. qcoefficient (&1) (fricke_involution n k f) m *
                  nome (&1) z pow m)
             sums fricke_involution n k f z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `congruence_subgroup_0 n`; `fricke_involution n k f`]
   MODULAR_FORMS_QSERIES) THEN
  ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_0;
               FRICKE_INVOLUTION_MODULAR_FORMS_0]);;

(* ------------------------------------------------------------------------- *)
(* Prime level p: the cusps of Gamma_0(p) are those of the identity and of   *)
(* S, and the slash of f by S is p^(-k/2) (W_p f)(z / p). So a modular form  *)
(* for Gamma_0(p) is a cusp form iff the coefficients of index 0 of f and of *)
(* W_p f vanish.                                                             *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_PRIME_LEVEL_QCOEFFICIENT = prove
 (`!p k f.
        prime p
        ==> (f IN cusp_forms k (congruence_subgroup_0 p) <=>
             f IN modular_forms k (congruence_subgroup_0 p) /\
             qcoefficient (&1) f 0 = Cx(&0) /\
             qcoefficient (&1) (fricke_involution p k f) 0 = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    CONJ_TAC THEN MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_0 p`] THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_0;
                 FRICKE_INVOLUTION_CUSP_FORMS_0];
    STRIP_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `congruence_subgroup_0 p`; `{group_id modular_group, sl2_s}`;
    `f:complex->complex`] CUSP_FORMS_CUSP_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GROUP_ID;
                MODULAR_GROUP_GENERATORS] THEN
    CONJ_TAC THENL
     [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_PRIME_CUSPS THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; MODULAR_GROUP_ID;
                  MODULAR_SLASH_ID] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `congruence_subgroup_0 p`; `f:complex->complex`]
      MODULAR_FORMS_LIMIT) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\z. complex_zpow (Cx(sqrt(&p))) k *
        modular_slash k (ring_mat2 (&1) (&0) (&0) (&p))
                        (fricke_involution p k f) z` THEN
  CONJ_TAC THENL
   [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; MODULAR_SLASH_S;
                FRICKE_INVOLUTION; int_of_num_th; COMPLEX_MUL_LID;
                COMPLEX_ADD_RID] THEN
    SUBGOAL_THEN
     `~(z = Cx(&0)) /\ ~(Cx(&p) = Cx(&0)) /\ ~(Cx(sqrt(&p)) = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_SQRT_NUM_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[UPPER_HALFPLANE_NONZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&p) * z / Cx(&p) = z` SUBST1_TAC THENL
     [UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[complex_div; COMPLEX_ZPOW_NEG; COMPLEX_INV_ZPOW] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `s * b * p' = z' ==> s * (b * f) * p' = f * z'`) THEN
    REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(Cx(sqrt(&p)) = Cx(&0))`; `~(Cx(&p) = Cx(&0))`;
      `~(z = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL
     [`k:int`; `&1:int`; `&0:int`; `&p:int`; `fricke_involution p k f`;
      `Cx(&0)`] LIM_MODULAR_SLASH_UPPER_TRIANGULAR) THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INT_LT_01; INT_OF_NUM_LT; LT_NZ] THEN
    MP_TAC(SPECL
     [`k:int`; `congruence_subgroup_0 p`; `fricke_involution p k f`]
     MODULAR_FORMS_LIMIT) THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_0;
                 FRICKE_INVOLUTION_MODULAR_FORMS_0]]);;

(* ------------------------------------------------------------------------- *)
(* Forms with character: W_n maps the forms with the character c to those    *)
(* with the conjugate character, since w g = g' w exchanges the diagonal     *)
(* entries, which are inverse to each other mod n.                           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_FRICKE_INVOLUTION_CHARACTER = prove
 (`!n k c f g z.
        ~(n = 0) /\ dirichlet_character n c /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash k g f z =
                   c(num_of_int(g$2$2 rem &n)) * f z) /\
        g IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> modular_slash k g (fricke_involution n k f) z =
            cnj(c(num_of_int(g$2$2 rem &n))) * fricke_involution n k f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `g:int^2^2`] CONGRUENCE_SUBGROUP_0_FRICKE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (g:int^2^2) = &1 /\
    ring_matrix_det integer_ring (g':int^2^2) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_CMUL; ETA_AX] THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2`; `g:int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  MP_TAC(SPECL
   [`k:int`; `g':int^2^2`; `ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ; INT_LT_01] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MODULAR_SLASH] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [MODULAR_SLASH] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; FRICKE_MATRIX_DET;
               INT_OF_NUM_LT; LT_NZ] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `(g:int^2^2)$1$1`;
                `(g:int^2^2)$2$2`] DIRICHLET_CHARACTER_INT_INVERSE) THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_DIAGONAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

let FRICKE_INVOLUTION_MODULAR_FORMS_CHARACTER = prove
 (`!n k c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c
        ==> fricke_involution n k f IN
            modular_forms_character k n (\m. cnj(c m))`,
  REWRITE_TAC[modular_forms_character; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FRICKE_INVOLUTION_MODULAR_FORMS_1] THEN
  MATCH_MP_TAC MODULAR_SLASH_FRICKE_INVOLUTION_CHARACTER THEN
  ASM_REWRITE_TAC[]);;

let FRICKE_INVOLUTION_CUSP_FORMS_CHARACTER = prove
 (`!n k c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_forms_character k n c
        ==> fricke_involution n k f IN
            cusp_forms_character k n (\m. cnj(c m))`,
  REWRITE_TAC[cusp_forms_character; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FRICKE_INVOLUTION_CUSP_FORMS_1] THEN
  MATCH_MP_TAC MODULAR_SLASH_FRICKE_INVOLUTION_CHARACTER THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators: W_n <d> = <e> W_n if d e == 1 (mod n).             *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_DIAMOND_OPERATOR = prove
 (`!n k d e f z.
        ~(n = 0) /\ (d * e == 1) (mod n) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        z IN upper_halfplane
        ==> fricke_involution n k (diamond_operator n k d f) z =
            diamond_operator n k e (fricke_involution n k f) z`,
  let lemma = prove
   (`!n k f g h z.
          (!x w. x IN congruence_subgroup_1 n /\ w IN upper_halfplane
                 ==> modular_slash k x f w = f w) /\
          g IN congruence_subgroup_0 n /\ h IN congruence_subgroup_0 n /\
          (g$2$2 == h$2$2) (mod &n) /\ z IN upper_halfplane
          ==> modular_slash k g f z = modular_slash k h f z`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `congruence_subgroup_1 n SUBSET group_carrier modular_group /\
      g IN group_carrier modular_group /\ h IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_1] THEN
      ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ASM_SIMP_TAC[IN_RIGHT_COSET; GSYM group_div;
                   CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d:num,n) /\ coprime(e,n)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(d * e == 1) (mod n)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[diamond_operator] THEN
  ABBREV_TAC
   `gd = @g. g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n)` THEN
  ABBREV_TAC
   `ge = @g. g IN congruence_subgroup_0 n /\ (g$2$2 == &e) (mod &n)` THEN
  SUBGOAL_THEN
   `(gd IN congruence_subgroup_0 n /\ (gd$2$2 == &d) (mod &n)) /\
    (ge IN congruence_subgroup_0 n /\ (ge$2$2 == &e) (mod &n))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gd"; "ge"] THEN CONJ_TAC THEN
    CONV_TAC SELECT_CONV THENL
     [MP_TAC(SPECL [`n:num`; `&d:int`]
        CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS);
      MP_TAC(SPECL [`n:num`; `&e:int`]
        CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS)] THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `ge:int^2^2`] CONGRUENCE_SUBGROUP_0_FRICKE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (ge:int^2^2) = &1 /\
    ring_matrix_det integer_ring (g':int^2^2) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_CMUL; ETA_AX] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2`; `ge:int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  MP_TAC(SPECL
   [`k:int`; `g':int^2^2`; `ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ; INT_LT_01] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC lemma THEN
  EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; FRICKE_MATRIX_DET;
               INT_OF_NUM_LT; LT_NZ] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `ge:int^2^2`] CONGRUENCE_SUBGROUP_0_DIAGONAL) THEN
  UNDISCH_TAC `(d * e == 1) (mod n)` THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `((gd:int^2^2)$2$2 == &d) (mod &n)` THEN
  UNDISCH_TAC `((ge:int^2^2)$2$2 == &e) (mod &n)` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Changes of the level: W_(m d) applied to f(d z), and W_(m d) f, in terms  *)
(* of W_m f.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_DILATION = prove
 (`!m d k f z.
        ~(d = 0)
        ==> fricke_involution (m * d) k (\z. f(Cx(&d) * z)) z =
            complex_zpow (Cx(sqrt(&d))) (--k) * fricke_involution m k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; SQRT_MUL; CX_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_ZPOW_MUL] THEN
  BINOP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC];
    AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_INV_MUL] THEN
    SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD]]);;

let FRICKE_INVOLUTION_LEVEL_MUL = prove
 (`!m d k f z.
        fricke_involution (m * d) k f z =
        complex_zpow (Cx(sqrt(&d))) k *
        fricke_involution m k f (Cx(&d) * z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; SQRT_MUL; CX_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN BINOP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_ZPOW_NEG; COMPLEX_INV_ZPOW; GSYM COMPLEX_ZPOW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBST1_TAC(SYM(SPEC `d:num` CX_SQRT_NUM_MUL)) THEN
  REWRITE_TAC[COMPLEX_INV_MUL] THEN
  ASM_CASES_TAC `Cx(sqrt(&d)) = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Level one, and the forms of level one at the level n.                     *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_1 = prove
 (`!k f. fricke_involution 1 k f = modular_slash k sl2_s f`,
  REWRITE_TAC[fricke_involution; sl2_s; SQRT_1; COMPLEX_ZPOW_ONE;
              COMPLEX_MUL_LID; ETA_AX]);;

let FRICKE_INVOLUTION_LEVEL_ONE = prove
 (`!n k f z.
        f IN modular_forms k (group_carrier modular_group) /\
        z IN upper_halfplane
        ==> fricke_involution n k f z =
            complex_zpow (Cx(sqrt(&n))) k * f(Cx(&n) * z)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[FRICKE_INVOLUTION; SQRT_0; COMPLEX_MUL_LZERO;
                    COMPLEX_INV_0; COMPLEX_NEG_0; COMPLEX_ZPOW_ZERO;
                    INT_NEG_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&n) * z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f(--inv(Cx(&n) * z)) = complex_zpow (Cx(&n) * z) k * f(Cx(&n) * z)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `f IN modular_forms k (group_carrier modular_group)` THEN
    REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_GENERATORS] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&n) * z` o el 2 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FRICKE_INVOLUTION; COMPLEX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_ZPOW_NEG; COMPLEX_INV_ZPOW; GSYM COMPLEX_ZPOW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBST1_TAC(SYM(SPEC `n:num` CX_SQRT_NUM_MUL)) THEN
  SUBGOAL_THEN `~(Cx(sqrt(&n)) = Cx(&0)) /\ ~(z = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_SQRT_NUM_EQ_0] THEN
    ASM_MESON_TAC[UPPER_HALFPLANE_NONZERO];
    CONV_TAC COMPLEX_FIELD]);;

let FRICKE_INVOLUTION_1_LEVEL_ONE = prove
 (`!k f z.
        f IN modular_forms k (group_carrier modular_group) /\
        z IN upper_halfplane
        ==> fricke_involution 1 k f z = f z`,
  SIMP_TAC[FRICKE_INVOLUTION_LEVEL_ONE; SQRT_1; COMPLEX_ZPOW_ONE;
           COMPLEX_MUL_LID]);;

let FRICKE_INVOLUTION_MODULAR_DISCRIMINANT = prove
 (`!n z. z IN upper_halfplane
         ==> fricke_involution n (&12) modular_discriminant z =
             Cx(&n pow 6) * modular_discriminant(Cx(&n) * z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `&12:int`; `modular_discriminant`; `z:complex`]
    FRICKE_INVOLUTION_LEVEL_ONE) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS;
               MODULAR_DISCRIMINANT_CUSP_FORM] THEN
  DISCH_THEN(K ALL_TAC) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_ZPOW_NUM; CX_POW] THEN
  SUBST1_TAC(SYM(SPEC `n:num` CX_SQRT_NUM_MUL)) THEN
  REWRITE_TAC[GSYM COMPLEX_POW_2; COMPLEX_POW_POW; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvalues and eigenspaces.                                              *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_EIGENVALUE = prove
 (`!n k f a.
        ~(n = 0) /\
        (!z. z IN upper_halfplane ==> fricke_involution n k f z = a * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> a pow 2 = complex_zpow (--Cx(&1)) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `\z. a * (f:complex->complex) z`;
    `fricke_involution n k f`; `z:complex`] FRICKE_INVOLUTION_EQ) THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE; FRICKE_INVOLUTION_CMUL; ETA_AX] THEN
  UNDISCH_TAC `~((f:complex->complex) z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let FRICKE_INVOLUTION_EIGENVALUE_MODULAR_FORMS = prove
 (`!n k f a.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n) /\
        (!z. z IN upper_halfplane ==> fricke_involution n k f z = a * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> a = Cx(&1) \/ a = --Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`; `a:complex`]
    FRICKE_INVOLUTION_EIGENVALUE) THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_MINUS_ONE] THEN
  COND_CASES_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_MESON_TAC[MODULAR_FORMS_ODD_WEIGHT; CONGRUENCE_SUBGROUP_0_NEG_1]);;

let FRICKE_INVOLUTION_EIGENSPACES = prove
 (`!n k f.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n)
        ==> ?f1 f2.
                f1 IN modular_forms k (congruence_subgroup_0 n) /\
                f2 IN modular_forms k (congruence_subgroup_0 n) /\
                (!z. z IN upper_halfplane
                     ==> fricke_involution n k f1 z = f1 z) /\
                (!z. z IN upper_halfplane
                     ==> fricke_involution n k f2 z = --(f2 z)) /\
                (!z. z IN upper_halfplane ==> f z = f1 z + f2 z)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\z. Cx(&1) / Cx(&2) * (f z + fricke_involution n k f z)` THEN
  EXISTS_TAC `\z. Cx(&1) / Cx(&2) * (f z - fricke_involution n k f z)` THEN
  REWRITE_TAC[FRICKE_INVOLUTION_CMUL; FRICKE_INVOLUTION_ADD;
              FRICKE_INVOLUTION_SUB; ETA_AX] THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_INVOLUTION] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_ADD THEN
    ASM_SIMP_TAC[ETA_AX; FRICKE_INVOLUTION_MODULAR_FORMS_0];
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_SUB THEN
    ASM_SIMP_TAC[ETA_AX; FRICKE_INVOLUTION_MODULAR_FORMS_0];
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

let FRICKE_INVOLUTION_EIGENSPACES_CUSP_FORMS = prove
 (`!n k f.
        ~(n = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n)
        ==> ?f1 f2.
                f1 IN cusp_forms k (congruence_subgroup_0 n) /\
                f2 IN cusp_forms k (congruence_subgroup_0 n) /\
                (!z. z IN upper_halfplane
                     ==> fricke_involution n k f1 z = f1 z) /\
                (!z. z IN upper_halfplane
                     ==> fricke_involution n k f2 z = --(f2 z)) /\
                (!z. z IN upper_halfplane ==> f z = f1 z + f2 z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  EXISTS_TAC `\z. Cx(&1) / Cx(&2) * (f z + fricke_involution n k f z)` THEN
  EXISTS_TAC `\z. Cx(&1) / Cx(&2) * (f z - fricke_involution n k f z)` THEN
  REWRITE_TAC[FRICKE_INVOLUTION_CMUL; FRICKE_INVOLUTION_ADD;
              FRICKE_INVOLUTION_SUB; ETA_AX] THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_INVOLUTION] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_ADD THEN
    ASM_SIMP_TAC[ETA_AX; FRICKE_INVOLUTION_CUSP_FORMS_0];
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_SUB THEN
    ASM_SIMP_TAC[ETA_AX; FRICKE_INVOLUTION_CUSP_FORMS_0];
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Atkin-Lehner matrices. For a divisor q of n, an integer matrix g is an    *)
(* Atkin-Lehner matrix for (n,q) if its determinant is q, q divides g$1$1    *)
(* and g$2$2, and n divides g$2$1; that is,                                  *)
(* g = ring_mat2 (&q * x) y (&n * u) (&q * v) with q x v - (n / q) y u = 1.  *)
(* Such matrices exist iff q is coprime to n / q.                            *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_MATRIX_EXISTS = prove
 (`!n q. q divides n /\ coprime(q,n DIV q)
         ==> ?g:int^2^2.
                ring_matrix_det integer_ring g = &q /\
                &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = 0` THEN
  ASM_REWRITE_TAC[DIV_ZERO; COPRIME_0; ARITH_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `n = q * (n DIV q)` MP_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  UNDISCH_TAC `coprime(q,n DIV q)` THEN SPEC_TAC(`n DIV q`,`m:num`) THEN
  GEN_TAC THEN REWRITE_TAC[num_coprime] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `!q m:int. coprime(q,m) ==> ?x y. q * x - m * y = &1`)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `ring_mat2 (&q * x) y (&q * &m) (&q):int^2^2` THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `&q * x - &m * y:int = &1` THEN CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE]);;

let ATKIN_LEHNER_MATRIX_EXPLICIT = prove
 (`!n q g:int^2^2.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2
        ==> ?x y u v. g = ring_mat2 (&q * x) y (&n * u) (&q * v) /\
                      &q * x * v - &(n DIV q) * y * u = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT; RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[int_divides] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int` SUBST_ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `b:int`; `u:int`; `v:int`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&q * (&q * x * v - &m * b * u):int = &q * &1` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING;
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]]);;

let ATKIN_LEHNER_MATRIX_IMP_COPRIME = prove
 (`!n q g:int^2^2.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2
        ==> coprime(q,n DIV q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; num_coprime] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The Fricke matrix is an Atkin-Lehner matrix for (n,n), and the            *)
(* Atkin-Lehner matrices for (n,1) are the elements of Gamma_0(n).           *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_MATRIX_FRICKE = prove
 (`!n. ring_matrix_det integer_ring
         (ring_mat2 (&0) (-- &1) (&n) (&0)) = &n /\
       &n divides (ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2)$1$1 /\
       &n divides (ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2)$2$1 /\
       &n divides (ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2)$2$2`,
  REWRITE_TAC[FRICKE_MATRIX_DET; RING_MAT2_COMPONENT; INT_DIVIDES_0;
              INT_DIVIDES_REFL]);;

let ATKIN_LEHNER_MATRIX_1 = prove
 (`!n g:int^2^2.
        ring_matrix_det integer_ring g = &1 /\
        &1 divides g$1$1 /\ &n divides g$2$1 /\ &1 divides g$2$2 <=>
        g IN congruence_subgroup_0 n`,
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP; INT_DIVIDES_1]);;

(* ------------------------------------------------------------------------- *)
(* An Atkin-Lehner matrix g for (n,q) normalizes Gamma_0(n): for h in        *)
(* Gamma_0(n) there are h' and h'' in Gamma_0(n) with g h = h' g and         *)
(* h g = g h''. The Atkin-Lehner matrices for (n,q) are the matrices h g     *)
(* with h in Gamma_0(n).                                                     *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER = prove
 (`!n q g h.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        h IN congruence_subgroup_0 n
        ==> ?h'. h' IN congruence_subgroup_0 n /\
                 ring_matrix_mul integer_ring g h =
                 ring_matrix_mul integer_ring h' g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q * m:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(q:num) divides q * m`;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  UNDISCH_TAC `h IN congruence_subgroup_0 (q * m)` THEN
  SPEC_TAC(`h:int^2^2`,`h:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              GSYM INT_OF_NUM_MUL; int_divides] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c':int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:int` SUBST_ALL_TAC)) THEN
  EXISTS_TAC
   `ring_mat2
     (&q * x * v * a + &q * &m * y * v * c - &q * &m * x * u * b -
      &m * y * u * d)
     (--(x * y * a) - &m * y * y * c + &q * x * x * b + x * y * d)
     ((&q * &m) *
      (u * v * a + &q * v * v * c - &m * u * u * b - u * v * d))
     (--(&m * y * u * a) - &q * &m * y * v * c + &q * &m * x * u * b +
      &q * x * v * d):int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
  REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER_ALT = prove
 (`!n q g h.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        h IN congruence_subgroup_0 n
        ==> ?h'. h' IN congruence_subgroup_0 n /\
                 ring_matrix_mul integer_ring h g =
                 ring_matrix_mul integer_ring g h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q * m:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(q:num) divides q * m`;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  UNDISCH_TAC `h IN congruence_subgroup_0 (q * m)` THEN
  SPEC_TAC(`h:int^2^2`,`h:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              GSYM INT_OF_NUM_MUL; int_divides] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c':int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:int` SUBST_ALL_TAC)) THEN
  EXISTS_TAC
   `ring_mat2
     (&q * x * v * a - &q * &m * x * y * c + &q * &m * u * v * b -
      &m * y * u * d)
     (y * v * a - &m * y * y * c + &q * v * v * b - y * v * d)
     ((&q * &m) *
      (--(x * u * a) + &q * x * x * c - &m * u * u * b + x * u * d))
     (--(&m * y * u * a) + &q * &m * x * y * c - &q * &m * u * v * b +
      &q * x * v * d):int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
  REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let ATKIN_LEHNER_MATRIX_COSET = prove
 (`!n q g g':int^2^2.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2
        ==> (ring_matrix_det integer_ring g' = &q /\
             &q divides g'$1$1 /\ &n divides g'$2$1 /\ &q divides g'$2$2 <=>
             ?h. h IN congruence_subgroup_0 n /\
                 g' = ring_matrix_mul integer_ring h g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`q * m:num`; `q:num`; `g:int^2^2`]
      ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
    MP_TAC(SPECL [`q * m:num`; `q:num`; `g':int^2^2`]
      ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
    ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(q:num) divides q * m`;
                 LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x2:int`; `y2:int`; `u2:int`; `v2:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC [`x1:int`; `y1:int`; `u1:int`; `v1:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_mat2 (&q * x2 * v1 - &m * y2 * u1) (x1 * y2 - x2 * y1)
                ((&q * &m) * (u2 * v1 - u1 * v2))
                (&q * x1 * v2 - &m * y1 * u2):int^2^2` THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
    REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
    REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2`
     (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MUL; IN_CONGRUENCE_SUBGROUP_0;
                IN_MODULAR_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[INT_MUL_LID] THEN
    UNDISCH_TAC `&q divides (g:int^2^2)$1$1` THEN
    UNDISCH_TAC `&(q * m) divides (g:int^2^2)$2$1` THEN
    UNDISCH_TAC `&q divides (g:int^2^2)$2$2` THEN
    UNDISCH_TAC `&(q * m) divides (h:int^2^2)$2$1` THEN
    SPEC_TAC(`h:int^2^2`,`h:int^2^2`) THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_COMPONENT; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Products. If g and g' are Atkin-Lehner matrices for (n,q) and (n,q'),     *)
(* then g g' is gcd(q,q') times an Atkin-Lehner matrix for (n,q''), where    *)
(* q'' = lcm(q,q') / gcd(q,q') (for exact divisors q and q' of n this is the *)
(* product of the prime powers of n that divide exactly one of them). For    *)
(* coprime q and q' the product is an Atkin-Lehner matrix for (n,q q'), and  *)
(* for q = q' it is q times an element of Gamma_0(n).                        *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_MATRIX_MUL = prove
 (`!n q q' g g':int^2^2.
        ~(q = 0) /\ ~(q' = 0) /\ q divides n /\ q' divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        ring_matrix_det integer_ring g' = &q' /\
        &q' divides g'$1$1 /\ &n divides g'$2$1 /\ &q' divides g'$2$2
        ==> ?h. ring_matrix_det integer_ring h =
                &(lcm(q,q') DIV gcd(q,q')) /\
                &(lcm(q,q') DIV gcd(q,q')) divides h$1$1 /\
                &n divides h$2$1 /\
                &(lcm(q,q') DIV gcd(q,q')) divides h$2$2 /\
                ring_matrix_mul integer_ring g g' =
                ring_matrix_mul integer_ring
                  (ring_matrix_scalar integer_ring (&(gcd(q,q')))) h`,
  let lemma = prove
   (`!n q q'. ~(q = 0) /\ ~(q' = 0) /\ q divides n /\ q' divides n
              ==> ?e s t m. ~(e = 0) /\ ~(s = 0) /\ ~(t = 0) /\
                            q = e * s /\ q' = e * t /\ n = e * s * t * m /\
                            gcd(q,q') = e /\
                            lcm(q,q') DIV gcd(q,q') = s * t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `q':num`] GCD_COPRIME_EXISTS) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:num`; `t:num`] THEN
    ABBREV_TAC `e = gcd(q:num,q')` THEN STRIP_TAC THEN
    SUBGOAL_THEN `lcm(q:num,q') = e * s * t` ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(s:num,t)` THEN ONCE_ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LCM_RMUL] THEN DISCH_TAC THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[LCM_EQ_MULT];
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `q':num`; `n:num`] LCM_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    MAP_EVERY EXISTS_TAC [`e:num`; `s:num`; `t:num`; `m:num`] THEN
    SUBGOAL_THEN `~(e = 0) /\ ~(s = 0) /\ ~(t = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN REWRITE_TAC[MULT_AC]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  MP_TAC(SPECL [`n:num`; `q':num`; `g':int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x2:int`; `y2:int`; `u2:int`; `v2:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`x1:int`; `y1:int`; `u1:int`; `v1:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `q':num`] lemma) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `s:num`; `t:num`; `m:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `n DIV q = t * m /\ n DIV q' = s * m` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ; MULT_EQ_0] THEN
    REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  UNDISCH_TAC `&q * x1 * v1 - &(n DIV q) * y1 * u1:int = &1` THEN
  UNDISCH_TAC `&q' * x2 * v2 - &(n DIV q') * y2 * u2:int = &1` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `ring_mat2 ((&s * &t) * (&e * x1 * x2 + &m * y1 * u2))
              (&s * x1 * y2 + &t * y1 * v2)
              ((&e * &s * &t * &m) * (&t * u1 * x2 + &s * v1 * u2))
              ((&s * &t) * (&m * u1 * y2 + &e * v1 * v2)):int^2^2` THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_SCALAR_MUL_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_EQ] THEN
  REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let ATKIN_LEHNER_MATRIX_MUL_COPRIME = prove
 (`!n q q' g g':int^2^2.
        q divides n /\ q' divides n /\ coprime(q,q') /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        ring_matrix_det integer_ring g' = &q' /\
        &q' divides g'$1$1 /\ &n divides g'$2$1 /\ &q' divides g'$2$2
        ==> ring_matrix_det integer_ring
              (ring_matrix_mul integer_ring g g') = &(q * q') /\
            &(q * q') divides (ring_matrix_mul integer_ring g g')$1$1 /\
            &n divides (ring_matrix_mul integer_ring g g')$2$1 /\
            &(q * q') divides (ring_matrix_mul integer_ring g g')$2$2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MUL; GSYM INT_OF_NUM_MUL; num_divides;
              num_coprime] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`g':int^2^2`; `g:int^2^2`] THEN
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let ATKIN_LEHNER_MATRIX_SQUARE = prove
 (`!n q g g':int^2^2.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        ring_matrix_det integer_ring g' = &q /\
        &q divides g'$1$1 /\ &n divides g'$2$1 /\ &q divides g'$2$2
        ==> ?h. h IN congruence_subgroup_0 n /\
                ring_matrix_mul integer_ring g g' =
                ring_matrix_mul integer_ring
                  (ring_matrix_scalar integer_ring (&q)) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `q:num`; `g:int^2^2`; `g':int^2^2`]
    ATKIN_LEHNER_MATRIX_MUL) THEN
  ASM_SIMP_TAC[GCD_REFL; LCM_REFL; DIV_REFL] THEN
  REWRITE_TAC[INT_DIVIDES_1; IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP;
              GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution W_q of level n and weight k, for a divisor q  *)
(* of n that is coprime to n / q: the slash by an Atkin-Lehner matrix for    *)
(* (n,q), normalized by q^(k/2).                                             *)
(* ------------------------------------------------------------------------- *)

let atkin_lehner_involution = new_definition
 `atkin_lehner_involution n q (k:int) (f:complex->complex) =
        \z. complex_zpow (Cx(sqrt(&q))) k *
            modular_slash k
             (@g. ring_matrix_det integer_ring g = &q /\
                  &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2)
             f z`;;

let ATKIN_LEHNER_INVOLUTION_MATRIX = prove
 (`!n q. q divides n /\ coprime(q,n DIV q)
         ==> ?g. ring_matrix_det integer_ring g = &q /\
                 &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
                 !k f. atkin_lehner_involution n q k f =
                       \z. complex_zpow (Cx(sqrt(&q))) k *
                           modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `@g:int^2^2. ring_matrix_det integer_ring g = &q /\
                &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2` THEN
  REWRITE_TAC[atkin_lehner_involution] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC ATKIN_LEHNER_MATRIX_EXISTS THEN ASM_REWRITE_TAC[]);;

let ATKIN_LEHNER_INVOLUTION = prove
 (`!n q k g f z.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k f z =
            complex_zpow (Cx(sqrt(&q))) k * modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ATKIN_LEHNER_MATRIX_IMP_COPRIME THEN
    EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g0:int^2^2`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_SLASH_MUL_INVARIANT_GEN THEN
  EXISTS_TAC `congruence_subgroup_0 n` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0];
    ASM_SMT_TAC[IN_MODULAR_FORMS]]);;

let ATKIN_LEHNER_INVOLUTION_1 = prove
 (`!n k f z.
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n 1 k f z = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `1`; `k:int`; `ring_matrix_1 integer_ring:int^2^2`;
    `f:complex->complex`; `z:complex`] ATKIN_LEHNER_INVOLUTION) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_ID; SQRT_1; COMPLEX_ZPOW_ONE;
                  COMPLEX_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; INTEGER_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT; INT_DIVIDES_1; INT_DIVIDES_0;
              DIVIDES_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let ATKIN_LEHNER_INVOLUTION_FRICKE = prove
 (`!n k f z.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n n k f z = fricke_involution n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fricke_involution] THEN
  MATCH_MP_TAC ATKIN_LEHNER_INVOLUTION THEN
  ASM_REWRITE_TAC[ATKIN_LEHNER_MATRIX_FRICKE; DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Linearity, and W_q f depends only on the values of f on the upper         *)
(* half-plane.                                                               *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_INVOLUTION_0 = prove
 (`!n q k. atkin_lehner_involution n q k (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[atkin_lehner_involution; MODULAR_SLASH_0; COMPLEX_MUL_RZERO]);;

let ATKIN_LEHNER_INVOLUTION_ADD = prove
 (`!n q k f1 f2.
        atkin_lehner_involution n q k (\z. f1 z + f2 z) =
        \z. atkin_lehner_involution n q k f1 z +
            atkin_lehner_involution n q k f2 z`,
  REWRITE_TAC[atkin_lehner_involution; MODULAR_SLASH_ADD;
              COMPLEX_ADD_LDISTRIB]);;

let ATKIN_LEHNER_INVOLUTION_SUB = prove
 (`!n q k f1 f2.
        atkin_lehner_involution n q k (\z. f1 z - f2 z) =
        \z. atkin_lehner_involution n q k f1 z -
            atkin_lehner_involution n q k f2 z`,
  REWRITE_TAC[atkin_lehner_involution; MODULAR_SLASH_SUB;
              COMPLEX_SUB_LDISTRIB]);;

let ATKIN_LEHNER_INVOLUTION_CMUL = prove
 (`!n q k c f.
        atkin_lehner_involution n q k (\z. c * f z) =
        \z. c * atkin_lehner_involution n q k f z`,
  REWRITE_TAC[atkin_lehner_involution; MODULAR_SLASH_CMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let ATKIN_LEHNER_INVOLUTION_NEG = prove
 (`!n q k f. atkin_lehner_involution n q k (\z. --(f z)) =
             \z. --(atkin_lehner_involution n q k f z)`,
  REWRITE_TAC[atkin_lehner_involution; MODULAR_SLASH_NEGATION;
              COMPLEX_MUL_RNEG]);;

let ATKIN_LEHNER_INVOLUTION_VSUM = prove
 (`!n q k (f:A->complex->complex) s.
        FINITE s
        ==> atkin_lehner_involution n q k (\z. vsum s (\i. f i z)) =
            \z. vsum s (\i. atkin_lehner_involution n q k (f i) z)`,
  SIMP_TAC[atkin_lehner_involution; MODULAR_SLASH_VSUM; VSUM_COMPLEX_LMUL]);;

let ATKIN_LEHNER_INVOLUTION_EQ = prove
 (`!n q k f f' z.
        q divides n /\ coprime(q,n DIV q) /\
        (!w. w IN upper_halfplane ==> f' w = f w) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k f' z =
            atkin_lehner_involution n q k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_DIV_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[modular_slash] THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* W_q maps the modular forms and the cusp forms for Gamma_0(n) to           *)
(* themselves.                                                               *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS = prove
 (`!n q k f.
        q divides n /\ coprime(q,n DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n)
        ==> atkin_lehner_involution n q k f IN
            modular_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_DIV_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
  EXISTS_TAC `congruence_subgroup_0 n` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

let ATKIN_LEHNER_INVOLUTION_CUSP_FORMS = prove
 (`!n q k f.
        q divides n /\ coprime(q,n DIV q) /\
        f IN cusp_forms k (congruence_subgroup_0 n)
        ==> atkin_lehner_involution n q k f IN
            cusp_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_DIV_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORMS_CMUL THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
  EXISTS_TAC `congruence_subgroup_0 n` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Composition: W_q W_q' = W_q'' with q'' = lcm(q,q') / gcd(q,q') on the     *)
(* forms for Gamma_0(n). So the W_q commute, each of them is an involution,  *)
(* and W_q W_q' = W_(q q') for coprime q and q'.                             *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_INVOLUTION_MUL = prove
 (`!n q q' k f z.
        q divides n /\ coprime(q,n DIV q) /\
        q' divides n /\ coprime(q',n DIV q') /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k
              (atkin_lehner_involution n q' k f) z =
            atkin_lehner_involution n (lcm(q,q') DIV gcd(q,q')) k f z`,
  let lemma = prove
   (`!n q q'. ~(q = 0) /\ ~(q' = 0) /\ q divides n /\ q' divides n
              ==> ~(gcd(q,q') = 0) /\ ~(lcm(q,q') DIV gcd(q,q') = 0) /\
                  (lcm(q,q') DIV gcd(q,q')) divides n /\
                  sqrt(&q) * sqrt(&q') =
                  &(gcd(q,q')) * sqrt(&(lcm(q,q') DIV gcd(q,q')))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `d = gcd(q:num,q')` THEN
    ABBREV_TAC `r = lcm(q:num,q') DIV d` THEN
    SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[GCD_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `lcm(q:num,q') = r * d` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN EXPAND_TAC "d" THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `q * q':num = d * d * r` ASSUME_TAC THENL
     [MP_TAC(SPECL [`q:num`; `q':num`] MULT_GCD_LCM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `q * q':num = d * d * 0` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; MULT_EQ_0];
      MP_TAC(SPECL [`q:num`; `q':num`; `n:num`] LCM_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[GSYM SQRT_MUL; REAL_OF_NUM_MUL] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_MUL_ASSOC; SQRT_MUL] THEN
      REWRITE_TAC[GSYM REAL_POW_2] THEN
      SIMP_TAC[SQRT_POW_2; REAL_POS]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q' = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_DIV_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  MP_TAC(SPECL [`n:num`; `q':num`] ATKIN_LEHNER_INVOLUTION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`; `q':num`; `q:num`; `g':int^2^2`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(SPECL [`q':num`; `q:num`] LCM_SYM) THEN
  SUBST1_TAC(SPECL [`q':num`; `q:num`] GCD_SYM) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `q':num`] lemma) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `lcm(q,q') DIV gcd(q,q')`; `k:int`; `h:int^2^2`;
    `f:complex->complex`; `z:complex`] ATKIN_LEHNER_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN
  MP_TAC(SPECL
   [`k:int`; `g':int^2^2`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULAR_SLASH_SCALAR_MUL; INT_OF_NUM_EQ; int_of_num_th] THEN
  SUBGOAL_THEN
   `complex_zpow (Cx(sqrt(&q))) k * complex_zpow (Cx(sqrt(&q'))) k =
    complex_zpow (Cx(&(gcd(q,q')))) k *
    complex_zpow (Cx(sqrt(&(lcm(q,q') DIV gcd(q,q'))))) k /\
    ~(complex_zpow (Cx(&(gcd(q,q')))) k = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL; GSYM CX_MUL; COMPLEX_ZPOW_EQ_0;
                    CX_INJ; REAL_OF_NUM_EQ];
    CONV_TAC COMPLEX_FIELD]);;

let ATKIN_LEHNER_INVOLUTION_INVOLUTION = prove
 (`!n q k f z.
        q divides n /\ coprime(q,n DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k
              (atkin_lehner_involution n q k f) z = f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_DIV_NONZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_MUL; GCD_REFL; LCM_REFL; DIV_REFL;
               ATKIN_LEHNER_INVOLUTION_1]);;

let ATKIN_LEHNER_INVOLUTION_MUL_COPRIME = prove
 (`!n q q' k f z.
        q divides n /\ coprime(q,n DIV q) /\
        q' divides n /\ coprime(q',n DIV q') /\ coprime(q,q') /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k
              (atkin_lehner_involution n q' k f) z =
            atkin_lehner_involution n (q * q') k f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_MUL] THEN
  SUBGOAL_THEN `gcd(q:num,q') = 1 /\ lcm(q,q') = q * q'`
   (fun th -> REWRITE_TAC[th; DIV_1]) THEN
  ASM_REWRITE_TAC[GSYM COPRIME_GCD; LCM_EQ_MULT]);;

let ATKIN_LEHNER_INVOLUTION_COMMUTE = prove
 (`!n q q' k f z.
        q divides n /\ coprime(q,n DIV q) /\
        q' divides n /\ coprime(q',n DIV q') /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k
              (atkin_lehner_involution n q' k f) z =
            atkin_lehner_involution n q' k
              (atkin_lehner_involution n q k f) z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_MUL] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  BINOP_TAC THENL [MATCH_ACCEPT_TAC LCM_SYM; MATCH_ACCEPT_TAC GCD_SYM]);;

let ATKIN_LEHNER_INVOLUTION_MUL_FRICKE = prove
 (`!n q k f z.
        ~(n = 0) /\ q divides n /\ coprime(q,n DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution n q k
              (atkin_lehner_involution n (n DIV q) k f) z =
            fricke_involution n k f z`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = 0` THEN
  ASM_REWRITE_TAC[DIV_ZERO; COPRIME_0; ARITH_EQ] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0) /\ (q * m) DIV m = q` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_MESON_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`q * m:num`; `q:num`; `m:num`; `k:int`; `f:complex->complex`;
    `z:complex`] ATKIN_LEHNER_INVOLUTION_MUL_COPRIME) THEN
  ASM_SIMP_TAC[DIV_MULT; ATKIN_LEHNER_INVOLUTION_FRICKE;
               NUMBER_RULE `(q:num) divides q * m /\ m divides q * m`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `coprime(q:num,m)` THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Eigenvalues and eigenspaces.                                              *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_INVOLUTION_EIGENVALUE = prove
 (`!n q k f a.
        q divides n /\ coprime(q,n DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        (!z. z IN upper_halfplane
             ==> atkin_lehner_involution n q k f z = a * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> a = Cx(&1) \/ a = --Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`n:num`; `q:num`; `k:int`; `\z. a * (f:complex->complex) z`;
    `atkin_lehner_involution n q k f`; `z:complex`]
   ATKIN_LEHNER_INVOLUTION_EQ) THEN
  ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_INVOLUTION;
               ATKIN_LEHNER_INVOLUTION_CMUL; ETA_AX] THEN
  UNDISCH_TAC `~((f:complex->complex) z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let ATKIN_LEHNER_INVOLUTION_EIGENSPACES = prove
 (`!n q k f.
        q divides n /\ coprime(q,n DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n)
        ==> ?f1 f2.
                f1 IN modular_forms k (congruence_subgroup_0 n) /\
                f2 IN modular_forms k (congruence_subgroup_0 n) /\
                (!z. z IN upper_halfplane
                     ==> atkin_lehner_involution n q k f1 z = f1 z) /\
                (!z. z IN upper_halfplane
                     ==> atkin_lehner_involution n q k f2 z = --(f2 z)) /\
                (!z. z IN upper_halfplane ==> f z = f1 z + f2 z)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\z. Cx(&1) / Cx(&2) * (f z + atkin_lehner_involution n q k f z)` THEN
  EXISTS_TAC
   `\z. Cx(&1) / Cx(&2) * (f z - atkin_lehner_involution n q k f z)` THEN
  REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_CMUL; ATKIN_LEHNER_INVOLUTION_ADD;
              ATKIN_LEHNER_INVOLUTION_SUB; ETA_AX] THEN
  ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_INVOLUTION] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_ADD THEN
    ASM_SIMP_TAC[ETA_AX; ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS];
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_SUB THEN
    ASM_SIMP_TAC[ETA_AX; ATKIN_LEHNER_INVOLUTION_MODULAR_FORMS];
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

let ATKIN_LEHNER_INVOLUTION_EIGENSPACES_CUSP_FORMS = prove
 (`!n q k f.
        q divides n /\ coprime(q,n DIV q) /\
        f IN cusp_forms k (congruence_subgroup_0 n)
        ==> ?f1 f2.
                f1 IN cusp_forms k (congruence_subgroup_0 n) /\
                f2 IN cusp_forms k (congruence_subgroup_0 n) /\
                (!z. z IN upper_halfplane
                     ==> atkin_lehner_involution n q k f1 z = f1 z) /\
                (!z. z IN upper_halfplane
                     ==> atkin_lehner_involution n q k f2 z = --(f2 z)) /\
                (!z. z IN upper_halfplane ==> f z = f1 z + f2 z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  EXISTS_TAC
   `\z. Cx(&1) / Cx(&2) * (f z + atkin_lehner_involution n q k f z)` THEN
  EXISTS_TAC
   `\z. Cx(&1) / Cx(&2) * (f z - atkin_lehner_involution n q k f z)` THEN
  REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_CMUL; ATKIN_LEHNER_INVOLUTION_ADD;
              ATKIN_LEHNER_INVOLUTION_SUB; ETA_AX] THEN
  ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_INVOLUTION] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_ADD THEN
    ASM_SIMP_TAC[ETA_AX; ATKIN_LEHNER_INVOLUTION_CUSP_FORMS];
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_SUB THEN
    ASM_SIMP_TAC[ETA_AX; ATKIN_LEHNER_INVOLUTION_CUSP_FORMS];
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Changes of the level. If n divides m and q is an exact divisor of m that  *)
(* divides n, then W_q of level m and W_q of level n agree on the forms of   *)
(* level n; W_q commutes with f(z) |-> f(d z); and for q coprime to m the    *)
(* operator W_q of level m q maps a form f of level m to q^(k/2) f(q z).     *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_INVOLUTION_LEVEL = prove
 (`!m n q k f z.
        n divides m /\ q divides n /\ coprime(q,m DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution m q k f z =
            atkin_lehner_involution n q k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q:num) divides m` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_DIV_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `q:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&n divides (g:int^2^2)$2$1` ASSUME_TAC THENL
   [UNDISCH_TAC `&m divides (g:int^2^2)$2$1` THEN
    UNDISCH_TAC `(n:num) divides m` THEN REWRITE_TAC[num_divides] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`m:num`; `q:num`; `k:int`; `g:int^2^2`; `f:complex->complex`;
    `z:complex`] ATKIN_LEHNER_INVOLUTION) THEN
  MP_TAC(SPECL
   [`n:num`; `q:num`; `k:int`; `g:int^2^2`; `f:complex->complex`;
    `z:complex`] ATKIN_LEHNER_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[MODULAR_FORMS_MONO; CONGRUENCE_SUBGROUP_0_SUBSET; SUBSET]);;

let ATKIN_LEHNER_INVOLUTION_DILATION = prove
 (`!n d q k f z.
        ~(d = 0) /\ q divides n /\ coprime(q,(n * d) DIV q) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution (n * d) q k (\z. f(Cx(&d) * z)) z =
            atkin_lehner_involution n q k f (Cx(&d) * z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q:num) divides n * d` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_DIV_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&d) * z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. f(Cx(&d) * z)) =
    modular_slash k (ring_mat2 (&d) (&0) (&0) (&1)) f`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH_UPPER_TRIANGULAR;
                int_of_num_th; COMPLEX_ADD_RID; COMPLEX_DIV_1;
                COMPLEX_ZPOW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash k (ring_mat2 (&d) (&0) (&0) (&1)) f IN
    modular_forms k (congruence_subgroup_0 (n * d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
    EXISTS_TAC `congruence_subgroup_0 n` THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0];
      MESON_TAC[CONGRUENCE_SUBGROUP_0_DILATION]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n * d:num`; `q:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?g':int^2^2.
        ring_matrix_det integer_ring g' = &q /\
        &q divides g'$1$1 /\ &n divides g'$2$1 /\ &q divides g'$2$2 /\
        ring_matrix_mul integer_ring (ring_mat2 (&d) (&0) (&0) (&1)) g =
        ring_matrix_mul integer_ring g' (ring_mat2 (&d) (&0) (&0) (&1))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&q divides (g:int^2^2)$2$2`; `&(n * d) divides (g:int^2^2)$2$1`;
      `&q divides (g:int^2^2)$1$1`;
      `ring_matrix_det integer_ring (g:int^2^2) = &q`] THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_DET_MAT2;
                RING_MAT2_COMPONENT; GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c':int`; `e:int`] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC) THEN DISCH_TAC THEN
    EXISTS_TAC `ring_mat2 a (&d * b) (&n * c) e:int^2^2` THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
                    INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
    UNDISCH_TAC `a * e - b * (&n * &d) * c:int = &q` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n * d:num`; `q:num`; `k:int`; `g:int^2^2`;
    `modular_slash k (ring_mat2 (&d) (&0) (&0) (&1)) f`; `z:complex`]
   ATKIN_LEHNER_INVOLUTION) THEN
  MP_TAC(SPECL
   [`n:num`; `q:num`; `k:int`; `g':int^2^2`; `f:complex->complex`;
    `Cx(&d) * z`] ATKIN_LEHNER_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `g:int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  MP_TAC(SPECL
   [`k:int`; `g':int^2^2`; `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                  INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
              COMPLEX_ADD_RID; COMPLEX_DIV_1; COMPLEX_ZPOW_ONE]);;

let ATKIN_LEHNER_INVOLUTION_LEVEL_COPRIME = prove
 (`!m q k f z.
        ~(q = 0) /\ coprime(q,m) /\
        f IN modular_forms k (congruence_subgroup_0 m) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution (m * q) q k f z =
            complex_zpow (Cx(sqrt(&q))) k * f(Cx(&q) * z)`,
  let lemma = prove
   (`!m q. ~(q = 0) ==> (m * q) DIV q = m`,
    MESON_TAC[DIV_MULT; MULT_SYM]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m * q:num`; `q:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
  ASM_SIMP_TAC[lemma; NUMBER_RULE `(q:num) divides m * q`] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`m * q:num`; `q:num`; `k:int`; `g:int^2^2`; `f:complex->complex`;
    `z:complex`] ATKIN_LEHNER_INVOLUTION) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides m * q`] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`k:int`; `congruence_subgroup_0 m`;
                  `congruence_subgroup_0 (m * q)`] MODULAR_FORMS_MONO) THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ASM SET_TAC[]];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC] THEN
  MP_TAC(SPECL [`m * q:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_SIMP_TAC[lemma; NUMBER_RULE `(q:num) divides m * q`;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mat2 (&q * x) y (&(m * q) * u) (&q * v):int^2^2 =
    ring_matrix_mul integer_ring
     (ring_mat2 x y (&m * u) (&q * v)) (ring_mat2 (&q) (&0) (&0) (&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ;
                GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `congruence_subgroup_0 m`; `f:complex->complex`;
    `ring_mat2 x y (&m * u) (&q * v):int^2^2`;
    `ring_mat2 (&q) (&0) (&0) (&1):int^2^2`; `z:complex`]
   MODULAR_SLASH_MUL_INVARIANT_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_DET_MAT2;
                    INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO;
                    INT_OF_NUM_LT; LT_NZ] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0];
      ASM_SMT_TAC[IN_MODULAR_FORMS];
      UNDISCH_TAC `&q * x * v - &m * y * u:int = &1` THEN
      CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
                COMPLEX_ADD_RID; COMPLEX_DIV_1; COMPLEX_ZPOW_ONE]]);;

let ATKIN_LEHNER_INVOLUTION_LEVEL_COPRIME_DILATION = prove
 (`!m q k f z.
        ~(q = 0) /\ coprime(q,m) /\
        f IN modular_forms k (congruence_subgroup_0 m) /\
        z IN upper_halfplane
        ==> atkin_lehner_involution (m * q) q k (\z. f(Cx(&q) * z)) z =
            complex_zpow (Cx(sqrt(&q))) (--k) * f z`,
  let lemma = prove
   (`!m q. ~(q = 0) ==> (m * q) DIV q = m`,
    MESON_TAC[DIV_MULT; MULT_SYM]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `q divides m * q /\ coprime(q,(m * q) DIV q) /\
    f IN modular_forms k (congruence_subgroup_0 (m * q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[lemma; NUMBER_RULE `(q:num) divides m * q`] THEN
    MP_TAC(SPECL [`k:int`; `congruence_subgroup_0 m`;
                  `congruence_subgroup_0 (m * q)`] MODULAR_FORMS_MONO) THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`m * q:num`; `q:num`; `k:int`;
    `\z. complex_zpow (Cx(sqrt(&q))) (--k) *
         atkin_lehner_involution (m * q) q k f z`;
    `\z. (f:complex->complex)(Cx(&q) * z)`; `z:complex`]
   ATKIN_LEHNER_INVOLUTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_LEVEL_COPRIME] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_ZPOW_ADD] THEN
    SUBGOAL_THEN `~(Cx(sqrt(&q)) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_SQRT_NUM_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM COMPLEX_ZPOW_ADD; INT_ADD_LINV; COMPLEX_ZPOW_0;
                 COMPLEX_MUL_LID];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_CMUL; ETA_AX] THEN
    ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_INVOLUTION]]);;

(* ------------------------------------------------------------------------- *)
(* The trace from Gamma_0(m p) to Gamma_0(m) for a prime p not dividing m.   *)
(* If g = ring_mat2 (&p * x) y (&(m * p) * u) (&p * v) is an Atkin-Lehner    *)
(* matrix for (m p,p), then the identity and the p matrices x_j with         *)
(* p x_j = g (1 j; 0 p), j < p, represent the cosets of Gamma_0(m p) in      *)
(* Gamma_0(m), and the slash by x_j is the slash by g followed by            *)
(* z |-> (z + j) / p. So the trace of f is                                   *)
(* f(z) + p^(-k/2) sum_(j < p) (W_p f)((z + j) / p).                         *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_TRACE_REPRESENTATIVES = prove
 (`!m p k f.
        prime p /\ coprime(p,m) /\
        f IN modular_forms k (congruence_subgroup_0 (m * p))
        ==> ?r. FINITE r /\ r SUBSET congruence_subgroup_0 m /\
                (!h. h IN congruence_subgroup_0 m
                     ==> ?!y. y IN r /\
                              h IN right_coset modular_group
                                     (congruence_subgroup_0 (m * p)) y) /\
                !z. z IN upper_halfplane
                    ==> vsum r (\y. modular_slash k y f z) =
                        f z +
                        complex_zpow (Cx(sqrt(&p))) (--k) *
                        vsum {j | j < p}
                             (\j. atkin_lehner_involution (m * p) p k f
                                    ((z + Cx(&j)) / Cx(&p)))`,
  let lemma1 = prove
   (`!m q. ~(q = 0) ==> (m * q) DIV q = m`,
    MESON_TAC[DIV_MULT; MULT_SYM])
  and lemma2 = prove
   (`!m p h y.
        coprime(p,m) /\
        h IN congruence_subgroup_0 m /\ y IN congruence_subgroup_0 m
        ==> (h IN right_coset modular_group
                    (congruence_subgroup_0 (m * p)) y <=>
             (h$2$1 * y$2$2 == y$2$1 * h$2$2) (mod &p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`modular_group`; `congruence_subgroup_0 (m * p)`; `h:int^2^2`;
      `y:int^2^2`] IN_RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 RIGHT_COSET_CONGRUENCE_SUBGROUP_0_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `&m divides (h:int^2^2)$2$1` THEN
    UNDISCH_TAC `&m divides (y:int^2^2)$2$1` THEN
    UNDISCH_TAC `coprime(p:num,m)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE)
  and lemma3 = prove
   (`!p a b c d m u j v x y:int.
        a * d - b * c = &1 /\ p * x * v - m * y * u = &1 /\
        (c * &1 == &0 * d) (mod p) /\
        (c * (m * u * j + p * v) == (m * u) * d) (mod p)
        ==> p divides &1`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p a b c d:int.
        a * d - b * c = &1 /\ (c * &1 == &0 * d) (mod p) /\ p divides d
        ==> p divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p x v m y u d:int.
        p * x * v - m * y * u = &1 /\ p divides (m * u) * d
        ==> p divides d`) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `v:int`; `m:int`; `y:int`; `u:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE)
  and lemma4 = prove
   (`!p c d m u i j v x y:int.
        coprime(p,c) /\ p * x * v - m * y * u = &1 /\
        (c * (m * u * i + p * v) == (m * u) * d) (mod p) /\
        (c * (m * u * j + p * v) == (m * u) * d) (mod p)
        ==> (i == j) (mod p)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p i j:int. p divides (i - j) ==> (i == j) (mod p)`) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p x v m y u d:int.
        p * x * v - m * y * u = &1 /\ p divides (m * u) * d
        ==> p divides d`) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `v:int`; `m:int`; `y:int`; `u:int`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p c w:int. coprime(p,c) /\ p divides c * w ==> p divides w`) THEN
    EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p c d m u i j v:int.
        (c * (m * u * i + p * v) == (m * u) * d) (mod p) /\
        (c * (m * u * j + p * v) == (m * u) * d) (mod p)
        ==> p divides c * ((m * u) * (i - j))`) THEN
    MAP_EVERY EXISTS_TAC [`d:int`; `v:int`] THEN ASM_REWRITE_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides &1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_ONE]; ALL_TAC] THEN
  MP_TAC(SPECL [`m * p:num`; `p:num`] ATKIN_LEHNER_MATRIX_EXISTS) THEN
  ASM_SIMP_TAC[lemma1; NUMBER_RULE `(p:num) divides m * p`] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m * p:num`; `p:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_SIMP_TAC[lemma1; NUMBER_RULE `(p:num) divides m * p`;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_1 integer_ring IN congruence_subgroup_0 m /\
    (!j:num. ring_mat2 x (x * &j + y) (&m * u) (&m * u * &j + &p * v)
             IN congruence_subgroup_0 m)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                INT_DIVIDES_0] THEN
    REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; GEN_TAC] THEN
    UNDISCH_TAC `&p * x * v - &m * y * u:int = &1` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  EXISTS_TAC
   `(ring_matrix_1 integer_ring:int^2^2) INSERT
    IMAGE (\j. ring_mat2 x (x * &j + y) (&m * u) (&m * u * &j + &p * v))
          {j | j < p}` THEN
  SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_CONGRUENCE_SUBGROUP_0_MAT2]) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[EXISTS_IN_INSERT; FORALL_IN_INSERT; EXISTS_IN_IMAGE;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[lemma2] THEN
    REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN
     `!j:num. ~(((c:int) * &1 == &0 * d) (mod &p) /\
                (c * (&m * u * &j + &p * v) == (&m * u) * d) (mod &p))`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`&p:int`; `a:int`; `b:int`; `c:int`; `d:int`; `&m:int`; `u:int`;
        `&j:int`; `v:int`; `x:int`; `y:int`] lemma3) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < p /\ j < p /\
            ((c:int) * (&m * u * &i + &p * v) == (&m * u) * d) (mod &p) /\
            (c * (&m * u * &j + &p * v) == (&m * u) * d) (mod &p)
            ==> i = j`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[num_congruent] THEN
      MATCH_MP_TAC lemma4 THEN
      MAP_EVERY EXISTS_TAC
       [`c:int`; `d:int`; `&m:int`; `u:int`; `v:int`; `x:int`; `y:int`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((c:int) * &1 == &0 * d) (mod &p) \/
      ?j. j < p /\
          (c * (&m * u * &j + &p * v) == (&m * u) * d) (mod &p)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(&p:int) divides c` THENL
       [DISJ1_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
        DISJ2_TAC] THEN
      SUBGOAL_THEN `?t:int. (c * t == d) (mod &p)`
      (X_CHOOSE_TAC `t:int`) THENL
       [SUBGOAL_THEN `coprime(&p:int,c)` MP_TAC THENL
         [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
          CONV_TAC INTEGER_RULE];
        ALL_TAC] THEN
      EXISTS_TAC `num_of_int(t rem &p)` THEN
      SUBGOAL_THEN `&(num_of_int(t rem &p)):int = t rem &p`
      ASSUME_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC INT_LT_REM THEN
        ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`t:int`; `&p:int`] INT_REM_MOD_SELF) THEN
        UNDISCH_TAC `(c * t:int == d) (mod &p)` THEN
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j:num. ~(ring_matrix_1 integer_ring =
              ring_mat2 x (x * &j + y) (&m * u)
                        (&m * u * &j + &p * v):int^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_EQ] THEN GEN_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &1)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    UNDISCH_TAC `&p * x * v - &m * y * u:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[IN_IMAGE; MODULAR_SLASH_ID] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_MAT2_EQ; GSYM INT_OF_NUM_EQ; FINITE_NUMSEG_LT] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `&p * x * v - &m * y * u:int = &1` THEN
    CONV_TAC INT_RING;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z + Cx(&j)) / Cx(&p) IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_CX;
                REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`m * p:num`; `p:num`; `k:int`;
    `ring_mat2 (&p * x) y (&(m * p) * u) (&p * v):int^2^2`;
    `f:complex->complex`; `(z + Cx(&j)) / Cx(&p)`]
   ATKIN_LEHNER_INVOLUTION) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides m * p`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `complex_zpow (Cx(sqrt(&p))) (--k) * complex_zpow (Cx(sqrt(&p))) k =
    Cx(&1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_ZPOW_NEG] THEN MATCH_MP_TAC COMPLEX_MUL_LINV THEN
    ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_SQRT_NUM_EQ_0];
    ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LID]] THEN
  MP_TAC(SPECL
   [`k:int`; `&p:int`;
    `ring_mat2 x (x * &j + y) (&m * u) (&m * u * &j + &p * v):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_SCALAR_MUL) THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 (&p * x) y (&(m * p) * u) (&p * v):int^2^2`;
    `ring_mat2 (&1) (&j) (&0) (&p):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; LT_NZ;
                  INTEGER_MATRIX_DET_MAT2; INT_MUL_LID; INT_MUL_RZERO;
                  INT_SUB_RZERO] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring
     (ring_mat2 (&p * x) y (&(m * p) * u) (&p * v))
     (ring_mat2 (&1) (&j) (&0) (&p)) =
    ring_matrix_mul integer_ring (ring_matrix_scalar integer_ring (&p))
     (ring_mat2 x (x * &j + y) (&m * u) (&m * u * &j + &p * v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_SCALAR_MUL_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
              COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `~(complex_zpow (Cx(&p)) k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
    CONV_TAC COMPLEX_FIELD]);;

let ATKIN_LEHNER_TRACE_MODULAR_FORMS = prove
 (`!m p k f.
        prime p /\ coprime(p,m) /\
        f IN modular_forms k (congruence_subgroup_0 (m * p))
        ==> (\z. f z +
                 complex_zpow (Cx(sqrt(&p))) (--k) *
                 vsum {j | j < p}
                      (\j. atkin_lehner_involution (m * p) p k f
                             ((z + Cx(&j)) / Cx(&p))))
            IN modular_forms k (congruence_subgroup_0 m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `p:num`; `k:int`; `f:complex->complex`]
    ATKIN_LEHNER_TRACE_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULAR_FORMS_EQ THEN
  EXISTS_TAC `\z. vsum r (\y. modular_slash k y f z)` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_TRACE_GEN THEN
  EXISTS_TAC `congruence_subgroup_0 (m * p)` THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                  CONGRUENCE_SUBGROUP_0_SUBSET] THEN
  CONV_TAC NUMBER_RULE);;

let ATKIN_LEHNER_TRACE_CUSP_FORMS = prove
 (`!m p k f.
        prime p /\ coprime(p,m) /\
        f IN cusp_forms k (congruence_subgroup_0 (m * p))
        ==> (\z. f z +
                 complex_zpow (Cx(sqrt(&p))) (--k) *
                 vsum {j | j < p}
                      (\j. atkin_lehner_involution (m * p) p k f
                             ((z + Cx(&j)) / Cx(&p))))
            IN cusp_forms k (congruence_subgroup_0 m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `p:num`; `k:int`; `f:complex->complex`]
    ATKIN_LEHNER_TRACE_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CUSP_FORMS_EQ THEN
  EXISTS_TAC `\z. vsum r (\y. modular_slash k y f z)` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORMS_TRACE_GEN THEN
  EXISTS_TAC `congruence_subgroup_0 (m * p)` THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                  CONGRUENCE_SUBGROUP_0_SUBSET] THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Atkin-Lehner matrices and characters. Let g be an Atkin-Lehner matrix for *)
(* (n,q): determinant q, q dividing g$1$1 and g$2$2, n dividing g$2$1. For h *)
(* in Gamma_0(n) the matrix h' in Gamma_0(n) with g h = h' g has             *)
(* h'$2$2 == h$2$2 (mod n DIV q) and h'$2$2 == h$1$1 (mod q). So g           *)
(* normalizes Gamma_1(n), the slash by g maps the forms for Gamma_1(n) to    *)
(* themselves, and also the forms with a character c that agrees on the      *)
(* numbers coprime to n with a character mod n DIV q. The slash by g of      *)
(* f(q z), f of level n DIV q with character c', is q^-k f up to the value   *)
(* of c' at g$1$1; and for p dividing n the slash by g of f(p z) is the      *)
(* slash of f by an Atkin-Lehner matrix for (n DIV p,q), at p z. The         *)
(* diagonal entries of g are coprime to n DIV q. The slash of a form f of    *)
(* level n with character c by an Atkin-Lehner matrix g for (n q,q) is       *)
(* f(q z) times the value of c at g$2$2.                                     *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER_DIAGONAL = prove
 (`!n q g h.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        h IN congruence_subgroup_0 n
        ==> ?h'. h' IN congruence_subgroup_0 n /\
                 (h'$2$2 == h$2$2) (mod &(n DIV q)) /\
                 (h'$2$2 == h$1$1) (mod &q) /\
                 ring_matrix_mul integer_ring g h =
                 ring_matrix_mul integer_ring h' g`,
  let lemma = prove
   (`!l q x y u v h h'.
        &q * x * v - &l * y * u = &1 /\
        h IN congruence_subgroup_0 (l * q) /\
        h' IN congruence_subgroup_0 (l * q) /\
        ring_matrix_mul integer_ring
          (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v)) h =
        ring_matrix_mul integer_ring
          h' (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v))
        ==> (h'$2$2 == h$2$2) (mod &l) /\ (h'$2$2 == h$1$1) (mod &q)`,
    REPLICATE_TAC 6 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`;
      `a':int`; `b':int`; `c':int`; `d':int`] THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; RING_MAT2_COMPONENT; GSYM INT_OF_NUM_MUL] THEN
    STRIP_TAC THEN CONJ_TAC THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`; `h:int^2^2`]
    CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h':int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `?l:num. n = l * q` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * q) DIV q = l` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  ASM_REWRITE_TAC[]);;

let CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER = prove
 (`!n q g h.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        h IN congruence_subgroup_1 n
        ==> ?h'. h' IN congruence_subgroup_1 n /\
                 ring_matrix_mul integer_ring g h =
                 ring_matrix_mul integer_ring h' g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`; `h:int^2^2`]
    CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER_DIAGONAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h':int^2^2` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT] THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_IMP_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `h IN congruence_subgroup_1 n` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1] THEN
  MAP_EVERY UNDISCH_TAC
   [`((h':int^2^2)$2$2 == (h:int^2^2)$2$2) (mod &(n DIV q))`;
    `((h':int^2^2)$2$2 == (h:int^2^2)$1$1) (mod &q)`] THEN
  SUBGOAL_THEN `n = n DIV q * q` MP_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SPEC_TAC(`n DIV q`,`l:num`) THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[num_coprime; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

let MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_1 = prove
 (`!n q k g f.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> modular_slash k g f IN
            modular_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

let MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_1 = prove
 (`!n q k g f.
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        f IN cusp_forms k (congruence_subgroup_1 n)
        ==> modular_slash k g f IN cusp_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONGRUENCE_SUBGROUP_1_ATKIN_LEHNER THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

let MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER = prove
 (`!n q k c c' g f.
        ~(n = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN modular_forms_character k n c
        ==> modular_slash k g f IN modular_forms_character k n c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `n DIV q divides n` ASSUME_TAC THENL
   [SUBGOAL_THEN `n = n DIV q * q` MP_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    SPEC_TAC(`n DIV q`,`l:num`) THEN GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_1 THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`; `h:int^2^2`]
    CONGRUENCE_SUBGROUP_0_ATKIN_LEHNER_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (g:int^2^2) /\
    &0 < ring_matrix_det integer_ring (h:int^2^2) /\
    &0 < ring_matrix_det integer_ring (h':int^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
    SUBGOAL_THEN
     `h IN group_carrier modular_group /\ h' IN group_carrier modular_group`
    MP_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `h:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`k:int`; `h':int^2^2`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k g
      (\w. c'(num_of_int((h:int^2^2)$2$2 rem &(n DIV q))) * f w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CHARACTER_SLASH_INDUCED THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MODULAR_SLASH_CMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM THEN
    ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0_COPRIME]]);;

let MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_CHARACTER = prove
 (`!n q k c c' g f.
        ~(n = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN cusp_forms_character k n c
        ==> modular_slash k g f IN cusp_forms_character k n c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_MODULAR_FORMS_CHARACTER THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `c':num->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    MATCH_MP_TAC MODULAR_SLASH_ATKIN_LEHNER_CUSP_FORMS_1 THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS]]);;

let MODULAR_SLASH_ATKIN_LEHNER_DILATION = prove
 (`!n q k c' g f z.
        ~(n = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        dirichlet_character (n DIV q) c' /\
        f IN modular_forms_character k (n DIV q) c' /\
        z IN upper_halfplane
        ==> modular_slash k g (\w. f(Cx(&q) * w)) z =
            cnj(c'(num_of_int(g$1$1 rem &(n DIV q)))) * f z /
            complex_zpow (Cx(&q)) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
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
  REWRITE_TAC[RING_MAT2_COMPONENT; GSYM MODULAR_SLASH_DILATION] THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 (&q) (&0) (&0) (&1):int^2^2`;
    `ring_mat2 (&q * x) y (&(l * q) * u) (&q * v):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                  INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (ring_mat2 (&q) (&0) (&0) (&1))
      (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v)) =
    ring_matrix_mul integer_ring (ring_matrix_scalar integer_ring (&q))
      (ring_mat2 (&q * x) y (&l * u) v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_SCALAR_MUL_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_SCALAR_MUL; INT_OF_NUM_EQ; int_of_num_th] THEN
  SUBGOAL_THEN
   `ring_mat2 (&q * x) y (&l * u) v IN congruence_subgroup_0 l`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
     [UNDISCH_TAC `&q * x * v - &l * y * u:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (&q * x) y (&l * u) v:int^2^2`; `z:complex`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [IN_MODULAR_FORMS_CHARACTER]) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`l:num`; `c':num->complex`; `(&q * x) * v:int`; `1`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&q * x * v - &l * y * u:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th]) THEN
  MP_TAC(SPECL
   [`l:num`; `c':num->complex`;
    `num_of_int((&q * x) rem &l) * num_of_int(v rem &l)`;
    `num_of_int(((&q * x) * v) rem &l)`] DIRICHLET_CHARACTER_CONG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_MUL;
                 INT_OF_NUM_OF_INT_REM] THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL
   [`l:num`; `c':num->complex`; `num_of_int((&q * x) rem &l)`]
   DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `c'(num_of_int((&q * x) rem &l)) * c'(num_of_int(v rem &l)) = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN CONV_TAC COMPLEX_RING;
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING]);;

let MODULAR_SLASH_ATKIN_LEHNER_DILATION_COPRIME = prove
 (`!n p q g.
        ~(p = 0) /\ ~(q = 0) /\ p divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2
        ==> ?g'. ring_matrix_det integer_ring g' = &q /\
                 &q divides g'$1$1 /\ &(n DIV p) divides g'$2$1 /\
                 &q divides g'$2$2 /\
                 !k f z. z IN upper_halfplane
                         ==> modular_slash k g (\w. f(Cx(&p) * w)) z =
                             modular_slash k g' f (Cx(&p) * z)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?l:num. n = l * p` (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[divides; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * p) DIV p = l` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  UNDISCH_TAC `&(l * p) divides (c:int)` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides; GSYM INT_OF_NUM_MUL]) THEN
  EXISTS_TAC `ring_mat2 a (&p * b) (&l * e) d:int^2^2` THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * (&l * &p) * e:int = &q` THEN
    CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM MODULAR_SLASH_DILATION] THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring
          (ring_mat2 (&p) (&0) (&0) (&1):int^2^2) /\
    &0 < ring_matrix_det integer_ring
          (ring_mat2 a b ((&l * &p) * e) d:int^2^2) /\
    &0 < ring_matrix_det integer_ring
          (ring_mat2 a (&p * b) (&l * e) d:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                INT_SUB_RZERO] THEN
    SUBGOAL_THEN `a * d - (&p * b) * &l * e:int = &q` SUBST1_TAC THENL
     [UNDISCH_TAC `a * d - b * (&l * &p) * e:int = &q` THEN
      CONV_TAC INT_RING;
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k (ring_mat2 (&p) (&0) (&0) (&1))
      (modular_slash k (ring_mat2 a (&p * b) (&l * e) d) f) z` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[MODULAR_SLASH_DILATION]] THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC INT_RING);;

let ATKIN_LEHNER_MATRIX_COPRIME = prove
 (`!n q (g:int^2^2).
        ~(q = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2
        ==> coprime(g$1$1,&(n DIV q)) /\ coprime(g$2$2,&(n DIV q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN CONV_TAC INTEGER_RULE);;

let MODULAR_SLASH_ATKIN_LEHNER_LEVEL_COPRIME = prove
 (`!n q k c g f z.
        ~(q = 0) /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &(n * q) divides g$2$1 /\ &q divides g$2$2 /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> modular_slash k g f z =
            c(num_of_int(g$2$2 rem &n)) * f(Cx(&q) * z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n * q:num`; `q:num`; `g:int^2^2`]
    ATKIN_LEHNER_MATRIX_EXPLICIT) THEN
  SUBGOAL_THEN `(n * q) DIV q = n` SUBST1_TAC THENL
   [ASM_MESON_TAC[DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[NUMBER_RULE `(q:num) divides n * q`;
                  LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `u:int`; `v:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_mat2 (&q * x) y (&(n * q) * u) (&q * v) =
    ring_matrix_mul integer_ring
      (ring_mat2 x y (&n * u) (&q * v)) (ring_mat2 (&q) (&0) (&0) (&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ;
                GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 x y (&n * u) (&q * v) IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
     [UNDISCH_TAC `&q * x * v - &n * y * u:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 x y (&n * u) (&q * v):int^2^2`;
    `ring_mat2 (&q) (&0) (&0) (&1):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                  INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `&q * x * v - &n * y * u:int = &1` THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_DILATION] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ring_mat2 x y (&n * u) (&q * v):int^2^2`; `Cx(&q) * z`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [IN_MODULAR_FORMS_CHARACTER]) THEN
  ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE; RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* The trace with character. Let m divide n, let c' be a character mod m     *)
(* that agrees with c on the numbers coprime to n, and let r be a finite set *)
(* of representatives of the cosets of Gamma_0(n) in Gamma_0(m). For a form  *)
(* f of level n with character c the sum over y in r of                      *)
(* cnj(c'(y$2$2)) * modular_slash k y f is a form of level m with character  *)
(* c': right multiplication by x in Gamma_0(m) permutes the cosets, and      *)
(* y x = h (p y) with h in Gamma_0(n) and h$2$2 (p y)$2$2 == y$2$2 x$2$2     *)
(* (mod m).                                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_TRACE = prove
 (`!k n m c c' r f.
        ~(n = 0) /\ m divides n /\ dirichlet_character m c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        FINITE r /\ r SUBSET congruence_subgroup_0 m /\
        (!h. h IN congruence_subgroup_0 m
             ==> ?!y. y IN r /\
                      h IN right_coset modular_group
                             (congruence_subgroup_0 n) y) /\
        f IN modular_forms_character k n c
        ==> (\z. vsum r (\y. cnj(c'(num_of_int(y$2$2 rem &m))) *
                             modular_slash k y f z))
            IN modular_forms_character k m c'`,
  let lemma = prove
   (`!m c' a b g x.
        ~(m = 0) /\ dirichlet_character m c' /\
        coprime(a,&m) /\ coprime(b,&m) /\ (g * b == a * x) (mod &m)
        ==> cnj(c'(num_of_int(a rem &m))) * c'(num_of_int(g rem &m)) =
            c'(num_of_int(x rem &m)) * cnj(c'(num_of_int(b rem &m)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `c':num->complex`; `a:int`]
      DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
    MP_TAC(SPECL [`m:num`; `c':num->complex`; `b:int`]
      DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
    MP_TAC(SPECL [`m:num`; `c':num->complex`; `g:int`; `b:int`]
      DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL) THEN
    MP_TAC(SPECL [`m:num`; `c':num->complex`; `a:int`; `x:int`]
      DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a * x) rem &m = (g * b) rem &m` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `(g * b:int == a * x) (mod &m)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    CONV_TAC COMPLEX_RING) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN r
                ==> y IN congruence_subgroup_0 m /\
                    y IN group_carrier modular_group /\
                    &0 < ring_matrix_det integer_ring y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `y IN congruence_subgroup_0 m` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `y IN group_carrier modular_group` MP_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_CHARACTER_FROM_SLASH THEN
  EXISTS_TAC `{}:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN
    ASM_SIMP_TAC[EMPTY_SUBSET; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_VSUM; MODULAR_SLASH_CMUL] THEN
  REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (congruence_subgroup_0 m)`;
    `congruence_subgroup_0 n`; `r:int^2^2->bool`; `x:int^2^2`]
   RIGHT_COSET_REPRESENTATIVES_PERMUTES) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED;
               CONJUNCT2 SUBGROUP_GENERATED;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               CONGRUENCE_SUBGROUP_0_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `vsum r ((\y. c'(num_of_int((x:int^2^2)$2$2 rem &m)) *
                 cnj(c'(num_of_int(y$2$2 rem &m))) *
                 modular_slash k y f z) o (p:int^2^2->int^2^2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_INJECTION THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(p:int^2^2->int^2^2) y IN r` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:int^2^2` o
    check (fun th -> can (find_term (fun t ->
      is_const t && fst(dest_const t) = "right_coset")) (concl th) &&
      not(can (find_term (fun t ->
      is_const t && fst(dest_const t) = "?!")) (concl th)))) THEN
  FIRST_X_ASSUM(fun th ->
    STRIP_ASSUME_TAC(SPEC `y:int^2^2` th) THEN
    STRIP_ASSUME_TAC(SPEC `(p:int^2^2->int^2^2) y` th)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `congruence_subgroup_0 n SUBSET group_carrier modular_group`
  ASSUME_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:int^2^2) IN congruence_subgroup_0 m /\
    y IN group_carrier modular_group /\
    (p:int^2^2->int^2^2) y IN congruence_subgroup_0 m /\
    p y IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; GROUP_MUL] THEN
  ABBREV_TAC
   `h = group_mul modular_group (group_mul modular_group y x)
          (group_inv modular_group ((p:int^2^2->int^2^2) y))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `h IN group_carrier modular_group /\ h IN congruence_subgroup_0 m /\
    group_mul modular_group y x = group_mul modular_group h (p y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      MP_TAC(SPECL [`n:num`; `m:num`] CONGRUENCE_SUBGROUP_0_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      EXPAND_TAC "h" THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID; GROUP_MUL]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `y:int^2^2`; `x:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`k:int`; `h:int^2^2`; `(p:int^2^2->int^2^2) y`; `f:complex->complex`;
    `z:complex`] MODULAR_SLASH_MUL_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `modular_slash k ((p:int^2^2->int^2^2) y) (modular_slash k h f) z =
    c'(num_of_int((h:int^2^2)$2$2 rem &m)) * modular_slash k (p y) f z`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `modular_slash k ((p:int^2^2->int^2^2) y)
        (\w. c'(num_of_int((h:int^2^2)$2$2 rem &m)) * f w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_FORMS_CHARACTER_SLASH_INDUCED THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[MODULAR_SLASH_CMUL]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_COPRIME] THEN
  MP_TAC(SPECL [`m:num`; `y:int^2^2`; `x:int^2^2`]
    CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
  MP_TAC(SPECL [`m:num`; `h:int^2^2`; `(p:int^2^2->int^2^2) y`]
    CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

let CUSP_FORMS_CHARACTER_TRACE = prove
 (`!k n m c c' r f.
        ~(n = 0) /\ m divides n /\ dirichlet_character m c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        FINITE r /\ r SUBSET congruence_subgroup_0 m /\
        (!h. h IN congruence_subgroup_0 m
             ==> ?!y. y IN r /\
                      h IN right_coset modular_group
                             (congruence_subgroup_0 n) y) /\
        f IN cusp_forms_character k n c
        ==> (\z. vsum r (\y. cnj(c'(num_of_int(y$2$2 rem &m))) *
                             modular_slash k y f z))
            IN cusp_forms_character k m c'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `m:num`; `c:num->complex`; `c':num->complex`;
    `r:int^2^2->bool`; `f:complex->complex`]
   MODULAR_FORMS_CHARACTER_TRACE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\z. vsum r (\y. cnj(c'(num_of_int(y$2$2 rem &m))) *
                     modular_slash k y f z))
    IN cusp_forms k {}`
  MP_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN
    ASM_SIMP_TAC[EMPTY_SUBSET; NOT_IN_EMPTY;
                 CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS] THEN
    SUBGOAL_THEN `y IN group_carrier modular_group` MP_TAC THENL
     [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0; SUBSET];
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the cosets of Gamma_0(m p) in Gamma_0(m), for a prime  *)
(* p not dividing m, from an Atkin-Lehner matrix ring_mat2 (&p * x) y (&(m * *)
(* p) * u) (&p * v) for (m p,p): the identity and the matrices x_j, j < p,   *)
(* with p x_j = g (1,j; 0,p). (These are the representatives of              *)
(* ATKIN_LEHNER_TRACE_REPRESENTATIVES above, whose proof is repeated here    *)
(* since that theorem does not name them.)                                   *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_COSET_REPRESENTATIVES = prove
 (`!m p x y u v.
        prime p /\ coprime(p,m) /\ &p * x * v - &m * y * u = &1
        ==> (!j. ring_mat2 x (x * &j + y) (&m * u) (&m * u * &j + &p * v) IN
                 congruence_subgroup_0 m) /\
            (!h. h IN congruence_subgroup_0 m
                 ==> ?!g. g IN ring_matrix_1 integer_ring INSERT
                               IMAGE (\j. ring_mat2 x (x * &j + y) (&m * u)
                                                   (&m * u * &j + &p * v))
                                     {j | j < p} /\
                          h IN right_coset modular_group
                                 (congruence_subgroup_0 (m * p)) g) /\
            (!i j. i < p /\ j < p /\
                   ring_mat2 x (x * &i + y) (&m * u)
                             (&m * u * &i + &p * v):int^2^2 =
                   ring_mat2 x (x * &j + y) (&m * u) (&m * u * &j + &p * v)
                   ==> i = j) /\
            (!j. ~(ring_matrix_1 integer_ring:int^2^2 =
                   ring_mat2 x (x * &j + y) (&m * u)
                             (&m * u * &j + &p * v)))`,
  let lemma2 = prove
   (`!m p h y.
        coprime(p,m) /\
        h IN congruence_subgroup_0 m /\ y IN congruence_subgroup_0 m
        ==> (h IN right_coset modular_group
                    (congruence_subgroup_0 (m * p)) y <=>
             (h$2$1 * y$2$2 == y$2$1 * h$2$2) (mod &p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`modular_group`; `congruence_subgroup_0 (m * p)`; `h:int^2^2`;
      `y:int^2^2`] IN_RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 RIGHT_COSET_CONGRUENCE_SUBGROUP_0_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `&m divides (h:int^2^2)$2$1` THEN
    UNDISCH_TAC `&m divides (y:int^2^2)$2$1` THEN
    UNDISCH_TAC `coprime(p:num,m)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE)
  and lemma3 = prove
   (`!p a b c d m u j v x y:int.
        a * d - b * c = &1 /\ p * x * v - m * y * u = &1 /\
        (c * &1 == &0 * d) (mod p) /\
        (c * (m * u * j + p * v) == (m * u) * d) (mod p)
        ==> p divides &1`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p a b c d:int.
        a * d - b * c = &1 /\ (c * &1 == &0 * d) (mod p) /\ p divides d
        ==> p divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p x v m y u d:int.
        p * x * v - m * y * u = &1 /\ p divides (m * u) * d
        ==> p divides d`) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `v:int`; `m:int`; `y:int`; `u:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE)
  and lemma4 = prove
   (`!p c d m u i j v x y:int.
        coprime(p,c) /\ p * x * v - m * y * u = &1 /\
        (c * (m * u * i + p * v) == (m * u) * d) (mod p) /\
        (c * (m * u * j + p * v) == (m * u) * d) (mod p)
        ==> (i == j) (mod p)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p i j:int. p divides (i - j) ==> (i == j) (mod p)`) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p x v m y u d:int.
        p * x * v - m * y * u = &1 /\ p divides (m * u) * d
        ==> p divides d`) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `v:int`; `m:int`; `y:int`; `u:int`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p c w:int. coprime(p,c) /\ p divides c * w ==> p divides w`) THEN
    EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p c d m u i j v:int.
        (c * (m * u * i + p * v) == (m * u) * d) (mod p) /\
        (c * (m * u * j + p * v) == (m * u) * d) (mod p)
        ==> p divides c * ((m * u) * (i - j))`) THEN
    MAP_EVERY EXISTS_TAC [`d:int`; `v:int`] THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides &1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_ONE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_1 integer_ring IN congruence_subgroup_0 m /\
    (!j:num. ring_mat2 x (x * &j + y) (&m * u) (&m * u * &j + &p * v)
             IN congruence_subgroup_0 m)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                INT_DIVIDES_0] THEN
    REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; GEN_TAC] THEN
    UNDISCH_TAC `&p * x * v - &m * y * u:int = &1` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_CONGRUENCE_SUBGROUP_0_MAT2]) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[EXISTS_IN_INSERT; FORALL_IN_INSERT; EXISTS_IN_IMAGE;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[lemma2] THEN
    REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN
     `!j:num. ~(((c:int) * &1 == &0 * d) (mod &p) /\
                (c * (&m * u * &j + &p * v) == (&m * u) * d) (mod &p))`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`&p:int`; `a:int`; `b:int`; `c:int`; `d:int`; `&m:int`; `u:int`;
        `&j:int`; `v:int`; `x:int`; `y:int`] lemma3) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < p /\ j < p /\
            ((c:int) * (&m * u * &i + &p * v) == (&m * u) * d) (mod &p) /\
            (c * (&m * u * &j + &p * v) == (&m * u) * d) (mod &p)
            ==> i = j`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[num_congruent] THEN
      MATCH_MP_TAC lemma4 THEN
      MAP_EVERY EXISTS_TAC
       [`c:int`; `d:int`; `&m:int`; `u:int`; `v:int`; `x:int`; `y:int`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((c:int) * &1 == &0 * d) (mod &p) \/
      ?j. j < p /\
          (c * (&m * u * &j + &p * v) == (&m * u) * d) (mod &p)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(&p:int) divides c` THENL
       [DISJ1_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
        DISJ2_TAC] THEN
      SUBGOAL_THEN `?t:int. (c * t == d) (mod &p)`
      (X_CHOOSE_TAC `t:int`) THENL
       [SUBGOAL_THEN `coprime(&p:int,c)` MP_TAC THENL
         [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
          CONV_TAC INTEGER_RULE];
        ALL_TAC] THEN
      EXISTS_TAC `num_of_int(t rem &p)` THEN
      SUBGOAL_THEN `&(num_of_int(t rem &p)):int = t rem &p`
      ASSUME_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC INT_LT_REM THEN
        ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`t:int`; `&p:int`] INT_REM_MOD_SELF) THEN
        UNDISCH_TAC `(c * t:int == d) (mod &p)` THEN
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[RING_MAT2_EQ; GSYM INT_OF_NUM_EQ] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `&p * x * v - &m * y * u:int = &1` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_EQ] THEN GEN_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &1)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    UNDISCH_TAC `&p * x * v - &m * y * u:int = &1` THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The slash by an Atkin-Lehner matrix g for (n,q), applied twice to a form  *)
(* of level n with a character c that agrees on the numbers coprime to n     *)
(* with a character c' mod n DIV q.                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_ATKIN_LEHNER_SQUARE = prove
 (`!n q k c c' g f z.
        ~(n = 0) /\ q divides n /\
        ring_matrix_det integer_ring g = &q /\
        &q divides g$1$1 /\ &n divides g$2$1 /\ &q divides g$2$2 /\
        dirichlet_character (n DIV q) c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> modular_slash k g (modular_slash k g f) z =
            (c'(num_of_int(g$2$2 rem &(n DIV q))) *
             cnj(c'(num_of_int(g$1$1 rem &(n DIV q)))) /
             complex_zpow (Cx(&q)) k) * f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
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
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  MP_TAC(SPECL
   [`k:int`; `ring_mat2 (&q * x) y (&(l * q) * u) (&q * v):int^2^2`;
    `ring_mat2 (&q * x) y (&(l * q) * u) (&q * v):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `h:int^2^2 =
    ring_mat2 (&q * x * x + &l * y * u) (y * (x + v))
              (&(l * q) * u * (x + v)) (&l * u * y + &q * v * v)` THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring
      (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v))
      (ring_mat2 (&q * x) y (&(l * q) * u) (&q * v)) =
    ring_matrix_mul integer_ring (ring_matrix_scalar integer_ring (&q)) h`
  SUBST1_TAC THENL
   [EXPAND_TAC "h" THEN
    REWRITE_TAC[INTEGER_MATRIX_SCALAR_MUL_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_SCALAR_MUL; INT_OF_NUM_EQ; int_of_num_th] THEN
  SUBGOAL_THEN `h IN congruence_subgroup_0 (l * q)` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&q * x * v - &l * y * u:int = &1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `l * q:num`; `l:num`; `c:num->complex`; `c':num->complex`;
    `f:complex->complex`; `h:int^2^2`; `(h:int^2^2)$2$2`; `z:complex`]
   MODULAR_FORMS_CHARACTER_SLASH_INDUCED) THEN
  ASM_REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`;
                  NUMBER_RULE `(l:num) divides l * q`] THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "h" THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `(&l * u * y + &q * v * v) rem &l = ((&q * v) * v) rem &l /\
    ((&q * x) * v) rem &l = &1 rem &l`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `&q * x * v - &l * y * u:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `c':num->complex`; `&q * v:int`; `v:int`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL) THEN
  MP_TAC(SPECL [`l:num`; `c':num->complex`; `&q * x:int`; `v:int`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL) THEN
  MP_TAC(SPECL [`l:num`; `c':num->complex`; `&q * x:int`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&q * x * v - &l * y * u:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `c':num->complex`; `&1:int`; `1`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th]) THEN
  SUBGOAL_THEN `~(complex_zpow (Cx(&q)) k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* More on the Fricke involution, for arbitrary functions. On the imaginary  *)
(* axis, f(i / (sqrt(n) t)) = i^k t^k (W_n f)(i t / sqrt(n)), which is the   *)
(* definition of the involution; the q-coefficients of W_n W_n f are those   *)
(* of (-1)^k f; W_n f is holomorphic on the upper half-plane if f is; the    *)
(* relation f = (-1)^k W_1 f at the point -1/z is f(-1/z) = z^k f(z); and    *)
(* W_n f = g gives f = (-1)^k W_n g.                                         *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_II_CX = prove
 (`!n k f t.
        ~(n = 0) /\ &0 < t
        ==> f(ii * Cx(inv(sqrt(&n) * t))) =
            ii pow k * Cx t pow k *
            fricke_involution n (&k) f (ii * Cx(t / sqrt(&n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(sqrt(&n)) = Cx(&0)) /\ ~(Cx t = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; SQRT_EQ_0; REAL_OF_NUM_EQ; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[FRICKE_INVOLUTION] THEN
  SUBGOAL_THEN `Cx(sqrt(&n)) * ii * Cx(t / sqrt(&n)) = ii * Cx t`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN
    UNDISCH_TAC `~(Cx(sqrt(&n)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `--inv(Cx(&n) * ii * Cx(t / sqrt(&n))) = ii * Cx(inv(sqrt(&n) * t))`
  SUBST1_TAC THENL
   [SUBST1_TAC(SYM(SPEC `n:num` CX_SQRT_NUM_MUL)) THEN
    REWRITE_TAC[CX_DIV; CX_INV; CX_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(Cx(sqrt(&n)) = Cx(&0))`; `~(Cx t = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ZPOW_NEG; COMPLEX_ZPOW_NUM; COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN `~(ii pow k = Cx(&0)) /\ ~(Cx t pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; II_NZ]; CONV_TAC COMPLEX_FIELD]);;

let QCOEFFICIENT_FRICKE_INVOLUTION_SQUARE = prove
 (`!n k G f m.
        ~(n = 0) /\ sl2_t IN G /\ f IN modular_forms k G
        ==> qcoefficient (&1)
              (fricke_involution n k (fricke_involution n k f)) m =
            complex_zpow (--Cx(&1)) k * qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `fricke_involution n k (fricke_involution n k f)`;
    `\z. complex_zpow (--Cx(&1)) k * (f:complex->complex) z`]
   QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
  ASM_REWRITE_TAC[]);;

let HOLOMORPHIC_ON_FRICKE_INVOLUTION = prove
 (`!n k f. ~(n = 0) /\ f holomorphic_on upper_halfplane
           ==> fricke_involution n k f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fricke_involution] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
  ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ]);;

let FRICKE_INVOLUTION_1_INVERSION = prove
 (`!k f. (!z. z IN upper_halfplane
              ==> f z = --Cx(&1) pow k * fricke_involution 1 (&k) f z)
         ==> !z. z IN upper_halfplane ==> f(--inv z) = z pow k * f z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FRICKE_INVOLUTION; SQRT_1; COMPLEX_MUL_LID; COMPLEX_ZPOW_NEG;
              COMPLEX_ZPOW_NUM] THEN
  DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `--inv z:complex`) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`1`; `z:complex`] FRICKE_IN_UPPER_HALFPLANE) THEN
    ASM_REWRITE_TAC[ARITH_EQ; COMPLEX_MUL_LID];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_INV_NEG; COMPLEX_NEG_NEG; COMPLEX_INV_INV] THEN
  SUBST1_TAC(COMPLEX_RING `--inv z = --Cx(&1) * inv z`) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; COMPLEX_POW_INV;
              COMPLEX_INV_INV] THEN
  SUBGOAL_THEN `~(--Cx(&1) pow k = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0] THEN CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_FIELD]);;

let FRICKE_INVOLUTION_SWAP = prove
 (`!n k f g.
        ~(n = 0) /\
        (!z. z IN upper_halfplane ==> fricke_involution n k f z = g z)
        ==> !z. z IN upper_halfplane
                ==> f z = complex_zpow (--Cx(&1)) k *
                          fricke_involution n k g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:int`; `fricke_involution n k f`; `g:complex->complex`;
    `z:complex`] FRICKE_INVOLUTION_EQ) THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_ZPOW_MUL] THEN
  REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
              COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution and the slash by Gamma_0(n), for arbitrary          *)
(* functions: with w the matrix of rows (0,-1), (n,0),                       *)
(* w (a, b; n c, d) = (d, -c; -n b, a) w, so the slash by (a, b; n c, d) of  *)
(* W_n f is W_n of the slash of f by (d, -c; -n b, a). If f has period 1,    *)
(* the slash of W_n f by a matrix of Gamma_0(n) depends only on the first    *)
(* row of the matrix, and after a translation by -b / a only on the upper    *)
(* right entry b modulo the upper left entry a. If W_n f = g and g           *)
(* transforms under Gamma_0(n) with the conjugate of a character c, then f   *)
(* transforms with c.                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_FRICKE_INVOLUTION = prove
 (`!n k f a b c d z.
        ~(n = 0) /\ a * d - &n * b * c = &1 /\ z IN upper_halfplane
        ==> modular_slash k (ring_mat2 a b (&n * c) d)
                          (fricke_involution n k f) z =
            fricke_involution n k
              (modular_slash k (ring_mat2 d (--c) (--(&n * b)) a) f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring
           (ring_mat2 (&0) (-- &1) (&n) (&0):int^2^2) /\
    &0 < ring_matrix_det integer_ring (ring_mat2 a b (&n * c) d:int^2^2) /\
    &0 < ring_matrix_det integer_ring
           (ring_mat2 d (--c) (--(&n * b)) a:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FRICKE_MATRIX_DET] THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
    UNDISCH_TAC `a * d - &n * b * c:int = &1` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[fricke_involution; MODULAR_SLASH_CMUL; ETA_AX] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC INT_RING);;

let MODULAR_SLASH_FRICKE_INVOLUTION_LOWER = prove
 (`!n k f j z.
        ~(n = 0) /\ (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        z IN upper_halfplane
        ==> modular_slash k (ring_mat2 (&1) (&0) (&n * j) (&1))
              (fricke_involution n k f) z =
            fricke_involution n k f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:int`; `f:complex->complex`; `&1:int`; `&0:int`; `j:int`;
    `&1:int`; `z:complex`] MODULAR_SLASH_FRICKE_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_NEG_0; MODULAR_SLASH_TRANSLATION] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERIODIC_UPPER_HALFPLANE_INTEGER) THEN
  ASM_SIMP_TAC[]);;

let MODULAR_SLASH_FRICKE_INVOLUTION_FIRST_ROW = prove
 (`!n k f x y z.
        ~(n = 0) /\ (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        x IN congruence_subgroup_0 n /\ y IN congruence_subgroup_0 n /\
        x$1$1 = y$1$1 /\ x$1$2 = y$1$2 /\ z IN upper_halfplane
        ==> modular_slash k x (fricke_involution n k f) z =
            modular_slash k y (fricke_involution n k f) z`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `s:int`; `t:int`; `a':int`; `b':int`; `s':int`;
    `t':int`; `z:complex`] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `a:int = a'` (SUBST_ALL_TAC o SYM) THEN
  UNDISCH_THEN `b:int = b'` (SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC `(&n:int) divides s` THEN
  UNDISCH_TAC `(&n:int) divides s'` THEN
  REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `u':int` THEN DISCH_THEN SUBST_ALL_TAC THEN
  X_GEN_TAC `u:int` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 a b (&n * u) t:int^2^2 =
    ring_matrix_mul integer_ring
      (ring_mat2 (&1) (&0) (&n * (u * t' - t * u')) (&1))
      (ring_mat2 a b (&n * u') t')`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    MAP_EVERY UNDISCH_TAC
     [`a * t - b * &n * u:int = &1`; `a * t' - b * &n * u':int = &1`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULAR_SLASH_MUL o lhand o snd) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN ANTS_TAC THENL
   [INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MODULAR_SLASH_EQ THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_FRICKE_INVOLUTION_LOWER THEN
  ASM_REWRITE_TAC[]);;

let MODULAR_SLASH_FRICKE_INVOLUTION_FIRST_ROW_MOD = prove
 (`!n k p f x y z.
        ~(n = 0) /\ ~(p = 0) /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        x IN congruence_subgroup_0 n /\ y IN congruence_subgroup_0 n /\
        x$1$1 = &p /\ y$1$1 = &p /\ (x$1$2 == y$1$2) (mod &p) /\
        z IN upper_halfplane
        ==> modular_slash k x (fricke_involution n k f)
              (z - Cx(real_of_int(x$1$2) / &p)) =
            modular_slash k y (fricke_involution n k f)
              (z - Cx(real_of_int(y$1$2) / &p))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `s:int`; `t:int`; `a':int`; `b':int`; `s':int`;
    `t':int`; `z:complex`] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `a:int = &p` SUBST_ALL_TAC THEN
  UNDISCH_THEN `a':int = &p` SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `j:int` o
    GEN_REWRITE_RULE I [int_congruent]) THEN
  SUBGOAL_THEN
   `ring_mat2 (&p) b s' (s' * j + t'):int^2^2 IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (&p) b' s' t':int^2^2 IN congruence_subgroup_0 n` THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`&p * t' - b' * s':int = &1`; `b - b':int = &p * j`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k (ring_mat2 (&p) b s' (s' * j + t'):int^2^2)
      (fricke_involution n k f) (z - Cx(real_of_int b / &p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_FRICKE_INVOLUTION_FIRST_ROW THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; TRANSLATION_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (&p) b s' (s' * j + t'):int^2^2 =
    ring_matrix_mul integer_ring
      (ring_mat2 (&p) b' s' t') (ring_mat2 (&1) j (&0) (&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    UNDISCH_TAC `b - b':int = &p * j` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULAR_SLASH_MUL o lhand o snd) THEN
  ASM_REWRITE_TAC[TRANSLATION_IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (&p) b' s' t':int^2^2 IN congruence_subgroup_0 n` THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
    INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_TRANSLATION] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `real_of_int b / &p = real_of_int j + real_of_int b' / &p`
  SUBST1_TAC THENL
   [UNDISCH_TAC `b - b':int = &p * j` THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `~(p = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING]);;

let MODULAR_SLASH_FRICKE_INVOLUTION_CHARACTER_REV = prove
 (`!n k c f g.
        ~(n = 0) /\ dirichlet_character n c /\
        (!z. z IN upper_halfplane ==> fricke_involution n k f z = g z) /\
        (!x z. x IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash k x g z =
                   cnj(c(num_of_int(x$2$2 rem &n))) * g z)
        ==> !x z. x IN congruence_subgroup_0 n /\ z IN upper_halfplane
                  ==> modular_slash k x f z =
                      c(num_of_int(x$2$2 rem &n)) * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
   FRICKE_INVOLUTION_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:int`; `\m. cnj((c:num->complex) m)`; `g:complex->complex`;
    `x:int^2^2`; `z:complex`] MODULAR_SLASH_FRICKE_INVOLUTION_CHARACTER) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; CNJ_CNJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k x
      (\w. complex_zpow (--Cx(&1)) k * fricke_involution n k g w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_SIMP_TAC[];
    REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_AC]]);;
