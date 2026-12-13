(* ========================================================================= *)
(* Modular forms on the congruence subgroups Gamma_0(n), Gamma_1(n) and      *)
(* Gamma(n): the maps f(z) |-> f(d z), the diamond operators, and forms with *)
(* a Dirichlet character.                                                    *)
(*                                                                           *)
(* The groups are congruence_subgroup_0 n, congruence_subgroup_1 n and       *)
(* principal_congruence_subgroup n (Library/matrix_groups.ml and             *)
(* Modular/congruence.ml), and the forms on them are modular_forms k G and   *)
(* cusp_forms k G of Modular/modular_forms.ml, with the theory of            *)
(* Modular/subgroup_forms.ml for subgroups of finite index. Levels are       *)
(* natural numbers n; a statement holds for all n, including n = 0, unless   *)
(* it assumes ~(n = 0). Dirichlet characters are those of 100/dirichlet.ml:  *)
(* functions c:num->complex with dirichlet_character n c. Three constants    *)
(* are defined:                                                              *)
(*                                                                           *)
(*   diamond_operator n k d f       the diamond operator <d> of level n in   *)
(*                                  weight k: the slash of f by a matrix of  *)
(*                                  Gamma_0(n) with the lower right entry    *)
(*                                  congruent to d mod n if d is coprime to  *)
(*                                  n, and the zero function otherwise       *)
(*   modular_forms_character k n c  the forms f on Gamma_1(n) with           *)
(*                                  modular_slash k g f = c(d) f on the      *)
(*                                  upper half-plane for g in Gamma_0(n),    *)
(*                                  where d = num_of_int(g$2$2 rem &n) is    *)
(*                                  the residue of the lower right entry     *)
(*   cusp_forms_character k n c     the same for cusp forms                  *)
(*                                                                           *)
(* Forms on the three families:                                              *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUPS_SUBSET,                              *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_MONO (and _1_, PRINCIPAL_),         *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE (and all with CUSP_FORMS): *)
(*     forms on Gamma_0(n) are forms on Gamma_1(n), and these are forms on   *)
(*     Gamma(n); forms of level n are forms of level m for a multiple m of   *)
(*     n; for n = 1 all are the forms of level one.                          *)
(*   MODULAR_CUSP_WIDTH_PRINCIPAL_CONGRUENCE_SUBGROUP,                       *)
(*   MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_0, _1 (and _DIV, _ID, _S): for   *)
(*     n > 0 and g in the modular group with the entry c at (2,1), the width *)
(*     modular_cusp_width G g is n for Gamma(n), n / gcd(n,c^2) for          *)
(*     Gamma_0(n) and n / gcd(n,c) for Gamma_1(n): 1 at the identity and n   *)
(*     at sl2_s. (At the irregular cusp of Gamma_1(4) this is twice the      *)
(*     geometric width.)                                                     *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES (and _0_),                  *)
(*   MODULAR_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_QSERIES (and _CUSP): on the *)
(*     upper half-plane a form on Gamma_1(n) is the sum of its q-series in   *)
(*     nome (&1), and a form on Gamma(n), n > 0, and its slashes by elements *)
(*     of the modular group are the sums of their q-series in nome (&n).     *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM (and _1_, _EQ, _PRIME),       *)
(*   MODULAR_FORMS_MODULE_CONGRUENCE_SUBGROUP_0_FINITE_DIMENSION (and _1_,   *)
(*     _PRIME): the Sturm bound and the bound (k m) DIV 12 + 1 for the       *)
(*     dimension, where m is the index of Gamma_0(n) for Gamma_0(n) and      *)
(*     phi(n) times that index for Gamma_1(n); the index of Gamma_0(p) is    *)
(*     p + 1 for a prime p.                                                  *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_PRIME,                              *)
(*   CUSP_FORMS_CONGRUENCE_SUBGROUP_0_PRIME,                                 *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_CUSPS: for a prime p a holomorphic  *)
(*     function invariant under Gamma_0(p) is a form (a cusp form) iff it    *)
(*     and its slash by sl2_s are bounded (tend to 0) at +i oo; for n > 0    *)
(*     the conditions at the cusps of Gamma_0(n) are conditions on a set of  *)
(*     representatives of the cusps (CONGRUENCE_SUBGROUP_0_PRIME_CUSPS and   *)
(*     CONGRUENCE_SUBGROUP_0_CUSP_REPRESENTATIVES of Modular/congruence.ml). *)
(*                                                                           *)
(* The maps f(z) |-> f(d z), d > 0, written \z. f(Cx(&d) * z). They are the  *)
(* slash by the matrix ring_mat2 (&d) (&0) (&0) (&1) in any weight; this,    *)
(* their injectivity and the q-coefficients of f(d z) are in                 *)
(* Modular/modular_forms.ml. Here:                                           *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_DILATION (and _1_, PRINCIPAL_, and  *)
(*     all with CUSP_FORMS): forms of level n go to forms of level n d.      *)
(*                                                                           *)
(* The diamond operators. Here f is a function that is invariant under       *)
(* Gamma_1(n) in weight k, and equations between functions hold on the       *)
(* upper half-plane:                                                         *)
(*   DIAMOND_OPERATOR, DIAMOND_OPERATOR_NOT_COPRIME: for d coprime to n the  *)
(*     operator <d> is the slash by one matrix g of Gamma_0(n) with          *)
(*     g$2$2 == d (mod n), for all weights and functions; otherwise it is 0. *)
(*   DIAMOND_OPERATOR_MODULAR_SLASH: <d> f = modular_slash k g f for every g *)
(*     in Gamma_0(n) with g$2$2 == d (mod n).                                *)
(*   DIAMOND_OPERATOR_ADD, _SUB, _CMUL, _NEG, _VSUM, _0, _EQ, _CONG, _MOD:   *)
(*     <d> is linear, respects equality on the upper half-plane, and         *)
(*     depends on d only mod n (for all functions).                          *)
(*   DIAMOND_OPERATOR_INVARIANT, DIAMOND_OPERATOR_MODULAR_FORMS,             *)
(*   DIAMOND_OPERATOR_CUSP_FORMS: <d> f is again invariant under Gamma_1(n), *)
(*     and forms (cusp forms) on Gamma_1(n) go to such forms.                *)
(*   DIAMOND_OPERATOR_1, _MUL, _COMMUTE, _INVERSE, _NEG_1, _PRED,            *)
(*   DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0: <1> f = f; <d> <e> f = <d e> f, *)
(*     so the operators commute and <d> <e> f = f if d e == 1 (mod n);       *)
(*     <d> f = (-1)^k f if d == -1 (mod n); and <d> f = f for d coprime to   *)
(*     n if f is invariant under Gamma_0(n).                                 *)
(*   DIAMOND_OPERATOR_DILATION: for d coprime to n e the operator <d> of     *)
(*     level n e applied to f(e z) is (<d> f)(e z).                          *)
(*   For n = 0 the group Gamma_1(0) consists of the translations, <1> is     *)
(*   the identity on functions of period 1 and <d> = 0 for all other d.      *)
(*                                                                           *)
(* Forms with character, for n > 0 and a Dirichlet character c mod n (the    *)
(* closure properties hold for all n and all functions c):                   *)
(*   MODULAR_FORMS_CHARACTER_SLASH,                                          *)
(*   MODULAR_FORMS_CHARACTER_FRACTIONAL_LINEAR:                              *)
(*     modular_slash k g f = c(d) f, that is, f(g z) = c(d) j(g,z)^k f(z),   *)
(*     for g in Gamma_0(n) and any d with g$2$2 == d (mod n).                *)
(*   MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR (and _COPRIME, and with CUSP): *)
(*     f is a form with character c iff it is a form on Gamma_1(n) with      *)
(*     <d> f = c(d) f for all d, or for all d coprime to n; the coefficients *)
(*     of <d> f are c(d) times those of f.                                   *)
(*   CUSP_FORMS_CHARACTER_ALT: the cusp forms with character c are the forms *)
(*     with character c that are cusp forms on Gamma_1(n).                   *)
(*   MODULAR_FORMS_CHARACTER_ADD, _SUB, _CMUL, _NEG, _VSUM, _0, _EQ, _MUL,   *)
(*     _POW (and with CUSP): the spaces are closed under linear combinations *)
(*     and changes off the upper half-plane; products have the sum of the    *)
(*     weights and the product of the characters.                            *)
(*   MODULAR_FORMS_CHARACTER_CHI_0, MODULAR_FORMS_CHARACTER_EQ_RESIDUES,     *)
(*   MODULAR_FORMS_CHARACTER_PARITY: the forms with the principal character  *)
(*     chi_0 n are the forms on Gamma_0(n); the space depends only on the    *)
(*     values of c at the d < n coprime to n; and c(n - 1) = (-1)^k unless   *)
(*     the form vanishes on the upper half-plane.                            *)
(*   MODULAR_FORMS_CHARACTER_PROJECTION,                                     *)
(*   MODULAR_FORMS_CHARACTER_DECOMPOSITION, _PROJECTION_EQ,                  *)
(*   _DECOMPOSITION_UNIQUE, _INDEPENDENT, _DISTINCT,                         *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DECOMPOSITION (and with CUSP): the  *)
(*     forms on Gamma_1(n) are the direct sum of the spaces of forms with    *)
(*     character c over the Dirichlet characters c mod n. The component of   *)
(*     f for c is the function (1 / phi(n)) sum_d cnj(c(d)) <d> f, the sum   *)
(*     over the d < n coprime to n; these add up to f, the component of a    *)
(*     form with character c' is the form itself if c = c' and 0 otherwise,  *)
(*     so the decomposition is unique.                                       *)
(*   MODULAR_FORMS_CHARACTER_DILATION, MODULAR_FORMS_CHARACTER_MONO (and     *)
(*     with CUSP): if m > 0 is a multiple of n d and c' agrees with c on the *)
(*     numbers coprime to m, then f(d z) is a form of level m with character *)
(*     c'; for d = 1 this is the inclusion of the forms of level n.          *)
(*   DIAMOND_OPERATOR_MODULAR_FORMS_CHARACTER: the diamond operators map the *)
(*     forms with character c to themselves.                                 *)
(*   MODULAR_FORMS_CHARACTER_STURM, MODULAR_FORMS_CHARACTER_STURM_EQ: a form *)
(*     with character is determined by its coefficients of index m with      *)
(*     12 m <= k [SL_2(Z) : Gamma_0(n)].                                     *)
(*   MODULAR_FORMS_CHARACTER_CNJ (and with CUSP): the function               *)
(*     \z. cnj(f(--cnj z)), the form with the conjugates of the              *)
(*     q-coefficients of f as coefficients (Modular/modular_forms.ml), has   *)
(*     the character \m. cnj(c m) if f has the character c (for all n and    *)
(*     c).                                                                   *)
(*   SUBMODULE_MODULAR_FORMS_CHARACTER,                                      *)
(*   MODULE_ISOMORPHISM_MODULAR_FORMS_CHARACTER_SUM: the restrictions to the *)
(*     upper half-plane of the forms with character c are a submodule of     *)
(*     modular_forms_module k (congruence_subgroup_1 n), and for n > 0 this  *)
(*     module is the direct sum of these submodules over the Dirichlet       *)
(*     characters mod n, as an isomorphism from sum_module.                  *)
(*                                                                           *)
(* Further facts on the forms on Gamma_1(n) and on characters:               *)
(*   MODULAR_SLASH_CONGRUENCE_SUBGROUP_0_EQ: on a function that is invariant *)
(*     under Gamma_1(n) the slash by an element of Gamma_0(n) depends only   *)
(*     on the lower right entry mod n.                                       *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CHARACTER_INDUCT: a property of the *)
(*     forms on Gamma_1(n), n > 0, holds for all of them if it holds for the *)
(*     sums of forms with characters and is not changed by a change of the   *)
(*     function off the upper half-plane.                                    *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CONST: a constant function is a     *)
(*     form on Gamma_1(n), n > 0, iff the weight is 0 or the constant is 0.  *)
(*   DIAMOND_OPERATOR_MULTIPLE: the operator <d> of level n e, for d coprime *)
(*     to n e, agrees with that of level n on functions invariant under      *)
(*     Gamma_1(n).                                                           *)
(*   DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER,                               *)
(*   DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER_CUSP_FORMS: a form (a cusp     *)
(*     form) on Gamma_1(n), not 0, that is an eigenfunction of all <d> with  *)
(*     d coprime to n has a Dirichlet character mod n.                       *)
(*   DIAMOND_OPERATOR_RESTRICTION, MODULE_HOMOMORPHISM_DIAMOND_OPERATOR,     *)
(*   MODULE_HOMOMORPHISM_DIAMOND_OPERATOR_CUSP_FORMS,                        *)
(*   SUBMODULE_CUSP_FORMS_CHARACTER: the diamond operators do not see a      *)
(*     change of the function off the upper half-plane, they are             *)
(*     endomorphisms of the modules of forms and of cusp forms on            *)
(*     Gamma_1(n), and the cusp forms with character c are a submodule.      *)
(*   DIRICHLET_CHARACTER_INT_INVERSE,                                        *)
(*   DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM,                             *)
(*   DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL,                                 *)
(*   DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ: characters at the residues of   *)
(*     integers, with c(num_of_int(x rem &n)) for the value at x:            *)
(*     c(a) = cnj(c(d)) for a d == 1 (mod n); for m dividing n, a character  *)
(*     c' mod m that agrees with c on the numbers coprime to n takes at      *)
(*     x rem m the value of c at x rem n, for x coprime to n; the value is   *)
(*     multiplicative in x, and of absolute value 1 for x coprime to n.      *)
(*   MODULAR_FORMS_CHARACTER_FROM_SLASH, CUSP_FORMS_CHARACTER_FROM_SLASH: a  *)
(*     form (a cusp form) for some set of matrices is a form of level n with *)
(*     character c as soon as it transforms under Gamma_0(n) with the values *)
(*     of c.                                                                 *)
(*   MODULAR_FORMS_CHARACTER_SLASH_INDUCED: for m dividing n and a character *)
(*     c' mod m that agrees with c on the numbers coprime to n (c' induces   *)
(*     c), a form of level n with character c transforms under h in          *)
(*     Gamma_0(n) with the value of c' at h$2$2 mod m.                       *)
(*   MODULAR_FORMS_CHARACTER_INDUCED, CUSP_FORMS_CHARACTER_INDUCED: if g     *)
(*     transforms under every h in Gamma_0(m) with c d for all d coprime to  *)
(*     n and congruent to h$2$2 mod m, then g is a form of level m with      *)
(*     character c' for the c' mod m inducing c, and g vanishes if there is  *)
(*     none.                                                                 *)
(*   MODULAR_FORMS_CHARACTER_PROJECTION_INDUCED,                             *)
(*   CUSP_FORMS_CHARACTER_PROJECTION_INDUCED: for m dividing n the average   *)
(*     (1 / phi(n)) sum_d cnj(c(d)) <d> g over the d < n coprime to n, with  *)
(*     the diamond operators of level m, maps the forms g for Gamma_1(m) to  *)
(*     forms of level m with the character c' mod m inducing c, and to 0 if  *)
(*     there is none.                                                        *)
(*   QCOEFFICIENT_VSUM_DILATION_EQ_0: a finite sum of functions v p (p z),   *)
(*     with p > 0 dividing n and v p a form on Gamma_1(n DIV p), has the     *)
(*     q-coefficient 0 at the indices that none of the p divides.            *)
(*   MODULAR_FORMS_CHARACTER_INDEPENDENT_GEN,                                *)
(*   MODULAR_FORMS_CHARACTER_UNIQUE:                                         *)
(*     forms of one level with pairwise different characters are linearly    *)
(*     independent (for an indexed family), and the character of a form that *)
(*     is not 0 is unique.                                                   *)
(*   CUSP_FORMS_TRACE_CONGRUENCE_SUBGROUP_1_COPRIME,                         *)
(*   CUSP_FORMS_TRACE_DILATION_CONGRUENCE_SUBGROUP_1: traces between levels  *)
(*     of Gamma_1. For coprime p and q and a finite set r of representatives *)
(*     of the cosets of Gamma_1(b q p) in Gamma_1(b q), the sum over x in r  *)
(*     of the slashes by x maps the cusp forms of level b p to cusp forms of *)
(*     level b, and it maps f(q z), f of level b p, to g(q z) with g the sum *)
(*     of the slashes of f by the conjugates of the x by the diagonal matrix *)
(*     with the entries q and 1.                                             *)
(*   MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_1_GCD,                      *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_INTER,                              *)
(*   CUSP_FORMS_CONGRUENCE_SUBGROUP_1_INTER: a function that is invariant    *)
(*     under Gamma_1(m) and Gamma_1(n) is invariant under Gamma_1(gcd(m,n)), *)
(*     so the forms of level m that are also forms of level n are the forms  *)
(*     of level gcd(m,n).                                                    *)
(*   MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_0_4,                        *)
(*   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_4,                                  *)
(*   CUSP_FORMS_CONGRUENCE_SUBGROUP_0_4: a function with the period 1 that   *)
(*     is invariant under the slash by the matrix with the rows (1,0), (4,1) *)
(*     and by -I is invariant under Gamma_0(4); a holomorphic invariant      *)
(*     function is a form (a cusp form) for Gamma_0(4) iff it and its        *)
(*     slashes by sl2_s and by the matrix with the rows (1,0), (2,1) are     *)
(*     bounded (tend to 0) at +i oo.                                         *)
(*   VSUM_REDUCED_RESIDUES_INVERSES, DIRICHLET_CHARACTER_SUMS_EQ_0_IMP_EQ:   *)
(*     the sum over the residues u coprime to n of f(u) is the sum of g(v)   *)
(*     if f(u) = g(v) whenever u v == e (mod n), for e coprime to n; and if  *)
(*     the sums of c(u) x(u) over the residues coprime to r vanish for all   *)
(*     characters c mod r other than the principal one, then x is constant   *)
(*     on the residues coprime to r.                                         *)
(*   MODULAR_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1: a function that          *)
(*     transforms under Gamma_0(n) with a Dirichlet character mod n is       *)
(*     invariant under Gamma_1(n).                                           *)
(*                                                                           *)
(* Method. The diamond operator is defined with a choice of the matrix. On   *)
(* functions invariant under Gamma_1(n) the choice does not matter: two      *)
(* matrices of Gamma_0(n) with the same lower right entry mod n differ by    *)
(* an element of Gamma_1(n) on the left                                      *)
(* (CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1). The statements      *)
(* about forms are instances of the general slash                            *)
(* MODULAR_SLASH_MODULAR_FORMS of Modular/subgroup_forms.ml, with the        *)
(* relations of Modular/congruence.ml:                                       *)
(* Gamma_0(n) normalizes Gamma_1(n), and a g = g' a for the matrix           *)
(* a = ring_mat2 (&d) (&0) (&0) (&1), g in Gamma_0(n d) and some g' in       *)
(* Gamma_0(n) with the same diagonal. The decomposition by characters is     *)
(* the Fourier decomposition for the action of the units mod n through the   *)
(* diamond operators, with the two orthogonality relations of                *)
(* 100/dirichlet.ml (DIRICHLET_CHARACTER_ORTHOGONALITY is the one for sums   *)
(* over the residues coprime to n). The Sturm bound with character is that   *)
(* of Gamma_0(n) for the power of f with exponent phi(n). For the function   *)
(* with the conjugate coefficients, the slash by the matrix with the rows    *)
(* (a,b), (c,d) corresponds to the slash of f by the matrix with the rows    *)
(* (a,-b), (-c,d) (MODULAR_SLASH_CNJ of Modular/modular_forms.ml).           *)
(* ========================================================================= *)

needs "Modular/subgroup_forms.ml";;
needs "Modular/congruence.ml";;
needs "100/dirichlet.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The diamond operator <d> of level n and weight k: the slash by a matrix   *)
(* of Gamma_0(n) with the lower right entry congruent to d mod n, and the    *)
(* zero operator if d is not coprime to n.                                   *)
(* ------------------------------------------------------------------------- *)

let diamond_operator = new_definition
 `diamond_operator n (k:int) d (f:complex->complex) =
        if coprime(d,n)
        then modular_slash k
               (@g. g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n)) f
        else (\z. Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* Forms of weight k and level n with the character c: the forms f for       *)
(* Gamma_1(n) with f | g = c(d) f for g in Gamma_0(n) with the lower right   *)
(* entry d. Here c is a function on the natural numbers, in the theorems a   *)
(* Dirichlet character mod n (dirichlet_character n c of 100/dirichlet.ml).  *)
(* ------------------------------------------------------------------------- *)

let modular_forms_character = new_definition
 `modular_forms_character (k:int) n (c:num->complex) =
        {f | f IN modular_forms k (congruence_subgroup_1 n) /\
             !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                   ==> modular_slash k g f z =
                       c(num_of_int(g$2$2 rem &n)) * f z}`;;

let cusp_forms_character = new_definition
 `cusp_forms_character (k:int) n (c:num->complex) =
        {f | f IN cusp_forms k (congruence_subgroup_1 n) /\
             !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                   ==> modular_slash k g f z =
                       c(num_of_int(g$2$2 rem &n)) * f z}`;;

(* ------------------------------------------------------------------------- *)
(* Inclusions of the spaces of forms on the three families: for one level,   *)
(* for a multiple of the level, and level one.                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!k n. modular_forms k (congruence_subgroup_0 n) SUBSET
         modular_forms k (congruence_subgroup_1 n) /\
         modular_forms k (congruence_subgroup_1 n) SUBSET
         modular_forms k (principal_congruence_subgroup n)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORMS_MONO THEN
  REWRITE_TAC[CONGRUENCE_SUBGROUPS_SUBSET]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!k n. cusp_forms k (congruence_subgroup_0 n) SUBSET
         cusp_forms k (congruence_subgroup_1 n) /\
         cusp_forms k (congruence_subgroup_1 n) SUBSET
         cusp_forms k (principal_congruence_subgroup n)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC CUSP_FORMS_MONO THEN
  REWRITE_TAC[CONGRUENCE_SUBGROUPS_SUBSET]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_MONO = prove
 (`!k m n. n divides m
           ==> modular_forms k (congruence_subgroup_0 n) SUBSET
               modular_forms k (congruence_subgroup_0 m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_MONO THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_MONO = prove
 (`!k m n. n divides m
           ==> modular_forms k (congruence_subgroup_1 n) SUBSET
               modular_forms k (congruence_subgroup_1 m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_MONO THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_SUBSET]);;

let MODULAR_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_MONO = prove
 (`!k m n. n divides m
           ==> modular_forms k (principal_congruence_subgroup n) SUBSET
               modular_forms k (principal_congruence_subgroup m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_MONO THEN
  ASM_REWRITE_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP_SUBSET]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_MONO = prove
 (`!k m n. n divides m
           ==> cusp_forms k (congruence_subgroup_0 n) SUBSET
               cusp_forms k (congruence_subgroup_0 m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_MONO THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO = prove
 (`!k m n. n divides m
           ==> cusp_forms k (congruence_subgroup_1 n) SUBSET
               cusp_forms k (congruence_subgroup_1 m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_MONO THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_SUBSET]);;

let CUSP_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_MONO = prove
 (`!k m n. n divides m
           ==> cusp_forms k (principal_congruence_subgroup n) SUBSET
               cusp_forms k (principal_congruence_subgroup m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_MONO THEN
  ASM_REWRITE_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP_SUBSET]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE = prove
 (`!k. modular_forms k (congruence_subgroup_0 1) =
       modular_forms k (group_carrier modular_group) /\
       modular_forms k (congruence_subgroup_1 1) =
       modular_forms k (group_carrier modular_group) /\
       modular_forms k (principal_congruence_subgroup 1) =
       modular_forms k (group_carrier modular_group)`,
  REWRITE_TAC[CONGRUENCE_SUBGROUPS_LEVEL_ONE]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE = prove
 (`!k. cusp_forms k (congruence_subgroup_0 1) =
       cusp_forms k (group_carrier modular_group) /\
       cusp_forms k (congruence_subgroup_1 1) =
       cusp_forms k (group_carrier modular_group) /\
       cusp_forms k (principal_congruence_subgroup 1) =
       cusp_forms k (group_carrier modular_group)`,
  REWRITE_TAC[CONGRUENCE_SUBGROUPS_LEVEL_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Widths of the cusps, for n > 0 and g in the modular group with the entry  *)
(* c at (2,1): n for Gamma(n), n / gcd(n,c^2) for Gamma_0(n) and             *)
(* n / gcd(n,c) for Gamma_1(n) (this is modular_cusp_width, defined by       *)
(* g T^h g^-1 in G; at the irregular cusp of Gamma_1(4) it is twice the      *)
(* geometric width). In particular the width is 1 at the identity and n at   *)
(* sl2_s for Gamma_0(n) and Gamma_1(n).                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_CUSP_WIDTH_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n g. ~(n = 0) /\ g IN group_carrier modular_group
         ==> modular_cusp_width (principal_congruence_subgroup n) g = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`principal_congruence_subgroup n`; `g:int^2^2`]
    MODULAR_CUSP_WIDTH_DIVIDES_NUM) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP;
               FINITE_GROUP_COSETS_PRINCIPAL_CONGRUENCE_SUBGROUP;
               PRINCIPAL_CONGRUENCE_SUBGROUP_CONJUGATION_TRANSLATION;
               GSYM num_divides] THEN
  REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN MESON_TAC[DIVIDES_REFL]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_0_DIV = prove
 (`!n g. ~(n = 0) /\ g IN group_carrier modular_group
         ==> &(modular_cusp_width (congruence_subgroup_0 n) g) =
             &n div gcd(&n,g$2$1 pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`congruence_subgroup_0 n`; `g:int^2^2`]
    MODULAR_CUSP_WIDTH_DIVIDES) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
               CONGRUENCE_SUBGROUP_0_CUSP_WIDTH] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(MESON[INT_DIVIDES_ANTISYM_POS]
   `&0 <= x /\ &0 <= y /\ x divides y /\ y divides x ==> x:int = y`) THEN
  SIMP_TAC[INT_POS; INT_LE_DIV; INT_GCD_POS] THEN
  ASM_MESON_TAC[INT_DIVIDES_REFL]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_1_DIV = prove
 (`!n g. ~(n = 0) /\ g IN group_carrier modular_group
         ==> &(modular_cusp_width (congruence_subgroup_1 n) g) =
             &n div gcd(&n,g$2$1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 n`; `g:int^2^2`]
    MODULAR_CUSP_WIDTH_DIVIDES) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CONGRUENCE_SUBGROUP_1_CUSP_WIDTH] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(MESON[INT_DIVIDES_ANTISYM_POS]
   `&0 <= x /\ &0 <= y /\ x divides y /\ y divides x ==> x:int = y`) THEN
  SIMP_TAC[INT_POS; INT_LE_DIV; INT_GCD_POS] THEN
  ASM_MESON_TAC[INT_DIVIDES_REFL]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_0 = prove
 (`!n g. ~(n = 0) /\ g IN group_carrier modular_group
         ==> &(modular_cusp_width (congruence_subgroup_0 n) g) *
             gcd(&n,g$2$1 pow 2) = &n`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_0_DIV] THEN
  REWRITE_TAC[INT_MUL_DIV_EQ; INT_GCD_DIVIDES]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_1 = prove
 (`!n g. ~(n = 0) /\ g IN group_carrier modular_group
         ==> &(modular_cusp_width (congruence_subgroup_1 n) g) *
             gcd(&n,g$2$1) = &n`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_1_DIV] THEN
  REWRITE_TAC[INT_MUL_DIV_EQ; INT_GCD_DIVIDES]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_0_ID = prove
 (`!n. ~(n = 0)
       ==> modular_cusp_width (congruence_subgroup_0 n)
                              (group_id modular_group) = 1`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_ID_EQ_1; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
           FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
           SL2_T_IN_CONGRUENCE_SUBGROUP_0]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_1_ID = prove
 (`!n. ~(n = 0)
       ==> modular_cusp_width (congruence_subgroup_1 n)
                              (group_id modular_group) = 1`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_ID_EQ_1; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
           FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
           SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_0_S = prove
 (`!n. ~(n = 0) ==> modular_cusp_width (congruence_subgroup_0 n) sl2_s = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `sl2_s`]
    MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_0) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
  REWRITE_TAC[sl2_s; RING_MAT2_COMPONENT; INT_POW_ONE; INT_GCD_1] THEN
  REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ]);;

let MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_1_S = prove
 (`!n. ~(n = 0) ==> modular_cusp_width (congruence_subgroup_1 n) sl2_s = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `sl2_s`]
    MODULAR_CUSP_WIDTH_CONGRUENCE_SUBGROUP_1) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
  REWRITE_TAC[sl2_s; RING_MAT2_COMPONENT; INT_GCD_1] THEN
  REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Expansions at +i oo: in nome (&1) for Gamma_0(n) and Gamma_1(n), which    *)
(* contain sl2_t, and in nome (&n) for Gamma(n), n > 0, also at the other    *)
(* cusps.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES = prove
 (`!k n f.
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> !z. z IN upper_halfplane
                ==> ((\m. qcoefficient (&1) f m * nome (&1) z pow m) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_QSERIES = prove
 (`!k n f.
        f IN modular_forms k (congruence_subgroup_0 n)
        ==> !z. z IN upper_halfplane
                ==> ((\m. qcoefficient (&1) f m * nome (&1) z pow m) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_0 n`] THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_0]);;

let MODULAR_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_QSERIES_CUSP = prove
 (`!k n f g.
        ~(n = 0) /\ f IN modular_forms k (principal_congruence_subgroup n) /\
        g IN group_carrier modular_group
        ==> !z. z IN upper_halfplane
                ==> ((\m. qcoefficient (&n) (modular_slash k g f) m *
                          nome (&n) z pow m)
                     sums modular_slash k g f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:int`; `principal_congruence_subgroup n`;
                 `f:complex->complex`; `g:int^2^2`]
    MODULAR_FORMS_QSERIES_CUSP) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP;
               FINITE_GROUP_COSETS_PRINCIPAL_CONGRUENCE_SUBGROUP;
               MODULAR_CUSP_WIDTH_PRINCIPAL_CONGRUENCE_SUBGROUP]);;

let MODULAR_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_QSERIES = prove
 (`!k n f.
        ~(n = 0) /\ f IN modular_forms k (principal_congruence_subgroup n)
        ==> !z. z IN upper_halfplane
                ==> ((\m. qcoefficient (&n) f m * nome (&n) z pow m) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:int`; `n:num`; `f:complex->complex`;
                 `group_id modular_group`]
    MODULAR_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_QSERIES_CUSP) THEN
  ASM_REWRITE_TAC[GROUP_ID; MODULAR_GROUP_ID; MODULAR_SLASH_ID]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound and the bound for the dimension, for Gamma_0(n) and       *)
(* Gamma_1(n), n > 0, in terms of the index of Gamma_0(n) (the index of      *)
(* Gamma_1(n) is phi(n) times as large), and for a prime level p, where the  *)
(* index of Gamma_0(p) is p + 1.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM = prove
 (`!k n f.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_0 n) /\
        (!m. &12 * &m <=
             k * &(CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             ==> qcoefficient (&1) f m = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_STURM THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_0 n`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
               SL2_T_IN_CONGRUENCE_SUBGROUP_0]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM_EQ = prove
 (`!k n f f'.
        ~(n = 0) /\
        f IN modular_forms k (congruence_subgroup_0 n) /\
        f' IN modular_forms k (congruence_subgroup_0 n) /\
        (!m. &12 * &m <=
             k * &(CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             ==> qcoefficient (&1) f m = qcoefficient (&1) f' m)
        ==> !z. z IN upper_halfplane ==> f z = f' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_STURM_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_0 n`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
               SL2_T_IN_CONGRUENCE_SUBGROUP_0]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_STURM = prove
 (`!k n f.
        ~(n = 0) /\ f IN modular_forms k (congruence_subgroup_1 n) /\
        (!m. &12 * &m <=
             k * &(phi n *
                   CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             ==> qcoefficient (&1) f m = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_STURM THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1;
               CARD_GROUP_COSETS_CONGRUENCE_SUBGROUP_1]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_STURM_EQ = prove
 (`!k n f f'.
        ~(n = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        f' IN modular_forms k (congruence_subgroup_1 n) /\
        (!m. &12 * &m <=
             k * &(phi n *
                   CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             ==> qcoefficient (&1) f m = qcoefficient (&1) f' m)
        ==> !z. z IN upper_halfplane ==> f z = f' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_STURM_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1;
               CARD_GROUP_COSETS_CONGRUENCE_SUBGROUP_1]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM_PRIME = prove
 (`!k p f.
        prime p /\ f IN modular_forms k (congruence_subgroup_0 p) /\
        (!m. &12 * &m <= k * &(p + 1) ==> qcoefficient (&1) f m = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `p:num`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INDEX_MODULAR_CONGRUENCE_SUBGROUP_0_PRIME) THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM_EQ_PRIME = prove
 (`!k p f f'.
        prime p /\
        f IN modular_forms k (congruence_subgroup_0 p) /\
        f' IN modular_forms k (congruence_subgroup_0 p) /\
        (!m. &12 * &m <= k * &(p + 1)
             ==> qcoefficient (&1) f m = qcoefficient (&1) f' m)
        ==> !z. z IN upper_halfplane ==> f z = f' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `p:num`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INDEX_MODULAR_CONGRUENCE_SUBGROUP_0_PRIME) THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

let MODULAR_FORMS_MODULE_CONGRUENCE_SUBGROUP_0_FINITE_DIMENSION = prove
 (`!k n. ~(n = 0)
         ==> finite_free_module complex_ring
               (modular_forms_module (&k) (congruence_subgroup_0 n)) /\
             module_dimension complex_ring
               (modular_forms_module (&k) (congruence_subgroup_0 n)) <=
             (k * CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             DIV 12 + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_MODULE_FINITE_DIMENSION THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0]);;

let MODULAR_FORMS_MODULE_CONGRUENCE_SUBGROUP_1_FINITE_DIMENSION = prove
 (`!k n. ~(n = 0)
         ==> finite_free_module complex_ring
               (modular_forms_module (&k) (congruence_subgroup_1 n)) /\
             module_dimension complex_ring
               (modular_forms_module (&k) (congruence_subgroup_1 n)) <=
             (k * phi n *
              CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             DIV 12 + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num`; `congruence_subgroup_1 n`]
    MODULAR_FORMS_MODULE_FINITE_DIMENSION) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               CARD_GROUP_COSETS_CONGRUENCE_SUBGROUP_1]);;

let MODULAR_FORMS_MODULE_CONGRUENCE_SUBGROUP_0_FINITE_DIMENSION_PRIME = prove
 (`!k p. prime p
         ==> finite_free_module complex_ring
               (modular_forms_module (&k) (congruence_subgroup_0 p)) /\
             module_dimension complex_ring
               (modular_forms_module (&k) (congruence_subgroup_0 p)) <=
             (k * (p + 1)) DIV 12 + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num`; `p:num`]
    MODULAR_FORMS_MODULE_CONGRUENCE_SUBGROUP_0_FINITE_DIMENSION) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INDEX_MODULAR_CONGRUENCE_SUBGROUP_0_PRIME) THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The cusps of Gamma_0(p) for a prime p are those of the identity and of    *)
(* sl2_s: an element g of the modular group is in Gamma_0(p) if p divides    *)
(* its entry at (2,1), and is x sl2_s T^j with x in Gamma_0(p) otherwise.    *)
(* So the conditions at the cusps for a form on Gamma_0(p) are conditions    *)
(* on f and on its slash by sl2_s. In general, for n > 0, they are           *)
(* conditions on the slashes by a set of representatives of the cusps,       *)
(* whose number is the sum of the phi(gcd(d,n DIV d)) over the divisors d    *)
(* of n.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_PRIME = prove
 (`!k p f.
        prime p
        ==> (f IN modular_forms k (congruence_subgroup_0 p) <=>
             f holomorphic_on upper_halfplane /\
             (!g z. g IN congruence_subgroup_0 p /\ z IN upper_halfplane
                    ==> modular_slash k g f z = f z) /\
             (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity) /\
             (?B. eventually (\z. norm(modular_slash k sl2_s f z) <= B)
                             at_im_posinfinity))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_0 p`; `{group_id modular_group,sl2_s}`;
    `f:complex->complex`] MODULAR_FORMS_CUSP_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GROUP_ID;
                MODULAR_GROUP_GENERATORS; IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_PRIME_CUSPS THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; MODULAR_GROUP_ID;
                MODULAR_SLASH_ID]]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_PRIME = prove
 (`!k p f.
        prime p
        ==> (f IN cusp_forms k (congruence_subgroup_0 p) <=>
             f holomorphic_on upper_halfplane /\
             (!g z. g IN congruence_subgroup_0 p /\ z IN upper_halfplane
                    ==> modular_slash k g f z = f z) /\
             (f --> Cx(&0)) at_im_posinfinity /\
             (modular_slash k sl2_s f --> Cx(&0)) at_im_posinfinity)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_0 p`; `{group_id modular_group,sl2_s}`;
    `f:complex->complex`] CUSP_FORMS_CUSP_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GROUP_ID;
                MODULAR_GROUP_GENERATORS; IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONGRUENCE_SUBGROUP_0_PRIME_CUSPS THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; MODULAR_GROUP_ID;
                MODULAR_SLASH_ID]]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_CUSPS = prove
 (`!n. ~(n = 0)
       ==> ?s. s SUBSET group_carrier modular_group /\
               s HAS_SIZE nsum {d | d divides n} (\d. phi(gcd(d,n DIV d))) /\
               (!k f. f IN modular_forms k (congruence_subgroup_0 n) <=>
                      f holomorphic_on upper_halfplane /\
                      (!g z. g IN congruence_subgroup_0 n /\
                             z IN upper_halfplane
                             ==> modular_slash k g f z = f z) /\
                      (!x. x IN s
                           ==> ?B. eventually
                                    (\z. norm(modular_slash k x f z) <= B)
                                    at_im_posinfinity)) /\
               (!k f. f IN cusp_forms k (congruence_subgroup_0 n) <=>
                      f holomorphic_on upper_halfplane /\
                      (!g z. g IN congruence_subgroup_0 n /\
                             z IN upper_halfplane
                             ==> modular_slash k g f z = f z) /\
                      (!x. x IN s
                           ==> (modular_slash k x f --> Cx(&0))
                               at_im_posinfinity))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP CONGRUENCE_SUBGROUP_0_CUSP_REPRESENTATIVES) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:int^2^2->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> ?g' x h.
                g' IN congruence_subgroup_0 n /\ x IN s /\
                h IN group_carrier modular_group /\ h$2$1 = &0 /\
                g = group_mul modular_group g'
                      (group_mul modular_group x h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM; IN_CONGRUENCE_SUBGROUP_0;
                    INT_DIVIDES_ZERO] THEN
    MESON_TAC[];
    CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_CUSP_REPRESENTATIVES;
      MATCH_MP_TAC CUSP_FORMS_CUSP_REPRESENTATIVES] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]]);;

(* ------------------------------------------------------------------------- *)
(* The maps f(z) |-> f(d z), d > 0: the slash by ring_mat2 (&d) (&0) (&0)    *)
(* (&1) in any weight. They map forms of level n to forms of level n d, for  *)
(* each of the three families.                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_DILATION = prove
 (`!k n d f.
        ~(d = 0) /\ f IN modular_forms k (congruence_subgroup_0 n)
        ==> (\z. f(Cx(&d) * z)) IN
            modular_forms k (congruence_subgroup_0 (n * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_0 n`; `congruence_subgroup_0 (n * d)`;
    `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_MODULAR_FORMS) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ] THEN
  MESON_TAC[CONGRUENCE_SUBGROUP_0_DILATION]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DILATION = prove
 (`!k n d f.
        ~(d = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> (\z. f(Cx(&d) * z)) IN
            modular_forms k (congruence_subgroup_1 (n * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `congruence_subgroup_1 (n * d)`;
    `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_MODULAR_FORMS) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ] THEN
  MESON_TAC[CONGRUENCE_SUBGROUP_1_DILATION]);;

let MODULAR_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_DILATION = prove
 (`!k n d f.
        ~(d = 0) /\ f IN modular_forms k (principal_congruence_subgroup n)
        ==> (\z. f(Cx(&d) * z)) IN
            modular_forms k (principal_congruence_subgroup (n * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `principal_congruence_subgroup n`;
    `principal_congruence_subgroup (n * d)`;
    `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_MODULAR_FORMS) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
           SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ] THEN
  MESON_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP_DILATION]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_DILATION = prove
 (`!k n d f.
        ~(d = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n)
        ==> (\z. f(Cx(&d) * z)) IN
            cusp_forms k (congruence_subgroup_0 (n * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_0 n`; `congruence_subgroup_0 (n * d)`;
    `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ] THEN
  MESON_TAC[CONGRUENCE_SUBGROUP_0_DILATION]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION = prove
 (`!k n d f.
        ~(d = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> (\z. f(Cx(&d) * z)) IN
            cusp_forms k (congruence_subgroup_1 (n * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `congruence_subgroup_1 (n * d)`;
    `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ] THEN
  MESON_TAC[CONGRUENCE_SUBGROUP_1_DILATION]);;

let CUSP_FORMS_PRINCIPAL_CONGRUENCE_SUBGROUP_DILATION = prove
 (`!k n d f.
        ~(d = 0) /\ f IN cusp_forms k (principal_congruence_subgroup n)
        ==> (\z. f(Cx(&d) * z)) IN
            cusp_forms k (principal_congruence_subgroup (n * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `principal_congruence_subgroup n`;
    `principal_congruence_subgroup (n * d)`;
    `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `f:complex->complex`]
   MODULAR_SLASH_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
           SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ] THEN
  MESON_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP_DILATION]);;

(* ------------------------------------------------------------------------- *)
(* The slash of f(d z) by an element g of Gamma_0(n d) is the slash of f by  *)
(* an element g' of Gamma_0(n) with the same diagonal entries, taken at      *)
(* d z; g' does not depend on the weight and on f.                           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_DILATION_CONGRUENCE_SUBGROUP_0 = prove
 (`!n d g.
        ~(d = 0) /\ g IN congruence_subgroup_0 (n * d)
        ==> ?g'. g' IN congruence_subgroup_0 n /\
                 g'$1$1 = g$1$1 /\ g'$2$2 = g$2$2 /\
                 !k f z. z IN upper_halfplane
                         ==> modular_slash k g (\z. f(Cx(&d) * z)) z =
                             modular_slash k g' f (Cx(&d) * z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP CONGRUENCE_SUBGROUP_0_DILATION) THEN
  EXISTS_TAC `g':int^2^2` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (g:int^2^2) = &1 /\
    ring_matrix_det integer_ring (g':int^2^2) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`; `g:int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  MP_TAC(ISPECL
   [`k:int`; `g':int^2^2`; `ring_mat2 (&d) (&0) (&0) (&1):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2;
                  INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators. For d coprime to n the operator is the slash by    *)
(* one matrix g of Gamma_0(n) with g$2$2 == d (mod n), the same for all      *)
(* weights and functions; on a function invariant under Gamma_1(n) every     *)
(* such matrix gives the same result on the upper half-plane, since two of   *)
(* them differ by an element of Gamma_1(n) on the left.                      *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR = prove
 (`!n d. coprime(d,n)
         ==> ?g. g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n) /\
                 !k f. diamond_operator n k d f = modular_slash k g f`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `@g. g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n)` THEN
  ASM_REWRITE_TAC[diamond_operator] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(SPECL [`n:num`; `&d:int`] CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_CONG_REFL]);;

let DIAMOND_OPERATOR_NOT_COPRIME = prove
 (`!n k d f. ~coprime(d,n) ==> diamond_operator n k d f = \z. Cx(&0)`,
  SIMP_TAC[diamond_operator]);;

let DIAMOND_OPERATOR_MODULAR_SLASH = prove
 (`!n k d f g z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n) /\
        z IN upper_halfplane
        ==> diamond_operator n k d f z = modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d:num,n)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `g:int^2^2`] CONGRUENCE_SUBGROUP_0_COPRIME) THEN
    ASM_REWRITE_TAC[num_coprime] THEN
    UNDISCH_TAC `((g:int^2^2)$2$2 == &d) (mod &n)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  SUBGOAL_THEN
   `g IN group_carrier modular_group /\ h IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GSYM group_div;
               CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1] THEN
  MAP_EVERY UNDISCH_TAC
   [`((h:int^2^2)$2$2 == &d) (mod &n)`;
    `((g:int^2^2)$2$2 == &d) (mod &n)`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The operators are linear, respect equality on the upper half-plane and    *)
(* depend on d only mod n.                                                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_0 = prove
 (`!n k d. diamond_operator n k d (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[diamond_operator; MODULAR_SLASH_0; COND_ID]);;

let DIAMOND_OPERATOR_ADD = prove
 (`!n k d f1 f2.
        diamond_operator n k d (\z. f1 z + f2 z) =
        \z. diamond_operator n k d f1 z + diamond_operator n k d f2 z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_operator] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_ADD; COMPLEX_ADD_LID]);;

let DIAMOND_OPERATOR_SUB = prove
 (`!n k d f1 f2.
        diamond_operator n k d (\z. f1 z - f2 z) =
        \z. diamond_operator n k d f1 z - diamond_operator n k d f2 z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_operator] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_SUB; COMPLEX_SUB_REFL]);;

let DIAMOND_OPERATOR_CMUL = prove
 (`!n k d c f.
        diamond_operator n k d (\z. c * f z) =
        \z. c * diamond_operator n k d f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_operator] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL; COMPLEX_MUL_RZERO]);;

let DIAMOND_OPERATOR_NEG = prove
 (`!n k d f.
        diamond_operator n k d (\z. --(f z)) =
        \z. --(diamond_operator n k d f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_operator] THEN COND_CASES_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_NEGATION; COMPLEX_NEG_0]);;

let DIAMOND_OPERATOR_VSUM = prove
 (`!n k d (f:A->complex->complex) s.
        FINITE s
        ==> diamond_operator n k d (\z. vsum s (\i. f i z)) =
            \z. vsum s (\i. diamond_operator n k d (f i) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_operator] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[MODULAR_SLASH_VSUM; GSYM COMPLEX_VEC_0; VSUM_0]);;

let DIAMOND_OPERATOR_EQ = prove
 (`!n k d f f' z.
        (!w. w IN upper_halfplane ==> f' w = f w) /\ z IN upper_halfplane
        ==> diamond_operator n k d f' z = diamond_operator n k d f z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_SLASH_EQ THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]);;

let DIAMOND_OPERATOR_CONG = prove
 (`!n k d e f.
        (d == e) (mod n)
        ==> diamond_operator n k d f = diamond_operator n k e f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_operator] THEN
  SUBGOAL_THEN
   `(coprime(d:num,n) <=> coprime(e,n)) /\
    (!x:int. (x == &d) (mod &n) <=> (x == &e) (mod &n))`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    POP_ASSUM MP_TAC THEN REWRITE_TAC[num_congruent] THEN
    CONV_TAC INTEGER_RULE]);;

let DIAMOND_OPERATOR_MOD = prove
 (`!n k d f. diamond_operator n k (d MOD n) f = diamond_operator n k d f`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_CONG THEN
  REWRITE_TAC[CONG_LMOD; CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* They map holomorphic functions to holomorphic functions, functions        *)
(* invariant under Gamma_1(n) to such functions, and forms and cusp forms    *)
(* on Gamma_1(n) to forms and cusp forms, since Gamma_0(n) normalizes        *)
(* Gamma_1(n).                                                               *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_DIAMOND_OPERATOR = prove
 (`!n k d f.
        f holomorphic_on upper_halfplane
        ==> diamond_operator n k d f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; HOLOMORPHIC_ON_CONST] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (g:int^2^2) = &1`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP];
    CONV_TAC INT_REDUCE_CONV]);;

let DIAMOND_OPERATOR_INVARIANT = prove
 (`!n k d f.
        (!g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
                  ==> modular_slash k g (diamond_operator n k d f) z =
                      diamond_operator n k d f z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; MODULAR_SLASH_0] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_SLASH_INVARIANT_SLASH THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ring_matrix_det integer_ring (h:int^2^2) = &1`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP];
      CONV_TAC INT_REDUCE_CONV];
    ASM_MESON_TAC[CONGRUENCE_SUBGROUP_1_NORMALIZED]]);;

let DIAMOND_OPERATOR_MODULAR_FORMS = prove
 (`!n k d f.
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> diamond_operator n k d f IN
            modular_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; MODULAR_FORMS_0] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ring_matrix_det integer_ring (h:int^2^2) = &1`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP];
      CONV_TAC INT_REDUCE_CONV];
    ASM_MESON_TAC[CONGRUENCE_SUBGROUP_1_NORMALIZED]]);;

let DIAMOND_OPERATOR_CUSP_FORMS = prove
 (`!n k d f.
        f IN cusp_forms k (congruence_subgroup_1 n)
        ==> diamond_operator n k d f IN
            cusp_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; CUSP_FORMS_0] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ring_matrix_det integer_ring (h:int^2^2) = &1`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP];
      CONV_TAC INT_REDUCE_CONV];
    ASM_MESON_TAC[CONGRUENCE_SUBGROUP_1_NORMALIZED]]);;

(* ------------------------------------------------------------------------- *)
(* The algebra of the operators on functions invariant under Gamma_1(n):     *)
(* <1> is the identity, <d> <e> = <d e>, so they commute and <d> <e> is the  *)
(* identity for d e == 1 (mod n); <d> is the multiplication by (-1)^k if     *)
(* d == -1 (mod n); and <d> is the identity on functions invariant under     *)
(* Gamma_0(n), for d coprime to n. All of this is on the upper half-plane.   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_1 = prove
 (`!n k f z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator n k 1 f z = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `1`] DIAMOND_OPERATOR) THEN
  REWRITE_TAC[COPRIME_1; GSYM IN_CONGRUENCE_SUBGROUP_1_ALT; CONJ_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let DIAMOND_OPERATOR_MUL = prove
 (`!n k d e f z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator n k d (diamond_operator n k e f) z =
            diamond_operator n k (d * e) f z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(e:num,n)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; COPRIME_LMUL;
                 DIAMOND_OPERATOR_0]] THEN
  ASM_CASES_TAC `coprime(d:num,n)` THENL
   [ALL_TAC; ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; COPRIME_LMUL]] THEN
  MP_TAC(SPECL [`n:num`; `e:num`] DIAMOND_OPERATOR) THEN
  MP_TAC(SPECL [`n:num`; `d:num`] DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `g IN group_carrier modular_group /\ h IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d * e:num`; `f:complex->complex`;
    `group_mul modular_group h g`; `z:complex`]
   DIAMOND_OPERATOR_MODULAR_SLASH) THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_SUBGROUP_MUL; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  MP_TAC(SPECL [`n:num`; `h:int^2^2`; `g:int^2^2`]
    CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MAP_EVERY UNDISCH_TAC
   [`((h:int^2^2)$2$2 == &e) (mod &n)`;
    `((g:int^2^2)$2$2 == &d) (mod &n)`] THEN
  CONV_TAC INTEGER_RULE);;

let DIAMOND_OPERATOR_COMMUTE = prove
 (`!n k d e f z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator n k d (diamond_operator n k e f) z =
            diamond_operator n k e (diamond_operator n k d f) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `e:num`; `d:num`; `f:complex->complex`;
                `z:complex`] DIAMOND_OPERATOR_MUL) THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `d:num`; `e:num`; `f:complex->complex`;
                `z:complex`] DIAMOND_OPERATOR_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[MULT_SYM]);;

let DIAMOND_OPERATOR_INVERSE = prove
 (`!n k d e f z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        (d * e == 1) (mod n) /\ z IN upper_halfplane
        ==> diamond_operator n k d (diamond_operator n k e f) z = f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIAMOND_OPERATOR_MUL] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIAMOND_OPERATOR_CONG th]) THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_1]);;

let DIAMOND_OPERATOR_NEG_1 = prove
 (`!n k d f z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        (&d:int == -- &1) (mod &n) /\ z IN upper_halfplane
        ==> diamond_operator n k d f z = complex_zpow (--Cx(&1)) k * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `d:num`; `f:complex->complex`;
    `ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`; `z:complex`]
   DIAMOND_OPERATOR_MODULAR_SLASH) THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_NEG_1; RING_MAT2_COMPONENT] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(&d:int == -- &1) (mod &n)` THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`k:int`; `&1:int`; `&0:int`; `&0:int`; `&1:int`;
                `f:complex->complex`; `z:complex`] MODULAR_SLASH_NEG) THEN
  REWRITE_TAC[INT_NEG_0; GSYM INTEGER_MATRIX_1_MAT2; MODULAR_SLASH_ID]);;

let DIAMOND_OPERATOR_PRED = prove
 (`!n k f z.
        ~(n = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator n k (n - 1) f z =
            complex_zpow (--Cx(&1)) k * f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_NEG_1 THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LE_1] THEN CONV_TAC INTEGER_RULE);;

let DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0 = prove
 (`!n k d f z.
        (!g w. g IN congruence_subgroup_0 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        coprime(d,n) /\ z IN upper_halfplane
        ==> diamond_operator n k d f z = f z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators and the maps f(z) |-> f(e z): for d coprime to      *)
(* n e, the operator <d> of level n e applied to f(e z) is (<d> f)(e z)      *)
(* with the operator of level n.                                             *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_DILATION = prove
 (`!n e k d f z.
        ~(e = 0) /\ coprime(d,n * e) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator (n * e) k d (\z. f(Cx(&e) * z)) z =
            diamond_operator n k d f (Cx(&e) * z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `e:num`; `g:int^2^2`]
    MODULAR_SLASH_DILATION_CONGRUENCE_SUBGROUP_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN
  ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE] THEN
  UNDISCH_TAC `((g:int^2^2)$2$2 == &d) (mod &(n * e))` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Residues. For n > 0 the natural number num_of_int(x rem &n) is the        *)
(* residue of the integer x mod n; for the lower right entry of a matrix of  *)
(* Gamma_0(n) it is coprime to n; and a Dirichlet character mod n takes the  *)
(* same value on it as on any natural number congruent to x.                 *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_NUM_OF_INT_REM = prove
 (`!n c x d.
        ~(n = 0) /\ dirichlet_character n c /\ (x == &d) (mod &n)
        ==> c(num_of_int(x rem &n)) = c d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
  EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[num_congruent; INT_OF_NUM_OF_INT_REM] THEN
  MP_TAC(SPECL [`x:int`; `&n:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(x:int == &d) (mod &n)` THEN
  SPEC_TAC(`x rem &n`,`r:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Forms with character: membership, the relation of the two spaces, and     *)
(* the transformation law f | g = c(d) f for g in Gamma_0(n) with            *)
(* g$2$2 == d (mod n), that is, f(g z) = c(d) (c' z + d')^k f(z) for the     *)
(* lower row (c',d') of g.                                                   *)
(* ------------------------------------------------------------------------- *)

let IN_MODULAR_FORMS_CHARACTER = prove
 (`!k n c f.
        f IN modular_forms_character k n c <=>
        f IN modular_forms k (congruence_subgroup_1 n) /\
        !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
              ==> modular_slash k g f z =
                  c(num_of_int(g$2$2 rem &n)) * f z`,
  REWRITE_TAC[modular_forms_character; IN_ELIM_THM]);;

let IN_CUSP_FORMS_CHARACTER = prove
 (`!k n c f.
        f IN cusp_forms_character k n c <=>
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
              ==> modular_slash k g f z =
                  c(num_of_int(g$2$2 rem &n)) * f z`,
  REWRITE_TAC[cusp_forms_character; IN_ELIM_THM]);;

let CUSP_FORMS_CHARACTER_ALT = prove
 (`!k n c. cusp_forms_character k n c =
           modular_forms_character k n c INTER
           cusp_forms k (congruence_subgroup_1 n)`,
  REWRITE_TAC[EXTENSION; IN_INTER; IN_MODULAR_FORMS_CHARACTER;
              IN_CUSP_FORMS_CHARACTER] THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(c ==> a) ==> (c /\ b <=> (a /\ b) /\ c)`) THEN
  REWRITE_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;

let CUSP_FORMS_CHARACTER_SUBSET_MODULAR_FORMS_CHARACTER = prove
 (`!k n c. cusp_forms_character k n c SUBSET modular_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; INTER_SUBSET]);;

let CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER = prove
 (`!k n c f.
        f IN cusp_forms_character k n c
        ==> f IN modular_forms_character k n c`,
  SIMP_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER]);;

let MODULAR_FORMS_CHARACTER_SUBSET_MODULAR_FORMS = prove
 (`!k n c. modular_forms_character k n c SUBSET
           modular_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[SUBSET; IN_MODULAR_FORMS_CHARACTER]);;

let MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS = prove
 (`!k n c f.
        f IN modular_forms_character k n c
        ==> f IN modular_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_MODULAR_FORMS_CHARACTER]);;

let CUSP_FORMS_CHARACTER_SUBSET_CUSP_FORMS = prove
 (`!k n c. cusp_forms_character k n c SUBSET
           cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[SUBSET; IN_CUSP_FORMS_CHARACTER]);;

let CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS = prove
 (`!k n c f.
        f IN cusp_forms_character k n c
        ==> f IN cusp_forms k (congruence_subgroup_1 n)`,
  SIMP_TAC[IN_CUSP_FORMS_CHARACTER]);;

let MODULAR_FORMS_CHARACTER_SLASH = prove
 (`!k n c d f g z.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n) /\
        z IN upper_halfplane
        ==> modular_slash k g f z = c d * f z`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN ASM_REWRITE_TAC[]);;

let MODULAR_FORMS_CHARACTER_FRACTIONAL_LINEAR = prove
 (`!k n c d f g z.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        g IN congruence_subgroup_0 n /\ (g$2$2 == &d) (mod &n) /\
        z IN upper_halfplane
        ==> f(fractional_linear g z) =
            c d * complex_zpow (automorphy_factor g z) k * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `d:num`; `f:complex->complex`;
    `g:int^2^2`; `z:complex`] MODULAR_FORMS_CHARACTER_SLASH) THEN
  ASM_REWRITE_TAC[modular_slash] THEN
  SUBGOAL_THEN `~(complex_zpow (automorphy_factor g z) k = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_ZPOW_EQ_0] THEN
    MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
    MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN
    ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
    CONV_TAC COMPLEX_FIELD]);;

let MODULAR_FORMS_CHARACTER_EQ_RESIDUES = prove
 (`!k n c c'.
        ~(n = 0) /\ (!d. d < n /\ coprime(d,n) ==> c d = c' d)
        ==> modular_forms_character k n c = modular_forms_character k n c'`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_MODULAR_FORMS_CHARACTER] THEN
  X_GEN_TAC `f:complex->complex` THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_RESIDUE]);;

let CUSP_FORMS_CHARACTER_EQ_RESIDUES = prove
 (`!k n c c'.
        ~(n = 0) /\ (!d. d < n /\ coprime(d,n) ==> c d = c' d)
        ==> cusp_forms_character k n c = cusp_forms_character k n c'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_CHARACTER_EQ_RESIDUES THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Forms with character in terms of the diamond operators, for a Dirichlet   *)
(* character c mod n, n > 0: the forms f on Gamma_1(n) with <d> f = c(d) f   *)
(* on the upper half-plane for all d, or for all d coprime to n.             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR_COPRIME = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c
        ==> (f IN modular_forms_character k n c <=>
             f IN modular_forms k (congruence_subgroup_1 n) /\
             !d z. coprime(d,n) /\ z IN upper_halfplane
                   ==> diamond_operator n k d f z = c d * f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  ASM_CASES_TAC `f IN modular_forms k (congruence_subgroup_1 n)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:num`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
      MATCH_MP DIAMOND_OPERATOR) THEN
    ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `g:int^2^2`] CONGRUENCE_SUBGROUP_0_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`num_of_int((g:int^2^2)$2$2 rem &n)`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN
    ASM_REWRITE_TAC[]]);;

let MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c
        ==> (f IN modular_forms_character k n c <=>
             f IN modular_forms k (congruence_subgroup_1 n) /\
             !d z. z IN upper_halfplane
                   ==> diamond_operator n k d f z = c d * f z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR_COPRIME] THEN
  AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `z:complex`] THEN STRIP_TAC THENL
   [ASM_CASES_TAC `coprime(d:num,n)` THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME] THEN
    SUBGOAL_THEN `(c:num->complex) d = Cx(&0)` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0];
      REWRITE_TAC[COMPLEX_MUL_LZERO]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CUSP_FORMS_CHARACTER_DIAMOND_OPERATOR_COPRIME = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c
        ==> (f IN cusp_forms_character k n c <=>
             f IN cusp_forms k (congruence_subgroup_1 n) /\
             !d z. coprime(d,n) /\ z IN upper_halfplane
                   ==> diamond_operator n k d f z = c d * f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR_COPRIME] THEN
  MATCH_MP_TAC(TAUT `(c ==> a) ==> ((a /\ b) /\ c <=> c /\ b)`) THEN
  REWRITE_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;

let CUSP_FORMS_CHARACTER_DIAMOND_OPERATOR = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c
        ==> (f IN cusp_forms_character k n c <=>
             f IN cusp_forms k (congruence_subgroup_1 n) /\
             !d z. z IN upper_halfplane
                   ==> diamond_operator n k d f z = c d * f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR] THEN
  MATCH_MP_TAC(TAUT `(c ==> a) ==> ((a /\ b) /\ c <=> c /\ b)`) THEN
  REWRITE_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;

let DIAMOND_OPERATOR_CHARACTER = prove
 (`!k n c d f z.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\ z IN upper_halfplane
        ==> diamond_operator n k d f z = c d * f z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR]);;

let QCOEFFICIENT_DIAMOND_OPERATOR_CHARACTER = prove
 (`!k n c d f m.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c
        ==> qcoefficient (&1) (diamond_operator n k d f) m =
            c d * qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&1) (\z. c (d:num) * (f:complex->complex) z) m` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]]);;

(* ------------------------------------------------------------------------- *)
(* The spaces of forms with character are closed under linear combinations   *)
(* and under changes off the upper half-plane; products have the sum of the  *)
(* weights and the product of the characters. Here n and c are arbitrary.    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_0 = prove
 (`!k n c. (\z. Cx(&0)) IN modular_forms_character k n c`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER; MODULAR_FORMS_0; MODULAR_SLASH_0;
              COMPLEX_MUL_RZERO]);;

let MODULAR_FORMS_CHARACTER_ADD = prove
 (`!k n c f1 f2.
        f1 IN modular_forms_character k n c /\
        f2 IN modular_forms_character k n c
        ==> (\z. f1 z + f2 z) IN modular_forms_character k n c`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORMS_ADD; MODULAR_SLASH_ADD; COMPLEX_ADD_LDISTRIB]);;

let MODULAR_FORMS_CHARACTER_SUB = prove
 (`!k n c f1 f2.
        f1 IN modular_forms_character k n c /\
        f2 IN modular_forms_character k n c
        ==> (\z. f1 z - f2 z) IN modular_forms_character k n c`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORMS_SUB; MODULAR_SLASH_SUB; COMPLEX_SUB_LDISTRIB]);;

let MODULAR_FORMS_CHARACTER_CMUL = prove
 (`!k n c a f.
        f IN modular_forms_character k n c
        ==> (\z. a * f z) IN modular_forms_character k n c`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CMUL; MODULAR_SLASH_CMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let MODULAR_FORMS_CHARACTER_NEG = prove
 (`!k n c f.
        f IN modular_forms_character k n c
        ==> (\z. --(f z)) IN modular_forms_character k n c`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORMS_NEG; MODULAR_SLASH_NEGATION;
               COMPLEX_MUL_RNEG]);;

let MODULAR_FORMS_CHARACTER_VSUM = prove
 (`!k n c (f:A->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> f i IN modular_forms_character k n c)
        ==> (\z. vsum s (\i. f i z)) IN modular_forms_character k n c`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER; FORALL_AND_THM;
              TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORMS_VSUM; MODULAR_SLASH_VSUM;
               GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

let MODULAR_FORMS_CHARACTER_EQ = prove
 (`!k n c f f'.
        f IN modular_forms_character k n c /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN modular_forms_character k n c`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    TRANS_TAC EQ_TRANS `modular_slash k g f z` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ASM_SIMP_TAC[]]]);;

let MODULAR_FORMS_CHARACTER_MUL = prove
 (`!k l n c c' f1 f2.
        f1 IN modular_forms_character k n c /\
        f2 IN modular_forms_character l n c'
        ==> (\z. f1 z * f2 z) IN
            modular_forms_character (k + l) n (\m. c m * c' m)`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_MUL THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    MP_TAC(ISPECL
     [`k:int`; `l:int`; `g:int^2^2`; `f1:complex->complex`;
      `f2:complex->complex`; `z:complex`] MODULAR_SLASH_PRODUCT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN
      ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[COMPLEX_MUL_AC]]]);;

let MODULAR_FORMS_CHARACTER_POW = prove
 (`!k n c f m.
        f IN modular_forms_character k n c
        ==> (\z. f z pow m) IN
            modular_forms_character (&m * k) n (\j. c j pow m)`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_POW THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ASM_SIMP_TAC[MODULAR_SLASH_POW; COMPLEX_POW_MUL]]);;

let CUSP_FORMS_CHARACTER_0 = prove
 (`!k n c. (\z. Cx(&0)) IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER; MODULAR_FORMS_CHARACTER_0;
              CUSP_FORMS_0]);;

let CUSP_FORMS_CHARACTER_ADD = prove
 (`!k n c f1 f2.
        f1 IN cusp_forms_character k n c /\
        f2 IN cusp_forms_character k n c
        ==> (\z. f1 z + f2 z) IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  SIMP_TAC[MODULAR_FORMS_CHARACTER_ADD; CUSP_FORMS_ADD]);;

let CUSP_FORMS_CHARACTER_SUB = prove
 (`!k n c f1 f2.
        f1 IN cusp_forms_character k n c /\
        f2 IN cusp_forms_character k n c
        ==> (\z. f1 z - f2 z) IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  SIMP_TAC[MODULAR_FORMS_CHARACTER_SUB; CUSP_FORMS_SUB]);;

let CUSP_FORMS_CHARACTER_CMUL = prove
 (`!k n c a f.
        f IN cusp_forms_character k n c
        ==> (\z. a * f z) IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  SIMP_TAC[MODULAR_FORMS_CHARACTER_CMUL; CUSP_FORMS_CMUL]);;

let CUSP_FORMS_CHARACTER_NEG = prove
 (`!k n c f.
        f IN cusp_forms_character k n c
        ==> (\z. --(f z)) IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  SIMP_TAC[MODULAR_FORMS_CHARACTER_NEG; CUSP_FORMS_NEG]);;

let CUSP_FORMS_CHARACTER_VSUM = prove
 (`!k n c (f:A->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> f i IN cusp_forms_character k n c)
        ==> (\z. vsum s (\i. f i z)) IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER; FORALL_AND_THM;
              TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  SIMP_TAC[MODULAR_FORMS_CHARACTER_VSUM; CUSP_FORMS_VSUM]);;

let CUSP_FORMS_CHARACTER_EQ = prove
 (`!k n c f f'.
        f IN cusp_forms_character k n c /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_EQ;
    MATCH_MP_TAC CUSP_FORMS_EQ] THEN
  EXISTS_TAC `f:complex->complex` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]);;

let CUSP_FORMS_CHARACTER_MUL = prove
 (`!k l n c c' f1 f2.
        f1 IN modular_forms_character k n c /\
        f2 IN cusp_forms_character l n c'
        ==> (\z. f1 z * f2 z) IN
            cusp_forms_character (k + l) n (\m. c m * c' m)`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CUSP_FORMS_MUL THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]]);;

(* ------------------------------------------------------------------------- *)
(* The principal character gives the forms on Gamma_0(n), and a form with    *)
(* character that does not vanish identically on the upper half-plane has    *)
(* c(-1) = (-1)^k, where "c(-1)" is c(n - 1) (the residue of -1 mod n).      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_CHI_0 = prove
 (`!k n. ~(n = 0)
         ==> modular_forms_character k n (chi_0 n) =
             modular_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_MODULAR_FORMS_CHARACTER; chi_0] THEN
  X_GEN_TAC `f:complex->complex` THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_RESIDUE; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[IN_MODULAR_FORMS] THEN
  MATCH_MP_TAC(TAUT
   `(i0 ==> i1) ==> ((h /\ i1 /\ b) /\ i0 <=> h /\ i0 /\ b)`) THEN
  MESON_TAC[CONGRUENCE_SUBGROUPS_SUBSET; SUBSET]);;

let CUSP_FORMS_CHARACTER_CHI_0 = prove
 (`!k n. ~(n = 0)
         ==> cusp_forms_character k n (chi_0 n) =
             cusp_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_CUSP_FORMS_CHARACTER; chi_0] THEN
  X_GEN_TAC `f:complex->complex` THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_RESIDUE; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[IN_CUSP_FORMS] THEN
  MATCH_MP_TAC(TAUT
   `(i0 ==> i1) ==> ((h /\ i1 /\ b) /\ i0 <=> h /\ i0 /\ b)`) THEN
  MESON_TAC[CONGRUENCE_SUBGROUPS_SUBSET; SUBSET]);;

let MODULAR_FORMS_CHARACTER_PARITY = prove
 (`!k n c f.
        ~(n = 0) /\ f IN modular_forms_character k n c /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> c(n - 1) = complex_zpow (--Cx(&1)) k`,
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER; NOT_FORALL_THM; NOT_IMP] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_NEG_1; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN `num_of_int((-- &1) rem &n) = n - 1` SUBST1_TAC THENL
   [SUBGOAL_THEN `(-- &1) rem &n:int = &(n - 1)`
     (fun th -> REWRITE_TAC[th; NUM_OF_INT_OF_NUM]) THEN
    MATCH_MP_TAC INT_REM_UNIQ THEN EXISTS_TAC `-- &1:int` THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LE_1] THEN
    SUBGOAL_THEN `&1:int <= &n` MP_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_LE; LE_1]; INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `&1:int`; `&0:int`; `&0:int`; `&1:int`;
                `f:complex->complex`; `z:complex`] MODULAR_SLASH_NEG) THEN
  REWRITE_TAC[INT_NEG_0; GSYM INTEGER_MATRIX_1_MAT2; MODULAR_SLASH_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition of the forms on Gamma_1(n), n > 0, by characters. For   *)
(* a Dirichlet character c mod n the projection of f is                      *)
(*                                                                           *)
(*   (1 / phi(n)) sum_d cnj(c(d)) <d> f,   d < n coprime to n;               *)
(*                                                                           *)
(* it is a form with character c, the projections of f add up to f, the      *)
(* projection of a form with character c' is the form itself if c = c' and   *)
(* 0 otherwise, so a decomposition into forms with characters is unique.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_PROJECTION = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms k (congruence_subgroup_1 n)
        ==> (\z. inv(Cx(&(phi n))) *
                 vsum {d | d < n /\ coprime(d,n)}
                      (\d. cnj(c d) * diamond_operator n k d f z)) IN
            modular_forms_character k n c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_REDUCED_RESIDUES] THEN X_GEN_TAC `d:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `g:int^2^2`] CONGRUENCE_SUBGROUP_0_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = num_of_int((g:int^2^2)$2$2 rem &n)` THEN STRIP_TAC THEN
  SIMP_TAC[MODULAR_SLASH_CMUL; MODULAR_SLASH_VSUM;
           FINITE_REDUCED_RESIDUES] THEN
  REWRITE_TAC[ETA_AX] THEN
  TRANS_TAC EQ_TRANS
   `inv(Cx(&(phi n))) *
    vsum {d | d < n /\ coprime(d,n)}
         (\d. c e * (\j. cnj(c j) * diamond_operator n k j f z)
                    ((e * d) MOD n))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `modular_slash k g (diamond_operator n k d f) z =
      diamond_operator n k ((e * d) MOD n) f z /\
      cnj(c d) = c e * cnj(c((e * d) MOD n))`
     (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [ALL_TAC; REWRITE_TAC[COMPLEX_MUL_AC]] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[DIAMOND_OPERATOR_MOD] THEN
      MP_TAC(SPECL [`n:num`; `k:int`; `e:num`; `d:num`;
                    `f:complex->complex`; `z:complex`]
        DIAMOND_OPERATOR_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIAMOND_OPERATOR_INVARIANT THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `c((e * d) MOD n):complex = c e * c d` SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `(c:num->complex)(e * d)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
          ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]];
        ALL_TAC] THEN
      REWRITE_TAC[CNJ_MUL] THEN
      MP_TAC(SPECL [`n:num`; `c:num->complex`; `e:num`]
        DIRICHLET_CHARACTER_MUL_CNJ) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]; CONV_TAC COMPLEX_RING]];
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_REDUCED_RESIDUES] THEN
    MP_TAC(ISPECL
     [`n:num`; `e:num`; `\j. cnj(c j) * diamond_operator n k j f z`]
     VSUM_REDUCED_RESIDUES_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

let CUSP_FORMS_CHARACTER_PROJECTION = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_forms k (congruence_subgroup_1 n)
        ==> (\z. inv(Cx(&(phi n))) *
                 vsum {d | d < n /\ coprime(d,n)}
                      (\d. cnj(c d) * diamond_operator n k d f z)) IN
            cusp_forms_character k n c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_PROJECTION THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_REDUCED_RESIDUES] THEN X_GEN_TAC `d:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_CMUL THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS]]);;

let MODULAR_FORMS_CHARACTER_DECOMPOSITION = prove
 (`!k n f z.
        ~(n = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> vsum {c | dirichlet_character n c}
                 (\c. inv(Cx(&(phi n))) *
                      vsum {d | d < n /\ coprime(d,n)}
                           (\d. cnj(c d) * diamond_operator n k d f z)) =
            f z`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o rand o lhs o snd) THEN
  REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; FINITE_REDUCED_RESIDUES] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_DIRICHLET_CHARACTERS; GSYM CNJ_VSUM] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS; LE_1] THEN
  TRANS_TAC EQ_TRANS
   `inv(Cx(&(phi n))) *
    vsum {d | d < n /\ coprime(d,n)}
         (\d. if d = 1 MOD n
              then Cx(&(phi n)) * (f:complex->complex) z
              else vec 0)` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(d == 1) (mod n)` THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP DIAMOND_OPERATOR_CONG th]) THEN
      ASM_SIMP_TAC[DIAMOND_OPERATOR_1; CNJ_CX] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `~(d = 1 MOD n)` THEN UNDISCH_TAC `(d == 1) (mod n)` THEN
      ASM_SIMP_TAC[CONG; MOD_LT] THEN MESON_TAC[];
      ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      UNDISCH_TAC `~((d == 1) (mod n))` THEN
      ASM_REWRITE_TAC[CONG; MOD_MOD_REFL]];
    REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN
    SUBGOAL_THEN `1 MOD n < n /\ coprime(1 MOD n,n)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [ASM_REWRITE_TAC[MOD_LT_EQ] THEN
      MP_TAC(SPECL [`1`; `n:num`] CONG_MOD) THEN CONV_TAC NUMBER_RULE;
      SUBGOAL_THEN `~(Cx(&(phi n)) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0];
        CONV_TAC COMPLEX_FIELD]]]);;

let MODULAR_FORMS_CHARACTER_PROJECTION_EQ = prove
 (`!k n c c' f z.
        ~(n = 0) /\ dirichlet_character n c /\ dirichlet_character n c' /\
        f IN modular_forms_character k n c' /\ z IN upper_halfplane
        ==> inv(Cx(&(phi n))) *
            vsum {d | d < n /\ coprime(d,n)}
                 (\d. cnj(c d) * diamond_operator n k d f z) =
            if c = c' then f z else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d. diamond_operator n k d f z = c' d * f z`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_MESON_TAC[DIAMOND_OPERATOR_CHARACTER]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_REDUCED_RESIDUES] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_ORTHOGONALITY] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN `~(Cx(&(phi n)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0];
    CONV_TAC COMPLEX_FIELD]);;

let MODULAR_FORMS_CHARACTER_DECOMPOSITION_UNIQUE = prove
 (`!k n f u.
        ~(n = 0) /\
        (!c. dirichlet_character n c
             ==> u c IN modular_forms_character k n c) /\
        (!z. z IN upper_halfplane
             ==> f z = vsum {c | dirichlet_character n c} (\c. u c z))
        ==> !c z. dirichlet_character n c /\ z IN upper_halfplane
                  ==> u c z =
                      inv(Cx(&(phi n))) *
                      vsum {d | d < n /\ coprime(d,n)}
                           (\d. cnj(c d) * diamond_operator n k d f z)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {c' | dirichlet_character n c'}
         (\c'. inv(Cx(&(phi n))) *
               vsum {d | d < n /\ coprime(d,n)}
                    (\d. cnj(c d) *
                         diamond_operator n k d
                           ((u:(num->complex)->complex->complex) c') z))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `vsum {c' | dirichlet_character n c'}
           (\c'. if c' = c
                 then (u:(num->complex)->complex->complex) c z
                 else vec 0)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c':num->complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `n:num`; `c:num->complex`; `c':num->complex`;
      `(u:(num->complex)->complex->complex) c'`; `z:complex`]
     MODULAR_FORMS_CHARACTER_PROJECTION_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `c':num->complex = c` THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS] THEN
    AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; FINITE_REDUCED_RESIDUES] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `diamond_operator n k d
       (\z. vsum {c | dirichlet_character n c}
                 (\c. (u:(num->complex)->complex->complex) c z)) z` THEN
    CONJ_TAC THENL
     [SIMP_TAC[DIAMOND_OPERATOR_VSUM; FINITE_DIRICHLET_CHARACTERS];
      MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_SIMP_TAC[]]]);;

let MODULAR_FORMS_CHARACTER_INDEPENDENT = prove
 (`!k n u.
        ~(n = 0) /\
        (!c. dirichlet_character n c
             ==> u c IN modular_forms_character k n c) /\
        (!z. z IN upper_halfplane
             ==> vsum {c | dirichlet_character n c} (\c. u c z) = Cx(&0))
        ==> !c z. dirichlet_character n c /\ z IN upper_halfplane
                  ==> u c z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `n:num`; `\z:complex. Cx(&0)`;
    `u:(num->complex)->complex->complex`]
   MODULAR_FORMS_CHARACTER_DECOMPOSITION_UNIQUE) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[DIAMOND_OPERATOR_0; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

let MODULAR_FORMS_CHARACTER_DISTINCT = prove
 (`!k n c c' f f'.
        ~(n = 0) /\ dirichlet_character n c /\ dirichlet_character n c' /\
        ~(c = c') /\
        f IN modular_forms_character k n c /\
        f' IN modular_forms_character k n c' /\
        (!z. z IN upper_halfplane ==> f z = f' z)
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `c:num->complex`;
    `f:complex->complex`; `z:complex`]
   MODULAR_FORMS_CHARACTER_PROJECTION_EQ) THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `c':num->complex`;
    `f':complex->complex`; `z:complex`]
   MODULAR_FORMS_CHARACTER_PROJECTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!d. diamond_operator n k d f' z = diamond_operator n k d f z`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_SIMP_TAC[];
    MESON_TAC[]]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DECOMPOSITION = prove
 (`!k n f.
        ~(n = 0)
        ==> (f IN modular_forms k (congruence_subgroup_1 n) <=>
             ?u. (!c. dirichlet_character n c
                      ==> u c IN modular_forms_character k n c) /\
                 (!z. z IN upper_halfplane
                      ==> f z = vsum {c | dirichlet_character n c}
                                     (\c. u c z)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC
     `\c z. inv(Cx(&(phi n))) *
            vsum {d | d < n /\ coprime(d,n)}
                 (\d. cnj(c d) * diamond_operator n k d f z)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_PROJECTION THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MODULAR_FORMS_CHARACTER_DECOMPOSITION THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `u:(num->complex)->complex->complex`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MODULAR_FORMS_EQ THEN
    EXISTS_TAC
     `\z. vsum {c | dirichlet_character n c}
               (\c. (u:(num->complex)->complex->complex) c z)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DECOMPOSITION = prove
 (`!k n f.
        ~(n = 0)
        ==> (f IN cusp_forms k (congruence_subgroup_1 n) <=>
             ?u. (!c. dirichlet_character n c
                      ==> u c IN cusp_forms_character k n c) /\
                 (!z. z IN upper_halfplane
                      ==> f z = vsum {c | dirichlet_character n c}
                                     (\c. u c z)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC
     `\c z. inv(Cx(&(phi n))) *
            vsum {d | d < n /\ coprime(d,n)}
                 (\d. cnj(c d) * diamond_operator n k d f z)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_PROJECTION THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MODULAR_FORMS_CHARACTER_DECOMPOSITION THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CUSP_FORMS]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `u:(num->complex)->complex->complex`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC
     `\z. vsum {c | dirichlet_character n c}
               (\c. (u:(num->complex)->complex->complex) c z)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
    ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS]]);;

(* ------------------------------------------------------------------------- *)
(* Change of level. Let c be a Dirichlet character mod n and c' a function   *)
(* that agrees with c on the numbers coprime to m (for example the           *)
(* character mod m induced by c), where m > 0 is a multiple of n d. Then     *)
(* f(d z) is a form of level m with the character c' for every form f of     *)
(* level n with the character c; for d = 1 this is the inclusion of the      *)
(* forms of level n in those of level m.                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_DILATION = prove
 (`!k n m d c c' f.
        ~(m = 0) /\ n * d divides m /\ dirichlet_character n c /\
        (!j. coprime(j,m) ==> c' j = c j) /\
        f IN modular_forms_character k n c
        ==> (\z. f(Cx(&d) * z)) IN modular_forms_character k m c'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM MULT_EQ_0] THEN
    ASM_MESON_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`k:int`; `m:num`; `n * d:num`]
      MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:num`; `g:int^2^2`]
    MODULAR_SLASH_DILATION_CONGRUENCE_SUBGROUP_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[CONGRUENCE_SUBGROUP_0_SUBSET; SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC)] THEN
  ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`m:num`; `g:int^2^2`] CONGRUENCE_SUBGROUP_0_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = num_of_int((g:int^2^2)$2$2 rem &m)` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `((g:int^2^2)$2$2 == &j) (mod &m)` THEN
  UNDISCH_TAC `n * d divides m` THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

let CUSP_FORMS_CHARACTER_DILATION = prove
 (`!k n m d c c' f.
        ~(m = 0) /\ n * d divides m /\ dirichlet_character n c /\
        (!j. coprime(j,m) ==> c' j = c j) /\
        f IN cusp_forms_character k n c
        ==> (\z. f(Cx(&d) * z)) IN cusp_forms_character k m c'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_DILATION THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO; MULT_CLAUSES]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:int`; `m:num`; `n * d:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    ASM_REWRITE_TAC[]]);;

let MODULAR_FORMS_CHARACTER_MONO = prove
 (`!k n m c c'.
        ~(m = 0) /\ n divides m /\ dirichlet_character n c /\
        (!j. coprime(j,m) ==> c' j = c j)
        ==> modular_forms_character k n c SUBSET
            modular_forms_character k m c'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `m:num`; `1`; `c:num->complex`; `c':num->complex`;
    `f:complex->complex`] MODULAR_FORMS_CHARACTER_DILATION) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_LID; ETA_AX]);;

let CUSP_FORMS_CHARACTER_MONO = prove
 (`!k n m c c'.
        ~(m = 0) /\ n divides m /\ dirichlet_character n c /\
        (!j. coprime(j,m) ==> c' j = c j)
        ==> cusp_forms_character k n c SUBSET cusp_forms_character k m c'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `m:num`; `1`; `c:num->complex`; `c':num->complex`;
    `f:complex->complex`] CUSP_FORMS_CHARACTER_DILATION) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_LID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators map the spaces of forms with character to           *)
(* themselves (for all n and c): a conjugate h g h^-1 of g by an element h   *)
(* of Gamma_0(n) has the same lower right entry mod n.                       *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_MODULAR_FORMS_CHARACTER = prove
 (`!n k c d f.
        f IN modular_forms_character k n c
        ==> diamond_operator n k d f IN modular_forms_character k n c`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `coprime(d:num,n)` THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; MODULAR_FORMS_CHARACTER_0] THEN
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `h:int^2^2`; `g:int^2^2`]
    CONGRUENCE_SUBGROUP_0_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g' = group_conjugation modular_group h g` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `g IN group_carrier modular_group /\ h IN group_carrier modular_group /\
    g' IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `modular_slash k (group_mul modular_group h g) f z` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_SLASH_MUL_MODULAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group h g = group_mul modular_group g' h`
  SUBST1_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[MODULAR_GROUP_MUL] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_GROUP_CONJUGATION_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `g':int^2^2`; `h:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k h
      (\w. c(num_of_int((g:int^2^2)$2$2 rem &n)) * f w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[INT_REM_EQ];
    REWRITE_TAC[MODULAR_SLASH_CMUL]]);;

let DIAMOND_OPERATOR_CUSP_FORMS_CHARACTER = prove
 (`!n k c d f.
        f IN cusp_forms_character k n c
        ==> diamond_operator n k d f IN cusp_forms_character k n c`,
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS_CHARACTER;
           DIAMOND_OPERATOR_CUSP_FORMS]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound for forms with character: a form of weight k and level n  *)
(* with a Dirichlet character c mod n is determined by its coefficients a_m  *)
(* with 12 m <= k [SL_2(Z) : Gamma_0(n)], as for the forms on Gamma_0(n).    *)
(* The power of f with exponent phi(n) is a form on Gamma_0(n), and if the   *)
(* expansion of f starts at the index s, that of the power starts at         *)
(* phi(n) s.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_STURM = prove
 (`!k n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        (!m. &12 * &m <=
             k * &(CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             ==> qcoefficient (&1) f m = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  let lemma = prove
   (`!x r m. 1 <= r /\ 12 * m <= r * x ==> m < r * (x DIV 12 + 1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x < 12 * (x DIV 12 + 1)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`x:num`; `12`] DIVISION) THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `r * x < r * 12 * (x DIV 12 + 1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `12 * m < 12 * (r * (x DIV 12 + 1))` MP_TAC THENL
     [SUBGOAL_THEN `12 * (r * (x DIV 12 + 1)) = r * 12 * (x DIV 12 + 1)`
      SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ASM_ARITH_TAC];
      REWRITE_TAC[LT_MULT_LCANCEL] THEN ARITH_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS) THEN
  ASM_CASES_TAC `k:int < &0` THENL
   [MATCH_MP_TAC MODULAR_FORMS_NEGATIVE_WEIGHT_GEN THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?K. k:int = &K` (X_CHOOSE_THEN `K:num` SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EXISTS; GSYM INT_NOT_LT]; ALL_TAC] THEN
  ABBREV_TAC
   `q = CARD(group_cosets modular_group (congruence_subgroup_0 n))` THEN
  SUBGOAL_THEN `1 <= phi n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_1; PHI_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane ==> (f:complex->complex) z pow (phi n) = Cx(&0)`
  MP_TAC THENL [ALL_TAC; MESON_TAC[COMPLEX_POW_EQ_0]] THEN
  MP_TAC(ISPECL
   [`&(phi n) * &K:int`; `n:num`; `\z. (f:complex->complex) z pow (phi n)`]
   MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM MODULAR_FORMS_CHARACTER_CHI_0] THEN
    SUBGOAL_THEN
     `modular_forms_character (&(phi n) * &K) n (chi_0 n) =
      modular_forms_character (&(phi n) * &K) n
        (\j. (c:num->complex) j pow (phi n))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_CHARACTER_EQ_RESIDUES THEN
      ASM_REWRITE_TAC[chi_0] THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_ROOT THEN
      ASM_MESON_TAC[COPRIME_SYM];
      MATCH_MP_TAC MODULAR_FORMS_CHARACTER_POW THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `m:num` THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE; GSYM MULT_ASSOC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&K:int`; `congruence_subgroup_1 n`; `f:complex->complex`;
      `(K * q) DIV 12 + 1`; `phi n`] QCOEFFICIENT_MODULAR_FORMS_POW_LOW) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN
      UNDISCH_TAC `j < (K * q) DIV 12 + 1` THEN
      REWRITE_TAC[ARITH_RULE `j < a + 1 <=> j <= a`] THEN
      SIMP_TAC[LE_RDIV_EQ; ARITH_EQ];
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC lemma THEN
      ASM_REWRITE_TAC[]]]);;

let MODULAR_FORMS_CHARACTER_STURM_EQ = prove
 (`!k n c f f'.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character k n c /\
        f' IN modular_forms_character k n c /\
        (!m. &12 * &m <=
             k * &(CARD(group_cosets modular_group (congruence_subgroup_0 n)))
             ==> qcoefficient (&1) f m = qcoefficient (&1) f' m)
        ==> !z. z IN upper_halfplane ==> f z = f' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN modular_forms k (congruence_subgroup_1 n) /\
    f' IN modular_forms k (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `n:num`; `c:num->complex`;
    `\z. (f:complex->complex) z - f' z`] MODULAR_FORMS_CHARACTER_STURM) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_SUB; COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`;
    `f':complex->complex`; `m:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The form with the conjugate coefficients: \z. cnj(f(--cnj z)). It is      *)
(* holomorphic on the upper half-plane if f is, its slash by the matrix      *)
(* with the rows (a,b), (c,d) is the function of this kind for the slash of  *)
(* f by the matrix with the rows (a,-b), (-c,d), and its q-coefficients are  *)
(* the conjugates of those of f. So it is a form on G if f is one and G is   *)
(* closed under this change of signs, as the three families of congruence    *)
(* subgroups are, and a form with the character \m. cnj(c m) if f has the    *)
(* character c.                                                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_CNJ = prove
 (`!k n c f.
        f IN modular_forms_character k n c
        ==> (\z. cnj(f(--cnj z))) IN
            modular_forms_character k n (\m. cnj(c m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CNJ THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL];
    REWRITE_TAC[FORALL_RING_MAT2; MODULAR_SLASH_CNJ; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `u:int`; `d:int`; `z:complex`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_mat2 a (--b) (--u) d:int^2^2`; `--cnj z`]) THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL;
                    RING_MAT2_COMPONENT] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CNJ_MUL]]]);;

let CUSP_FORMS_CHARACTER_CNJ = prove
 (`!k n c f.
        f IN cusp_forms_character k n c
        ==> (\z. cnj(f(--cnj z))) IN
            cusp_forms_character k n (\m. cnj(c m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_CNJ] THEN
  MATCH_MP_TAC CUSP_FORMS_CNJ THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL]);;

(* ------------------------------------------------------------------------- *)
(* Modules. The restrictions to the upper half-plane of the forms with       *)
(* character c are a submodule of modular_forms_module k (Gamma_1(n)), and   *)
(* for n > 0 that module is the direct sum of these submodules over the      *)
(* Dirichlet characters c mod n: the sum of the components is a module       *)
(* isomorphism from sum_module of Library/modules.ml. Finite sums in the     *)
(* module of forms are pointwise sums.                                       *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_MODULAR_FORMS_CHARACTER = prove
 (`!k n c.
        submodule complex_ring
          (modular_forms_module k (congruence_subgroup_1 n))
          {RESTRICTION upper_halfplane f |
           f IN modular_forms_character k n c}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_forms_module] THEN
  SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_PRODUCT_MODULE;
           MODULE_RING_MODULE; SUBMODULE_MODULAR_FORMS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUBMODULE_OF_SUBGROUP_GENERATED o
    snd) THEN
  REWRITE_TAC[PAIR; SUBMODULE_MODULAR_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_PRODUCT_MODULE_RESTRICTIONS THEN
    REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; IN_UNIV; MODULAR_FORMS_CHARACTER_0] THEN
    SIMP_TAC[MODULAR_FORMS_CHARACTER_ADD; MODULAR_FORMS_CHARACTER_CMUL];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]]);;

let MODULE_ISOMORPHISM_MODULAR_FORMS_CHARACTER_SUM = prove
 (`!k n. ~(n = 0)
         ==> module_isomorphism complex_ring
              (sum_module {c | dirichlet_character n c}
                (\c. subgroup_generated
                      (FST(modular_forms_module k (congruence_subgroup_1 n)))
                      {RESTRICTION upper_halfplane f |
                       f IN modular_forms_character k n c},
                     SND(modular_forms_module k (congruence_subgroup_1 n))),
               modular_forms_module k (congruence_subgroup_1 n))
              (\y. group_sum
                    (FST(modular_forms_module k (congruence_subgroup_1 n)))
                    {c | dirichlet_character n c} y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(modular_forms_module k (congruence_subgroup_1 n))`;
    `SND(modular_forms_module k (congruence_subgroup_1 n))`;
    `{c | dirichlet_character n c}`;
    `\c. {RESTRICTION upper_halfplane f |
          f IN modular_forms_character k n c}`]
   MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL) THEN
  REWRITE_TAC[PAIR; MODULE_MODULAR_FORMS_MODULE; FINITE_DIRICHLET_CHARACTERS;
              SUBMODULE_MODULAR_FORMS_CHARACTER] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!y. (!c. dirichlet_character n c
             ==> y c IN {RESTRICTION upper_halfplane f |
                         f IN modular_forms_character k n c})
        ==> (!c. dirichlet_character n c
                 ==> y c IN modular_forms_character k n c /\
                     RESTRICTION upper_halfplane (y c) = y c) /\
            group_sum (FST(modular_forms_module k (congruence_subgroup_1 n)))
                      {c | dirichlet_character n c} y =
            RESTRICTION upper_halfplane
             (\z. vsum {c | dirichlet_character n c} (\c. y c z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:(num->complex)->complex->complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:num->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REWRITE_TAC[RESTRICTION_IDEMP] THEN
      MATCH_MP_TAC MODULAR_FORMS_CHARACTER_EQ THEN
      EXISTS_TAC `f:complex->complex` THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED];
      DISCH_TAC THEN MATCH_MP_TAC GROUP_SUM_MODULAR_FORMS_MODULE THEN
      REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
      X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:num->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC IN_MODULAR_FORMS_MODULE THEN
      ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_FORMS_MODULE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\c. RESTRICTION upper_halfplane
           (\z. inv(Cx(&(phi n))) *
                vsum {d | d < n /\ coprime(d,n)}
                     (\d. cnj(c d) * diamond_operator n k d f z))` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
      EXISTS_TAC
       `\z. inv(Cx(&(phi n))) *
            vsum {d | d < n /\ coprime(d,n)}
                 (\d. cnj(c d) * diamond_operator n k d f z)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORMS_CHARACTER_PROJECTION THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\c. RESTRICTION upper_halfplane
             (\z. inv(Cx(&(phi n))) *
                  vsum {d | d < n /\ coprime(d,n)}
                       (\d. cnj(c d) * diamond_operator n k d f z))`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      MATCH_MP_TAC MODULAR_FORMS_CHARACTER_DECOMPOSITION THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_FORMS]) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:(num->complex)->complex->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:(num->complex)->complex->complex`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[MODULAR_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `n:num`; `y:(num->complex)->complex->complex`]
     MODULAR_FORMS_CHARACTER_INDEPENDENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num->complex` o
      check (is_conj o rand o snd o strip_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Further facts about the forms on Gamma_1(n). On a function invariant      *)
(* under Gamma_1(n) the slash by an element of Gamma_0(n) depends only on    *)
(* the lower right entry mod n. A property of the forms on Gamma_1(n),       *)
(* n > 0, can be proved by proving it for the sums of forms with characters  *)
(* and showing that it is not changed by a change of the function off the    *)
(* upper half-plane. A constant function is a form on Gamma_1(n), n > 0, iff *)
(* the weight is 0 or the constant is 0. And the diamond operator <d> of the *)
(* level n e, for d coprime to n e, agrees with that of level n on functions *)
(* invariant under Gamma_1(n).                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_CONGRUENCE_SUBGROUP_0_EQ = prove
 (`!n k f g h z.
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        g IN congruence_subgroup_0 n /\ h IN congruence_subgroup_0 n /\
        (g$2$2 == h$2$2) (mod &n) /\ z IN upper_halfplane
        ==> modular_slash k g f z = modular_slash k h f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  SUBGOAL_THEN
   `g IN group_carrier modular_group /\ h IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GSYM group_div;
               CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CHARACTER_INDUCT = prove
 (`!k n P.
        ~(n = 0) /\
        (!u. (!c. dirichlet_character n c
                  ==> u c IN modular_forms_character k n c)
             ==> P(\z. vsum {c | dirichlet_character n c} (\c. u c z))) /\
        (!f f'. P f /\ (!z. z IN upper_halfplane ==> f' z = f z) ==> P f')
        ==> !f. f IN modular_forms k (congruence_subgroup_1 n) ==> P f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:complex->complex` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `n:num`; `f:complex->complex`]
    MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(num->complex)->complex->complex`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC
   `\z. vsum {c | dirichlet_character n c}
             (\c. (u:(num->complex)->complex->complex) c z)` THEN
  ASM_SIMP_TAC[]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_CONST = prove
 (`!k n c. ~(n = 0)
           ==> ((\z. c) IN modular_forms k (congruence_subgroup_1 n) <=>
                k = &0 \/ c = Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[MODULAR_FORMS_CONST; MODULAR_FORMS_0]] THEN
  REWRITE_TAC[IN_MODULAR_FORMS] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_mat2 (&1) (&0) (&n) (&1):int^2^2`; `ii`] o
   CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; II_IN_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[modular_slash; AUTOMORPHY_FACTOR_MAT2; int_of_num_th] THEN
  ASM_CASES_TAC `c = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = complex_zpow (Cx(&n) * ii + Cx(&1)) k` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `norm(w:complex) = &1` MP_TAC THENL
   [SUBGOAL_THEN `w = Cx(&1)`
     (fun th -> REWRITE_TAC[th; COMPLEX_NORM_CX])
    THENL
     [ALL_TAC; REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `~(w = Cx(&0))` MP_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[COMPLEX_ZPOW_EQ_0] THEN
      MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
      DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      REWRITE_TAC[RE_ADD; RE_MUL_CX; RE_II; RE_CX] THEN REAL_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`c / w = c:complex`; `~(c = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  EXPAND_TAC "w" THEN REWRITE_TAC[COMPLEX_NORM_ZPOW] THEN
  SUBGOAL_THEN `&1 < norm(Cx(&n) * ii + Cx(&1))` ASSUME_TAC THENL
   [REWRITE_TAC[complex_norm; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_II;
                IM_II; RE_CX; IM_CX] THEN
    MATCH_MP_TAC REAL_LT_RSQRT THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 < x ==> (&1:real) pow 2 < &1 pow 2 + x`) THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN DISCH_TAC THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (INT_ARITH
   `~(k:int = &0) ==> &0 < k \/ k < &0`))
  THENL
   [MP_TAC(SPECL [`norm(Cx(&n) * ii + Cx(&1))`; `&0:int`; `k:int`]
      REAL_ZPOW_MONO_LT);
    MP_TAC(SPECL [`norm(Cx(&n) * ii + Cx(&1))`; `k:int`; `&0:int`]
      REAL_ZPOW_MONO_LT)] THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0] THEN REAL_ARITH_TAC);;

let DIAMOND_OPERATOR_MULTIPLE = prove
 (`!n e k d f z.
        coprime(d,n * e) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> diamond_operator (n * e) k d f z = diamond_operator n k d f z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`n * e:num`; `n:num`] CONGRUENCE_SUBGROUP_0_SUBSET) THEN
    REWRITE_TAC[NUMBER_RULE `(n:num) divides n * e`] THEN ASM SET_TAC[];
    UNDISCH_TAC `((g:int^2^2)$2$2 == &d) (mod &(n * e))` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Eigenfunctions of the diamond operators, and modules. A form on           *)
(* Gamma_1(n), not 0, that is an eigenfunction of all <d> with d coprime to  *)
(* n has a Dirichlet character: the eigenvalues are multiplicative in d,     *)
(* depend only on d mod n and do not vanish. The diamond operators do not    *)
(* see a change of the function off the upper half-plane, they are           *)
(* endomorphisms of the modules of forms and of cusp forms on Gamma_1(n),    *)
(* and the cusp forms with character c are a submodule.                      *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER = prove
 (`!n k f.
        ~(n = 0) /\
        f IN modular_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!d. coprime(d,n)
             ==> ?a. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = a * f z)
        ==> ?c. dirichlet_character n c /\
                f IN modular_forms_character k n c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "eig")))) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
          ==> modular_slash k g f w = f w`
  (LABEL_TAC "inv") THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  ABBREV_TAC
   `c = \d. if coprime(d,n)
            then diamond_operator n k d f z0 / f z0 else Cx(&0)` THEN
  SUBGOAL_THEN
   `!d z. coprime(d,n) /\ z IN upper_halfplane
          ==> diamond_operator n k d f z = c d * f z`
  (LABEL_TAC "A") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o C MATCH_MP (ASSUME `coprime(d:num,n)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:complex` (LABEL_TAC "a")) THEN
    USE_THEN "a" (MP_TAC o C MATCH_MP (ASSUME `z0 IN upper_halfplane`)) THEN
    USE_THEN "a" (MP_TAC o C MATCH_MP (ASSUME `z IN upper_halfplane`)) THEN
    EXPAND_TAC "c" THEN ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    UNDISCH_TAC `~((f:complex->complex) z0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d e. coprime(d,n) /\ coprime(e,n)
          ==> (c:num->complex) (d * e) = c d * c e`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(d * e:num,n)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`n:num`; `k:int`; `d:num`; `e:num`; `f:complex->complex`;
      `z0:complex`] DIAMOND_OPERATOR_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "inv" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `diamond_operator n k d (diamond_operator n k e f) z0 =
      diamond_operator n k d (\z. c e * f z) z0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "A" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[DIAMOND_OPERATOR_CMUL] THEN
    USE_THEN "A" (fun th ->
      REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `coprime(d:num,n)`)
             (ASSUME `z0 IN upper_halfplane`));
                  MATCH_MP th
       (CONJ (ASSUME `coprime(d * e:num,n)`)
             (ASSUME `z0 IN upper_halfplane`))]) THEN
    UNDISCH_TAC `~((f:complex->complex) z0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `c:num->complex` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_FORMS_CHARACTER_DIAMOND_OPERATOR_COPRIME]] THEN
  REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[NUMBER_RULE `coprime(d + n:num,n) <=> coprime(d,n)`] THEN
    MP_TAC(SPECL
     [`n:num`; `k:int`; `d + n:num`; `d:num`; `f:complex->complex`]
     DIAMOND_OPERATOR_CONG) THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; SIMP_TAC[]];
    X_GEN_TAC `d:num` THEN ASM_CASES_TAC `coprime(d:num,n)` THENL
     [ALL_TAC; EXPAND_TAC "c" THEN ASM_REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`d:num`; `1`; `n:num`] CONG_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    SUBGOAL_THEN `coprime(e:num,n)` ASSUME_TAC THENL
     [UNDISCH_TAC `(d * e == 1) (mod n)` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o C MATCH_MP
     (CONJ (ASSUME `coprime(d:num,n)`) (ASSUME `coprime(e:num,n)`))) THEN
    SUBGOAL_THEN `(c:num->complex) (d * e) = Cx(&1)` SUBST1_TAC THENL
     [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
    SUBGOAL_THEN `coprime(d * e:num,n)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    EXPAND_TAC "c" THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIAMOND_OPERATOR_CONG th]) THEN
    MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`; `z0:complex`]
      DIAMOND_OPERATOR_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "inv" ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `~((f:complex->complex) z0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    MAP_EVERY X_GEN_TAC [`d:num`; `e:num`] THEN
    ASM_CASES_TAC `coprime(d:num,n) /\ coprime(e:num,n)` THENL
     [USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~coprime(d * e:num,n)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM] o
      check (is_neg o concl) o check (is_conj o rand o concl)) THEN
    EXPAND_TAC "c" THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]]);;

let DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER_CUSP_FORMS = prove
 (`!n k f.
        ~(n = 0) /\
        f IN cusp_forms k (congruence_subgroup_1 n) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!d. coprime(d,n)
             ==> ?a. !z. z IN upper_halfplane
                         ==> diamond_operator n k d f z = a * f z)
        ==> ?c. dirichlet_character n c /\
                f IN cusp_forms_character k n c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    DIAMOND_OPERATOR_EIGENFUNCTION_CHARACTER) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER]);;

let DIAMOND_OPERATOR_RESTRICTION = prove
 (`!n k d f z.
        z IN upper_halfplane
        ==> diamond_operator n k d (RESTRICTION upper_halfplane f) z =
            diamond_operator n k d f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let MODULE_HOMOMORPHISM_DIAMOND_OPERATOR = prove
 (`!n k d.
        module_homomorphism complex_ring
         (modular_forms_module k (congruence_subgroup_1 n),
          modular_forms_module k (congruence_subgroup_1 n))
         (\f. RESTRICTION upper_halfplane (diamond_operator n k d f))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              MODULAR_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `diamond_operator n k d (f:complex->complex)` THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS; RESTRICTION_EXTENSION;
                 DIAMOND_OPERATOR_RESTRICTION];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; DIAMOND_OPERATOR_RESTRICTION;
                 DIAMOND_OPERATOR_ADD; ETA_AX];
    X_GEN_TAC `c:complex` THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; DIAMOND_OPERATOR_RESTRICTION;
                 DIAMOND_OPERATOR_CMUL; ETA_AX]]);;

let MODULE_HOMOMORPHISM_DIAMOND_OPERATOR_CUSP_FORMS = prove
 (`!n k d.
        module_homomorphism complex_ring
         (cusp_forms_module k (congruence_subgroup_1 n),
          cusp_forms_module k (congruence_subgroup_1 n))
         (\f. RESTRICTION upper_halfplane (diamond_operator n k d f))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `diamond_operator n k d (f:complex->complex)` THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS; RESTRICTION_EXTENSION;
                 DIAMOND_OPERATOR_RESTRICTION];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; DIAMOND_OPERATOR_RESTRICTION;
                 DIAMOND_OPERATOR_ADD; ETA_AX];
    X_GEN_TAC `c:complex` THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; DIAMOND_OPERATOR_RESTRICTION;
                 DIAMOND_OPERATOR_CMUL; ETA_AX]]);;

let SUBMODULE_CUSP_FORMS_CHARACTER = prove
 (`!k n c.
        submodule complex_ring
          (cusp_forms_module k (congruence_subgroup_1 n))
          {RESTRICTION upper_halfplane f |
           f IN cusp_forms_character k n c}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cusp_forms_module] THEN
  SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_PRODUCT_MODULE;
           MODULE_RING_MODULE; SUBMODULE_CUSP_FORMS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUBMODULE_OF_SUBGROUP_GENERATED o
    snd) THEN
  REWRITE_TAC[PAIR; SUBMODULE_CUSP_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_PRODUCT_MODULE_RESTRICTIONS THEN
    REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; IN_UNIV; CUSP_FORMS_CHARACTER_0] THEN
    SIMP_TAC[CUSP_FORMS_CHARACTER_ADD; CUSP_FORMS_CHARACTER_CMUL];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS]]);;

(* ------------------------------------------------------------------------- *)
(* Dirichlet characters at the residues of integers, in the convention       *)
(* c(num_of_int(x rem &n)) for the value at x: c(a) = cnj(c(d)) for a d == 1 *)
(* (mod n); for m dividing n a character c' mod m that agrees with c on the  *)
(* numbers coprime to n takes at x rem m the value of c at x rem n, for x    *)
(* coprime to n; the value is multiplicative in x, and of absolute value 1   *)
(* for x coprime to n.                                                       *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_INT_INVERSE = prove
 (`!n c a d:int.
        ~(n = 0) /\ dirichlet_character n c /\ (a * d == &1) (mod &n)
        ==> c(num_of_int(a rem &n)) = cnj(c(num_of_int(d rem &n)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a' = num_of_int(a rem &n)` THEN
  ABBREV_TAC `d' = num_of_int(d rem &n)` THEN
  SUBGOAL_THEN `&a':int = a rem &n /\ &d':int = d rem &n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a'"; "d'"] THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a' * d' == 1) (mod n)` ASSUME_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a * d:int == &1) (mod &n)` THEN
    MP_TAC(SPECL [`a:int`; `&n:int`] INT_REM_MOD_SELF) THEN
    MP_TAC(SPECL [`d:int`; `&n:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->complex) a' * c d' = Cx(&1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL; DIRICHLET_CHARACTER_CONG;
                  DIRICHLET_CHARACTER_EQ_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `d':num`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(c:num->complex) a' * c d' = Cx(&1)` THEN
  CONV_TAC COMPLEX_RING);;

let DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM = prove
 (`!n m c c' x.
        ~(n = 0) /\ m divides n /\ dirichlet_character m c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\ coprime(x,&n)
        ==> c(num_of_int(x rem &n)) = c'(num_of_int(x rem &m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `x:int`] INT_OF_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = num_of_int(x rem &n)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:int == &d) (mod &n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`x:int`; `&n:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d:num,n)` ASSUME_TAC THENL
   [REWRITE_TAC[num_coprime] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:int == &d) (mod &n)`; `coprime(x:int,&n)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY UNDISCH_TAC [`(x:int == &d) (mod &n)`; `m divides n`] THEN
  REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE);;

let DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL = prove
 (`!n c x y.
        ~(n = 0) /\ dirichlet_character n c
        ==> c(num_of_int((x * y) rem &n)) =
            c(num_of_int(x rem &n)) * c(num_of_int(y rem &n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; INT_OF_NUM_OF_INT_REM] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[]);;

let DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ = prove
 (`!n c x.
        ~(n = 0) /\ dirichlet_character n c /\ coprime(x,&n)
        ==> cnj(c(num_of_int(x rem &n))) * c(num_of_int(x rem &n)) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `num_of_int(x rem &n)`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
  ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT_REM; INT_COPRIME_LREM]);;

(* ------------------------------------------------------------------------- *)
(* Forms of level m with the character of a multiple n of m. Let c' be a     *)
(* Dirichlet character mod m that agrees with c on the numbers coprime to n. *)
(* Then a form with character c and level n transforms under the elements h  *)
(* of Gamma_0(n) with the value of c' at h$2$2 mod m. A form g for some set  *)
(* of matrices is a form of level m with character c' as soon as it          *)
(* transforms under Gamma_0(m) with the values of c'; and if g transforms    *)
(* under h in Gamma_0(m) with c d for all d coprime to n and congruent to    *)
(* h$2$2 mod m, then g is a form with character c' for the character c' mod  *)
(* m that agrees with c on the numbers coprime to n, and g vanishes if there *)
(* is no such character. So the average (1 / phi(n)) sum_d cnj(c(d)) <d> g   *)
(* over the d < n coprime to n, with the diamond operators of level m, maps  *)
(* the forms g for Gamma_1(m) to forms of level m with the character c' mod  *)
(* m that induces c, and to 0 if there is none.                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_FROM_SLASH = prove
 (`!k n c G f.
        ~(n = 0) /\ dirichlet_character n c /\ f IN modular_forms k G /\
        (!h z. h IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash k h f z =
                   c(num_of_int(h$2$2 rem &n)) * f z)
        ==> f IN modular_forms_character k n c`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  UNDISCH_TAC `f IN modular_forms k G` THEN
  REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`h:int^2^2`; `z:complex`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `(h:int^2^2)$2$2`; `1`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DIRICHLET_CHARACTER_EQ_1) THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let CUSP_FORMS_CHARACTER_FROM_SLASH = prove
 (`!k n c G f.
        ~(n = 0) /\ dirichlet_character n c /\ f IN cusp_forms k G /\
        (!h z. h IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash k h f z =
                   c(num_of_int(h$2$2 rem &n)) * f z)
        ==> f IN cusp_forms_character k n c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `G:int^2^2->bool`;
    `f:complex->complex`] MODULAR_FORMS_CHARACTER_FROM_SLASH) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  UNDISCH_TAC `f IN cusp_forms k G` THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN SIMP_TAC[]);;

let MODULAR_FORMS_CHARACTER_SLASH_INDUCED = prove
 (`!k n m c c' f h e z.
        ~(n = 0) /\ m divides n /\ dirichlet_character m c' /\
        (!j. coprime(j,n) ==> c j = c' j) /\
        f IN modular_forms_character k n c /\
        h IN congruence_subgroup_0 n /\ (h$2$2 == e) (mod &m) /\
        z IN upper_halfplane
        ==> modular_slash k h f z = c'(num_of_int(e rem &m)) * f z`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:int^2^2`; `z:complex`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [IN_MODULAR_FORMS_CHARACTER]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `m:num`; `c:num->complex`; `c':num->complex`;
    `(h:int^2^2)$2$2`] DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM) THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_COPRIME] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[INT_REM_EQ]);;

let MODULAR_FORMS_CHARACTER_INDUCED = prove
 (`!k n m c G g.
        ~(n = 0) /\ m divides n /\ dirichlet_character n c /\
        g IN modular_forms k G /\
        (!h z d. h IN congruence_subgroup_0 m /\ z IN upper_halfplane /\
                 coprime(d,n) /\ (&d == h$2$2) (mod &m)
                 ==> modular_slash k h g z = c d * g z)
        ==> (!c'. dirichlet_character m c' /\
                  (!j. coprime(j,n) ==> c j = c' j)
                  ==> g IN modular_forms_character k m c') /\
            (~(?c'. dirichlet_character m c' /\
                    !j. coprime(j,n) ==> c j = c' j)
             ==> !z. z IN upper_halfplane ==> g z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c':num->complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CHARACTER_FROM_SLASH THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`h:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `h:int^2^2`] CONGRUENCE_SUBGROUP_0_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `d = num_of_int((h:int^2^2)$2$2 rem &m)` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `m:num`; `d:num`] COPRIME_RESIDUE_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:int^2^2`; `z:complex`; `x:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`((h:int^2^2)$2$2 == &d) (mod &m)`; `(x:num == d) (mod m)`] THEN
      REWRITE_TAC[num_congruent] THEN CONV_TAC INTEGER_RULE;
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`n:num`; `m:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_INDUCED_BY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`m:num`; `&a:int`] CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM num_coprime] THEN
      MAP_EVERY UNDISCH_TAC [`coprime(a:num,n)`; `m divides n`] THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC)] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`h:int^2^2`; `z:complex`; `a:num`] th) THEN
      MP_TAC(SPECL [`h:int^2^2`; `z:complex`; `b:num`] th)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(a:num == b) (mod m)` THEN REWRITE_TAC[num_congruent] THEN
      CONV_TAC INTEGER_RULE;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`] THEN
    UNDISCH_TAC `~((c:num->complex) a = c b)` THEN
    CONV_TAC COMPLEX_FIELD]);;

let CUSP_FORMS_CHARACTER_INDUCED = prove
 (`!k n m c G g.
        ~(n = 0) /\ m divides n /\ dirichlet_character n c /\
        g IN cusp_forms k G /\
        (!h z d. h IN congruence_subgroup_0 m /\ z IN upper_halfplane /\
                 coprime(d,n) /\ (&d == h$2$2) (mod &m)
                 ==> modular_slash k h g z = c d * g z)
        ==> (!c'. dirichlet_character m c' /\
                  (!j. coprime(j,n) ==> c j = c' j)
                  ==> g IN cusp_forms_character k m c') /\
            (~(?c'. dirichlet_character m c' /\
                    !j. coprime(j,n) ==> c j = c' j)
             ==> !z. z IN upper_halfplane ==> g z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `m:num`; `c:num->complex`; `G:int^2^2->bool`;
    `g:complex->complex`] MODULAR_FORMS_CHARACTER_INDUCED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `c':num->complex` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN
  UNDISCH_TAC `g IN cusp_forms k G` THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN SIMP_TAC[]);;

let MODULAR_FORMS_CHARACTER_PROJECTION_INDUCED = prove
 (`!k n m c g.
        ~(n = 0) /\ m divides n /\ dirichlet_character n c /\
        g IN modular_forms k (congruence_subgroup_1 m)
        ==> (!c'. dirichlet_character m c' /\
                  (!j. coprime(j,n) ==> c j = c' j)
                  ==> (\z. inv(Cx(&(phi n))) *
                           vsum {d | d < n /\ coprime(d,n)}
                                (\d. cnj(c d) * diamond_operator m k d g z))
                      IN modular_forms_character k m c') /\
            (~(?c'. dirichlet_character m c' /\
                    !j. coprime(j,n) ==> c j = c' j)
             ==> !z. z IN upper_halfplane
                     ==> inv(Cx(&(phi n))) *
                         vsum {d | d < n /\ coprime(d,n)}
                              (\d. cnj(c d) * diamond_operator m k d g z) =
                         Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `n:num`; `m:num`; `c:num->complex`; `congruence_subgroup_1 m`;
    `\z. inv(Cx(&(phi n))) *
         vsum {d | d < n /\ coprime(d,n)}
              (\d. cnj(c d) * diamond_operator m k d g z)`]
   MODULAR_FORMS_CHARACTER_INDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_REDUCED_RESIDUES] THEN X_GEN_TAC `d:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
  MAP_EVERY X_GEN_TAC [`h:int^2^2`; `z:complex`; `e:num`] THEN STRIP_TAC THEN
  SIMP_TAC[MODULAR_SLASH_CMUL; MODULAR_SLASH_VSUM;
           FINITE_REDUCED_RESIDUES] THEN
  REWRITE_TAC[ETA_AX] THEN
  TRANS_TAC EQ_TRANS
   `inv(Cx(&(phi n))) *
    vsum {d | d < n /\ coprime(d,n)}
         (\d. c e * (\j. cnj(c j) * diamond_operator m k j g z)
                    ((e * d) MOD n))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `modular_slash k h (diamond_operator m k d g) z =
      diamond_operator m k ((e * d) MOD n) g z /\
      cnj(c d) = c e * cnj(c((e * d) MOD n))`
     (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [ALL_TAC; REWRITE_TAC[COMPLEX_MUL_AC]] THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `diamond_operator m k (e * d) g z` THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`m:num`; `k:int`; `e:num`; `d:num`;
                      `g:complex->complex`; `z:complex`]
          DIAMOND_OPERATOR_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC DIAMOND_OPERATOR_INVARIANT THEN ASM_REWRITE_TAC[];
          UNDISCH_TAC `(&e:int == (h:int^2^2)$2$2) (mod &m)` THEN
          CONV_TAC INTEGER_RULE];
        AP_THM_TAC THEN MATCH_MP_TAC DIAMOND_OPERATOR_CONG THEN
        MP_TAC(SPECL [`e * d:num`; `n:num`] CONG_MOD) THEN
        UNDISCH_TAC `m divides n` THEN CONV_TAC NUMBER_RULE];
      SUBGOAL_THEN `c((e * d) MOD n):complex = c e * c d` SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `(c:num->complex)(e * d)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
          ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]];
        ALL_TAC] THEN
      REWRITE_TAC[CNJ_MUL] THEN
      MP_TAC(SPECL [`n:num`; `c:num->complex`; `e:num`]
        DIRICHLET_CHARACTER_MUL_CNJ) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]; CONV_TAC COMPLEX_RING]];
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_REDUCED_RESIDUES] THEN
    MP_TAC(ISPECL
     [`n:num`; `e:num`; `\j. cnj(c j) * diamond_operator m k j g z`]
     VSUM_REDUCED_RESIDUES_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

let CUSP_FORMS_CHARACTER_PROJECTION_INDUCED = prove
 (`!k n m c g.
        ~(n = 0) /\ m divides n /\ dirichlet_character n c /\
        g IN cusp_forms k (congruence_subgroup_1 m)
        ==> (!c'. dirichlet_character m c' /\
                  (!j. coprime(j,n) ==> c j = c' j)
                  ==> (\z. inv(Cx(&(phi n))) *
                           vsum {d | d < n /\ coprime(d,n)}
                                (\d. cnj(c d) * diamond_operator m k d g z))
                      IN cusp_forms_character k m c') /\
            (~(?c'. dirichlet_character m c' /\
                    !j. coprime(j,n) ==> c j = c' j)
             ==> !z. z IN upper_halfplane
                     ==> inv(Cx(&(phi n))) *
                         vsum {d | d < n /\ coprime(d,n)}
                              (\d. cnj(c d) * diamond_operator m k d g z) =
                         Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `m:num`; `c:num->complex`; `g:complex->complex`]
   MODULAR_FORMS_CHARACTER_PROJECTION_INDUCED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> p') ==> p /\ q ==> p' /\ q`) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `c':num->complex` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[CUSP_FORMS_CHARACTER_ALT; IN_INTER] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
  REWRITE_TAC[FINITE_REDUCED_RESIDUES] THEN X_GEN_TAC `d:num` THEN
  DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_CMUL THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS]);;

(* ------------------------------------------------------------------------- *)
(* A sum over primes p of functions v p (p z), v p a form on Gamma_1(n DIV   *)
(* p), has vanishing q-coefficients at the indices that are divisible by     *)
(* none of the primes.                                                       *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_VSUM_DILATION_EQ_0 = prove
 (`!k n s (v:num->complex->complex) m.
        FINITE s /\
        (!p. p IN s
             ==> ~(p = 0) /\ p divides n /\
                 v p IN modular_forms k (congruence_subgroup_1 (n DIV p))) /\
        (!p. p IN s ==> ~(p divides m))
        ==> qcoefficient (&1) (\z. vsum s (\p. v p (Cx(&p) * z))) m = Cx(&0)`,
  GEN_TAC THEN GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN
  GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0] THEN
  SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!r. ~(r = 0) /\ r divides n /\
        (v:num->complex->complex) r IN
        modular_forms k (congruence_subgroup_1 (n DIV r))
        ==> (\z. v r (Cx(&r) * z)) IN
            modular_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `n = n DIV r * r` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`;
    `\z. (v:num->complex->complex) p (Cx(&p) * z)`;
    `\z. vsum s (\p. (v:num->complex->complex) p (Cx(&p) * z))`; `m:num`]
   QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_FORMS_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `r:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 (n DIV p)`; `p:num`;
    `(v:num->complex->complex) p`; `m:num`]
   QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

(* ------------------------------------------------------------------------- *)
(* Forms with distinct characters are linearly independent (for an indexed   *)
(* family), and the character of a form that is not 0 is unique. Traces      *)
(* between levels of Gamma_1: let p and q be coprime and r a finite set of   *)
(* representatives of the cosets of Gamma_1(b q p) in Gamma_1(b q). The sum  *)
(* over x in r of the slashes by x maps the cusp forms of level b p to cusp  *)
(* forms of level b, and it maps f(q z), f of level b p, to g(q z) with g    *)
(* the sum of the slashes of f by the conjugates of the x.                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CHARACTER_INDEPENDENT_GEN = prove
 (`!k n (c:A->num->complex) u s.
        ~(n = 0) /\ FINITE s /\
        (!i. i IN s
             ==> dirichlet_character n (c i) /\
                 u i IN modular_forms_character k n (c i)) /\
        (!i j. i IN s /\ j IN s /\ c i = c j ==> i = j) /\
        (!z. z IN upper_halfplane ==> vsum s (\i. u i z) = Cx(&0))
        ==> !i z. i IN s /\ z IN upper_halfplane ==> u i z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "u") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "sum"))))) THEN
  MAP_EVERY X_GEN_TAC [`i:A`; `z:complex`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum s (\j:A. inv(Cx(&(phi n))) *
                  vsum {d | d < n /\ coprime(d,n)}
                       (\d. cnj((c:A->num->complex) i d) *
                            diamond_operator n k d
                              ((u:A->complex->complex) j) z))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `vsum s (\j:A. if j = i then (u:A->complex->complex) i z
                    else vec 0)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[VSUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:int`; `n:num`; `(c:A->num->complex) i`; `(c:A->num->complex) j`;
      `(u:A->complex->complex) j`; `z:complex`]
     MODULAR_FORMS_CHARACTER_PROJECTION_EQ) THEN
    ANTS_TAC THENL
     [USE_THEN "u" (fun th ->
        ASM_REWRITE_TAC[MATCH_MP th (ASSUME `(i:A) IN s`);
                        MATCH_MP th (ASSUME `(j:A) IN s`)]);
      DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `j:A = i` THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; ASSUME `FINITE(s:A->bool)`] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o rand o lhs o snd) THEN
  ASM_REWRITE_TAC[FINITE_REDUCED_RESIDUES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; ASSUME `FINITE(s:A->bool)`] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  TRANS_TAC EQ_TRANS
   `diamond_operator n k d
     (\z. vsum s (\j:A. (u:A->complex->complex) j z)) z` THEN
  CONJ_TAC THENL
   [SIMP_TAC[DIAMOND_OPERATOR_VSUM; ASSUME `FINITE(s:A->bool)`];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `diamond_operator n k d (\z. Cx(&0)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIAMOND_OPERATOR_EQ THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sum" ACCEPT_TAC;
    REWRITE_TAC[DIAMOND_OPERATOR_0]]);;

let MODULAR_FORMS_CHARACTER_UNIQUE = prove
 (`!k n c c' f.
        ~(n = 0) /\ dirichlet_character n c /\ dirichlet_character n c' /\
        f IN modular_forms_character k n c /\
        f IN modular_forms_character k n c' /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> c = c'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `n:num`; `c:num->complex`; `c':num->complex`;
    `f:complex->complex`; `f:complex->complex`]
   MODULAR_FORMS_CHARACTER_DISTINCT) THEN
  ASM_REWRITE_TAC[]);;

let CUSP_FORMS_TRACE_CONGRUENCE_SUBGROUP_1_COPRIME = prove
 (`!k b p q r f.
        coprime(p,q) /\ FINITE r /\
        r SUBSET congruence_subgroup_1 (b * q) /\
        (!g. g IN congruence_subgroup_1 (b * q)
             ==> ?!x. x IN r /\
                      g IN right_coset modular_group
                             (congruence_subgroup_1 ((b * q) * p)) x) /\
        f IN cusp_forms k (congruence_subgroup_1 (b * p))
        ==> (\z. vsum r (\x. modular_slash k x f z)) IN
            cusp_forms k (congruence_subgroup_1 b)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_TRACE_GEN THEN
  EXISTS_TAC `congruence_subgroup_1 (b * p)` THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                  CONGRUENCE_SUBGROUP_1_SUBSET] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MATCH_MP_TAC CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_COPRIME THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

let CUSP_FORMS_TRACE_DILATION_CONGRUENCE_SUBGROUP_1 = prove
 (`!k b p q r f.
        coprime(p,q) /\ ~(q = 0) /\ FINITE r /\
        r SUBSET congruence_subgroup_1 (b * q) /\
        (!g. g IN congruence_subgroup_1 (b * q)
             ==> ?!x. x IN r /\
                      g IN right_coset modular_group
                             (congruence_subgroup_1 ((b * q) * p)) x) /\
        f IN cusp_forms k (congruence_subgroup_1 (b * p))
        ==> (\z. vsum r (\x. modular_slash k
                               (ring_mat2 (x$1$1) (&q * x$1$2)
                                          (x$2$1 div &q) (x$2$2)) f z)) IN
            cusp_forms k (congruence_subgroup_1 b) /\
            !z. z IN upper_halfplane
                ==> vsum r (\x. modular_slash k x (\z. f(Cx(&q) * z)) z) =
                    vsum r (\x. modular_slash k
                                  (ring_mat2 (x$1$1) (&q * x$1$2)
                                             (x$2$1 div &q) (x$2$2)) f
                                  (Cx(&q) * z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `p:num`; `q:num`; `r:int^2^2->bool`]
    CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c = \x:int^2^2. ring_mat2 (x$1$1) (&q * x$1$2)
                              (x$2$1 div &q) (x$2$2):int^2^2` THEN
  SUBGOAL_THEN
   `!x:int^2^2. ring_mat2 (x$1$1) (&q * x$1$2) (x$2$1 div &q) (x$2$2) =
                (c:int^2^2->int^2^2) x`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "inj"))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:int`; `congruence_subgroup_1 b`; `congruence_subgroup_1 (b * p)`;
      `IMAGE (c:int^2^2->int^2^2) r`; `f:complex->complex`]
     CUSP_FORMS_TRACE_GEN) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; FINITE_IMAGE;
                 CONGRUENCE_SUBGROUP_1_SUBSET] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "inj" ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN congruence_subgroup_1 (b * q) /\
    (c:int^2^2->int^2^2) x IN congruence_subgroup_1 b`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (x:int^2^2) = &1 /\
    ring_matrix_det integer_ring ((c:int^2^2->int^2^2) x) = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN
    ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k
      (ring_matrix_mul integer_ring (ring_mat2 (&q) (&0) (&0) (&1)) x)
      f z` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:int`; `ring_mat2 (&q) (&0) (&0) (&1):int^2^2`; `x:int^2^2`;
      `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2;
                    INT_MUL_RID; INT_MUL_RZERO; INT_SUB_RZERO;
                    INT_OF_NUM_LT; LT_NZ; INT_LT_01] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (ring_mat2 (&q) (&0) (&0) (&1)) x =
    ring_matrix_mul integer_ring ((c:int^2^2->int^2^2) x)
                                 (ring_mat2 (&q) (&0) (&0) (&1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(x:int^2^2) IN congruence_subgroup_1 (b * q)` THEN
    EXPAND_TAC "c" THEN SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                IN_CONGRUENCE_SUBGROUP_1_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b0:int`; `c0:int`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `c0 div &q * &q = c0` MP_TAC THENL
     [REWRITE_TAC[INT_MUL_DIV_EQ] THEN
      UNDISCH_TAC `(&b * &q:int) divides c0` THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `(c:int^2^2->int^2^2) x`;
    `ring_mat2 (&q) (&0) (&0) (&1):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2;
                  INT_MUL_RID; INT_MUL_RZERO; INT_SUB_RZERO;
                  INT_OF_NUM_LT; LT_NZ; INT_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* Forms of two levels. Every element of Gamma_1(gcd(m,n)) is the product of *)
(* an element of Gamma_1(m) and an element of Gamma_1(n), so the forms of    *)
(* level m that are also forms of level n are the forms of level gcd(m,n).   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_1_GCD = prove
 (`!k m n f.
        (!g z. g IN congruence_subgroup_1 m /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN congruence_subgroup_1 (gcd(m,n)) /\
                  z IN upper_halfplane
                  ==> modular_slash k g f z = f z`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`] GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(m:num,n)`,`b:num`) THEN GEN_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `p * b:num = b * p /\ q * b:num = b * q`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m") (LABEL_TAC "n")) THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `p:num`; `q:num`; `g:int^2^2`]
    CONGRUENCE_SUBGROUP_1_COPRIME_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(g:int^2^2) IN group_carrier modular_group /\
    (h:int^2^2) IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(g:int^2^2) IN congruence_subgroup_1 b`;
      `(h:int^2^2) IN congruence_subgroup_1 (b * q)`] THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  ABBREV_TAC `x:int^2^2 = group_div modular_group g h` THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN congruence_subgroup_1 (b * p) /\
    x IN group_carrier modular_group /\
    g = group_mul modular_group x h`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[GROUP_DIV_IN_CONGRUENCE_SUBGROUP_1; GROUP_DIV] THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`((h:int^2^2)$2$1 == (g:int^2^2)$2$1) (mod &(b * p))`;
        `((h:int^2^2)$2$2 == (g:int^2^2)$2$2) (mod &(b * p))`] THEN
      CONV_TAC INTEGER_RULE;
      EXPAND_TAC "x" THEN REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR] THEN
  TRANS_TAC EQ_TRANS `modular_slash k h f z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(h:int^2^2) IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
      REPEAT STRIP_TAC THEN USE_THEN "m" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    USE_THEN "n" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_INTER = prove
 (`!k m n. modular_forms k (congruence_subgroup_1 m) INTER
           modular_forms k (congruence_subgroup_1 n) =
           modular_forms k (congruence_subgroup_1 (gcd(m,n)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_MODULAR_FORMS] THEN
    X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_1_GCD THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_MONO THEN
    CONV_TAC NUMBER_RULE]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_1_INTER = prove
 (`!k m n. cusp_forms k (congruence_subgroup_1 m) INTER
           cusp_forms k (congruence_subgroup_1 n) =
           cusp_forms k (congruence_subgroup_1 (gcd(m,n)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_CUSP_FORMS] THEN
    X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_1_GCD THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THEN
    MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Forms on Gamma_0(4): a function with the period 1 that is invariant under *)
(* the slash by the matrix with the rows (1,0), (4,1) and by -I is invariant *)
(* under Gamma_0(4), and the conditions at the cusps are three conditions.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_INVARIANT_CONGRUENCE_SUBGROUP_0_4 = prove
 (`!k f. (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
         (!z. z IN upper_halfplane
              ==> modular_slash k (ring_mat2 (&1) (&0) (&4) (&1)) f z = f z) /\
         (!z. z IN upper_halfplane
              ==> modular_slash k (ring_mat2 (-- &1) (&0) (&0) (-- &1)) f z =
                  f z)
         ==> !g z. g IN congruence_subgroup_0 4 /\ z IN upper_halfplane
                   ==> modular_slash k g f z = f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM CONGRUENCE_SUBGROUP_0_4_GENERATED] THEN
  MATCH_MP_TAC MODULAR_SLASH_INVARIANT_SUBGROUP_GENERATED THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_SLASH_T]);;

let MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_4 = prove
 (`!k f. f IN modular_forms k (congruence_subgroup_0 4) <=>
         f holomorphic_on upper_halfplane /\
         (!g z. g IN congruence_subgroup_0 4 /\ z IN upper_halfplane
                ==> modular_slash k g f z = f z) /\
         (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity) /\
         (?B. eventually (\z. norm(modular_slash k sl2_s f z) <= B)
                         at_im_posinfinity) /\
         (?B. eventually
               (\z. norm(modular_slash k (ring_mat2 (&1) (&0) (&2) (&1)) f z)
                    <= B)
               at_im_posinfinity)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_0 4`;
    `{group_id modular_group, sl2_s, ring_mat2 (&1) (&0) (&2) (&1)}`;
    `f:complex->complex`] MODULAR_FORMS_CUSP_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GROUP_ID;
                  MODULAR_GROUP_GENERATORS; IN_MODULAR_GROUP_MAT2] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `g:int^2^2` THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONGRUENCE_SUBGROUP_0_4_CUSPS) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `r:int^2^2`; `j:int`] THEN
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`x:int^2^2`; `r:int^2^2`; `ring_mat2 (&1) j (&0) (&1):int^2^2`] THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; RING_MAT2_COMPONENT]];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; MODULAR_GROUP_ID;
                MODULAR_SLASH_ID; ETA_AX]]);;

let CUSP_FORMS_CONGRUENCE_SUBGROUP_0_4 = prove
 (`!k f. f IN cusp_forms k (congruence_subgroup_0 4) <=>
         f holomorphic_on upper_halfplane /\
         (!g z. g IN congruence_subgroup_0 4 /\ z IN upper_halfplane
                ==> modular_slash k g f z = f z) /\
         (f --> Cx(&0)) at_im_posinfinity /\
         (modular_slash k sl2_s f --> Cx(&0)) at_im_posinfinity /\
         (modular_slash k (ring_mat2 (&1) (&0) (&2) (&1)) f --> Cx(&0))
         at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_0 4`;
    `{group_id modular_group, sl2_s, ring_mat2 (&1) (&0) (&2) (&1)}`;
    `f:complex->complex`] CUSP_FORMS_CUSP_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GROUP_ID;
                  MODULAR_GROUP_GENERATORS; IN_MODULAR_GROUP_MAT2] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `g:int^2^2` THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONGRUENCE_SUBGROUP_0_4_CUSPS) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `r:int^2^2`; `j:int`] THEN
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`x:int^2^2`; `r:int^2^2`; `ring_mat2 (&1) j (&0) (&1):int^2^2`] THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; RING_MAT2_COMPONENT]];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; MODULAR_GROUP_ID;
                MODULAR_SLASH_ID; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* More on sums over the residues coprime to n: the pairs (u,v) with         *)
(* u v == e (mod n), e coprime to n, are the graph of a bijection of these   *)
(* residues; and if the sums of c(u) x(u) vanish for all characters c mod r  *)
(* other than the principal one, then x is constant on the residues coprime  *)
(* to r.                                                                     *)
(* ------------------------------------------------------------------------- *)

let VSUM_REDUCED_RESIDUES_INVERSES = prove
 (`!n e (f:num->real^N) g.
        coprime(e,n) /\
        (!u v. u < n /\ v < n /\ (u * v == e) (mod n) ==> f u = g v)
        ==> vsum {u | u < n /\ coprime(u,n)} f =
            vsum {v | v < n /\ coprime(v,n)} g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  REPEAT(EXISTS_TAC `\u. (e * inverse_mod n u) MOD n`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!u. u < n /\ coprime(u,n)
        ==> (e * inverse_mod n u) MOD n < n /\
            (u * (e * inverse_mod n u) MOD n == e) (mod n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `u:num < n` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN
    MP_TAC(SPECL [`e * inverse_mod n u`; `n:num`] CONG_MOD) THEN
    MP_TAC(SPECL [`n:num`; `u:num`] INVERSE_MOD_RMUL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u < n /\ v < n /\ coprime(u,n) /\ (u * v == e) (mod n)
          ==> coprime(v,n) /\ (e * inverse_mod n v) MOD n = u`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`((u:num) * v == e) (mod n)`; `coprime(e:num,n)`] THEN
      CONV_TAC NUMBER_RULE;
      DISCH_TAC] THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(v * (e * inverse_mod n v) MOD n == e) (mod n)`;
      `((u:num) * v == e) (mod n)`; `coprime(v:num,n)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`u:num`; `(e * inverse_mod n u) MOD n`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let DIRICHLET_CHARACTER_SUMS_EQ_0_IMP_EQ = prove
 (`!r (x:num->complex) v w.
        v < r /\ w < r /\ coprime(v,r) /\ coprime(w,r) /\
        (!c. dirichlet_character r c /\ ~(c = chi_0 r)
             ==> vsum {u | u < r /\ coprime(u,r)} (\u. c u * x u) = Cx(&0))
        ==> x v = x w`,
  let lemma = prove
   (`!r (x:num->complex) w.
          w < r /\ coprime(w,r)
          ==> vsum {c | dirichlet_character r c}
                (\c. cnj(c w) *
                     vsum {u | u < r /\ coprime(u,r)} (\u. c u * x u)) =
              Cx(&(phi r)) * x w`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`w:num`; `1`; `r:num`] CONG_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w':num`) THEN
    SUBGOAL_THEN
     `!c. dirichlet_character r c ==> cnj(c w) = (c:num->complex) w'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(c:num->complex) w * c w' = Cx(&1)` ASSUME_TAC THENL
       [ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL; DIRICHLET_CHARACTER_CONG;
                      DIRICHLET_CHARACTER_EQ_1];
        ALL_TAC] THEN
      MP_TAC(SPECL [`r:num`; `c:num->complex`; `w:num`]
        DIRICHLET_CHARACTER_MUL_CNJ) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `(c:num->complex) w * c w' = Cx(&1)` THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ] THEN REAL_ARITH_TAC;
        UNDISCH_TAC `(c:num->complex) w * c w' = Cx(&1)` THEN
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {c | dirichlet_character r c}
        (\c. vsum {u | u < r /\ coprime(u,r)}
               (\u. (x:num->complex) u * c(w' * u)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_REDUCED_RESIDUES] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
      REWRITE_TAC[COMPLEX_MUL_AC];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; FINITE_REDUCED_RESIDUES] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS] THEN
    SUBGOAL_THEN `1 <= r` ASSUME_TAC THENL
     [UNDISCH_TAC `w:num < r` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS] THEN
    TRANS_TAC EQ_TRANS
     `vsum {u | u < r /\ coprime(u,r)}
        (\u. if u = w then (x:num->complex) w * Cx(&(phi r))
             else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(w' * u == 1) (mod r) <=> u = w` SUBST1_TAC THENL
       [EQ_TAC THENL
         [DISCH_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
          EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `(w * w' == 1) (mod r)` THEN
          UNDISCH_TAC `(w' * u == 1) (mod r)` THEN CONV_TAC NUMBER_RULE;
          DISCH_THEN SUBST1_TAC THEN
          UNDISCH_TAC `(w * w' == 1) (mod r)` THEN CONV_TAC NUMBER_RULE];
        COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
      REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[COMPLEX_MUL_SYM]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w < r /\ coprime(w,r)
        ==> Cx(&(phi r)) * (x:num->complex) w =
            vsum {u | u < r /\ coprime(u,r)} (\u. chi_0 r u * x u)`
  MP_TAC THENL
   [X_GEN_TAC `y:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:num`; `x:num->complex`; `y:num`] lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `vsum {c | dirichlet_character r c}
        (\c. if c = chi_0 r
             then cnj(chi_0 r y) *
                  vsum {u | u < r /\ coprime(u,r)}
                       (\u. chi_0 r u * (x:num->complex) u)
             else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM; DIRICHLET_CHARACTER_CHI_0] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [chi_0] THEN
      ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `v:num` th) THEN
                       MP_TAC(SPEC `w:num` th)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx(&(phi r)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0] THEN
    UNDISCH_TAC `v:num < r` THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`vsum {u | u < r /\ coprime(u,r)}
                 (\u. chi_0 r u * (x:num->complex) u)`,`s:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A function that transforms under Gamma_0(n) with a Dirichlet character    *)
(* mod n is invariant under Gamma_1(n).                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1 = prove
 (`!n k c f.
        ~(n = 0) /\ dirichlet_character n c /\
        (!x z. x IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash k x f z =
                   c(num_of_int(x$2$2 rem &n)) * f z)
        ==> !x z. x IN congruence_subgroup_1 n /\ z IN upper_halfplane
                  ==> modular_slash k x f z = f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:int^2^2) IN congruence_subgroup_0 n` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONGRUENCE_SUBGROUPS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(c:num->complex)(num_of_int((x:int^2^2)$2$2 rem &n)) =
                Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  TRANS_TAC EQ_TRANS `(c:num->complex) 1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:int^2^2) IN congruence_subgroup_1 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]]);;
