(* ========================================================================= *)
(* Modular forms for subgroups of finite index of the modular group: cusps,  *)
(* the general slash, trace and norm, the Sturm bound, finite dimension.     *)
(*                                                                           *)
(* Throughout, G is a subgroup of finite index of the modular group, which   *)
(* is written                                                                *)
(*                                                                           *)
(*   G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)     *)
(*                                                                           *)
(* with the cosets of Library/grouptheory.ml: group_cosets modular_group G   *)
(* is the set of the right cosets right_coset modular_group G x = G x, and   *)
(* y IN right_coset modular_group G x says that y = g x for some g in G      *)
(* (RIGHT_COSET_AS_IMAGE). Nothing here refers to particular subgroups, and  *)
(* several statements need less than a subgroup of finite index.             *)
(*                                                                           *)
(* One constant is defined: for g in the modular group,                      *)
(*                                                                           *)
(*   modular_cusp_width G g = the least n >= 1 such that g T^n g^-1 is in G, *)
(*                                                                           *)
(* where T^n = ring_mat2 (&1) (&n) (&0) (&1) (MODULAR_GROUP_POW_T) and       *)
(* g x g^-1 is group_conjugation modular_group g x. For f invariant under G  *)
(* the function modular_slash k g f has the period modular_cusp_width G g.   *)
(* (If -T^n is in g^-1 G g and T^n is not, an "irregular cusp", this is      *)
(* twice the width of the cusp in the geometric sense.)                      *)
(*                                                                           *)
(* Cosets and widths:                                                        *)
(*   MODULAR_COSET_REPRESENTATIVES_EXIST: there is a finite set r of         *)
(*     representatives of the right cosets of G in the modular group: every  *)
(*     x of the group lies in right_coset modular_group G y for exactly one  *)
(*     y in r. This condition on r, with r inside the group, is the          *)
(*     hypothesis "r is a set of representatives" of all later statements.   *)
(*     It is the case of the modular group of the theorems on                *)
(*     representatives of the cosets of a subgroup h of any group, which are *)
(*     in Library/grouptheory.ml (existence, the splitting of the condition  *)
(*     into existence and injectivity, r has as many elements as there are   *)
(*     cosets, exactly one element of r lies in h, two sets of               *)
(*     representatives correspond to each other) and in                      *)
(*     Library/symmetric_group.ml (right multiplication by an element of the *)
(*     group permutes r up to left factors in h).                            *)
(*   MODULAR_CUSP_WIDTH_POS, MODULAR_CUSP_WIDTH_LE_INDEX,                    *)
(*   MODULAR_CUSP_WIDTH, MODULAR_CUSP_WIDTH_DIVIDES, _DIVIDES_NUM: the width *)
(*     is at least 1 and at most the index, and g T^n g^-1 is in G iff the   *)
(*     width divides n, for every integer n (by                              *)
(*     GROUP_POW_IN_SUBGROUP_FINITE_INDEX of Library/grouptheory.ml: some    *)
(*     power x^n with 1 <= n <= index lies in a subgroup of finite index,    *)
(*     and SUBGROUP_OF_INTEGER_GROUP: the subgroups of the integers are the  *)
(*     sets of the multiples of a number d).                                 *)
(*   MODULAR_CUSP_WIDTH_MUL, MODULAR_CUSP_WIDTH_MUL_TRANSLATION: the width   *)
(*     is the same for g' g h with g' in G and h in the stabilizer of        *)
(*     infinity, that is, h in the modular group with h$2$1 = &0 (these are  *)
(*     the matrices T^n and -T^n: MODULAR_GROUP_UPPER_TRIANGULAR of          *)
(*     Modular/modular_action.ml); in particular for g' g T^n.               *)
(*   MODULAR_CUSP_WIDTH_LEVEL_ONE, _EQ_1, _ID, _ID_EQ_1, _CONJUGATE: the     *)
(*     width is 1 for the modular group itself, and in general it is 1 iff   *)
(*     g T g^-1 is in G; T^n is in G iff the width at the identity divides   *)
(*     n, so this width is 1 iff T is in G; the width of the conjugate       *)
(*     subgroup g^-1 G g at h is the width of G at g h.                      *)
(*                                                                           *)
(* Forms and cusps:                                                          *)
(*   MODULAR_SLASH_MODULAR_FORMS, MODULAR_SLASH_CUSP_FORMS: the general      *)
(*     slash. If h is an integer matrix of positive determinant and for      *)
(*     every g' in G' there is g in G with h g' = g h, then                  *)
(*     modular_slash k h maps modular_forms k G into modular_forms k G' and  *)
(*     cusp forms into cusp forms (G is any set of matrices and G' any       *)
(*     subset of the modular group).                                         *)
(*   MODULAR_SLASH_MODULAR_FORMS_CONJUGATE,                                  *)
(*   MODULAR_SLASH_CUSP_FORMS_CONJUGATE:                                     *)
(*     for g in the modular group, modular_slash k g maps the forms for G to *)
(*     forms for the conjugate subgroup g^-1 G g, which is IMAGE             *)
(*     (group_conjugation modular_group (group_inv modular_group g)) G and   *)
(*     again a subgroup of the same index                                    *)
(*     (SUBGROUP_OF_IMAGE_GROUP_CONJUGATION, and                             *)
(*     CARD_EQ_GROUP_COSETS_CONJUGATION of Library/grouptheory.ml).          *)
(*   MODULAR_FORMS_CUSP_REPRESENTATIVES, CUSP_FORMS_CUSP_REPRESENTATIVES:    *)
(*     the conditions at the cusps need only be checked on a set s such      *)
(*     that every element of the modular group is g' x h with g' in G, x in  *)
(*     s and h in the stabilizer of infinity.                                *)
(*   MODULAR_FORMS_QSERIES_CUSP, MODULAR_FORMS_LIMIT_CUSP,                   *)
(*   CUSP_FORMS_QCOEFFICIENT_CUSPS: for f in modular_forms k G and g in the  *)
(*     modular group, with w = modular_cusp_width G g, modular_slash k g f   *)
(*     is on the upper half-plane the sum of the series of the               *)
(*     qcoefficient (&w) (modular_slash k g f) n * nome (&w) z pow n, it     *)
(*     tends to the coefficient of index 0 at +i oo, and f is a cusp form    *)
(*     iff this coefficient is 0 for every g. MODULAR_FORMS_QSERIES_PERIOD   *)
(*     is the expansion in nome (&n) for any n >= 1 with g T^n g^-1 in G,    *)
(*     and MODULAR_FORMS_QSERIES_WIDTH is the expansion of f itself.         *)
(*                                                                           *)
(* Trace and norm, for a finite set r of representatives of the cosets G x:  *)
(*   MODULAR_FORMS_TRACE, CUSP_FORMS_TRACE: the sum over x in r of the       *)
(*     modular_slash k x f is a modular form (a cusp form) of level one;     *)
(*   MODULAR_FORMS_NORM: their product is a modular form of weight           *)
(*     k * &(CARD r) and level one;                                          *)
(*   MODULAR_FORMS_TRACE_UNIQUE, MODULAR_FORMS_NORM_UNIQUE: on the upper     *)
(*     half-plane both do not depend on r;                                   *)
(*   MODULAR_SLASH_CPRODUCT_EQ_0: the product vanishes on the upper          *)
(*     half-plane iff f does.                                                *)
(*   The theorems named _GEN are the same from G' to G, for subgroups        *)
(*   G' SUBSET G of the modular group and r representing the cosets G' x     *)
(*   inside G.                                                               *)
(*                                                                           *)
(* Consequences, with the index m = CARD(group_cosets modular_group G):      *)
(*   MODULAR_FORMS_NEGATIVE_WEIGHT_GEN, MODULAR_FORMS_WEIGHT_ZERO_GEN,       *)
(*   CUSP_FORMS_WEIGHT_ZERO_GEN: forms of negative weight vanish, forms of   *)
(*     weight 0 are constant, and cusp forms of weight 0 vanish.             *)
(*   MODULAR_FORMS_STURM, MODULAR_FORMS_STURM_EQ: the Sturm bound. If T is   *)
(*     in G, a form f of weight k with qcoefficient (&1) f n = 0 for all n   *)
(*     such that 12 n <= k m vanishes on the upper half-plane.               *)
(*     MODULAR_FORMS_STURM_GEN, MODULAR_FORMS_STURM_EQ_GEN: the same without *)
(*     T in G, for the coefficients of the expansion of f in nome (&w),      *)
(*     w = modular_cusp_width G (group_id modular_group).                    *)
(*   MODULAR_FORMS_MODULE_DIMENSION_BOUND,                                   *)
(*   FINITE_FREE_MODULE_MODULAR_FORMS_MODULE,                                *)
(*   MODULAR_FORMS_MODULE_FINITE_DIMENSION,                                  *)
(*   CUSP_FORMS_MODULE_FINITE_DIMENSION: modular_forms_module k G is a       *)
(*     finite free module over complex_ring for every integer k, of          *)
(*     dimension at most d whenever k m < 12 d, so at most (k m) DIV 12 + 1  *)
(*     for a natural number k; cusp_forms_module k G is finite free of at    *)
(*     most the same dimension. The first d coefficients of the expansion    *)
(*     at +i oo are a module monomorphism into                               *)
(*     free_module complex_ring {n | n < d} as soon as k m < 12 d            *)
(*     (MODULE_MONOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS, _GEN).              *)
(*                                                                           *)
(* More on representatives of cosets:                                        *)
(*   MODULAR_SUBGROUP_COSET_REPRESENTATIVES_EXIST: finite sets of            *)
(*     representatives exist for the cosets G' x in G, for subgroups         *)
(*     G' SUBSET G of the modular group with G' of finite index.             *)
(*   MODULAR_COSET_REPRESENTATIVES_IMAGE,                                    *)
(*   MODULAR_COSET_REPRESENTATIVES_LMUL:                                     *)
(*     sets of representatives of the cosets G y in a set D of integer       *)
(*     matrices are carried along by a bijection p of D onto a set D' that   *)
(*     turns left multiplication by G into left multiplication by G          *)
(*     (p (g y) = g' (p y)), for example by left multiplication with an      *)
(*     element x of the modular group that normalizes G.                     *)
(*                                                                           *)
(* Growth, for G of finite index:                                            *)
(*   MODULAR_FORMS_TAIL_BOUND_CUSP: at every cusp a form differs from the    *)
(*     constant term of its expansion by O(exp(-2 pi y / w)), w the width,   *)
(*     uniformly on Im z >= b for every b > 0.                               *)
(*   MODULAR_SLASH_FUNDAMENTAL_DOMAIN_COSETS: for a function f that is       *)
(*     invariant under G and every z in the upper half-plane,                *)
(*     f z = ((f | x) | h) z for some x in a given set of representatives of *)
(*     the cosets G x and some h in the modular group with h z in the        *)
(*     fundamental domain (for any subset G of the modular group).           *)
(*   CUSP_FORMS_EXPONENTIAL_DECAY_CUSP, CUSP_FORMS_MUL_BOUNDED_GEN,          *)
(*   CUSP_FORMS_NORM_POW_2_BOUNDED_GEN: a cusp form f for G is               *)
(*     O(exp(-2 pi y / w)) at every cusp, w the width; so |f| |g| y^k is     *)
(*     bounded on the upper half-plane for a cusp form f and a modular form  *)
(*     g of integer weight k for G, and in particular |f|^2 y^k is bounded.  *)
(*   MODULAR_FORMS_GROWTH_GEN: a modular form of weight k >= 0 satisfies     *)
(*     |f(z)| <= C max(1, y^-k).                                             *)
(*   MODULAR_FORMS_QCOEFFICIENT_BOUND_GEN,                                   *)
(*   CUSP_FORMS_QCOEFFICIENT_BOUND_GEN: if T is in G then |a(m)| <= C m^k    *)
(*     for m >= 1, and |a(m)|^2 <= C m^k for cusp forms (Hecke), by Cauchy's *)
(*     inequality on the line Im z = 1 / m.                                  *)
(*                                                                           *)
(* Double cosets, for a subgroup G of the modular group and an integer       *)
(* matrix h:                                                                 *)
(*   MODULAR_SUBGROUP_INTER_CONJUGATE, MODULAR_DOUBLE_COSET_REPRESENTATIVES, *)
(*   MODULAR_DOUBLE_COSET_TRACE: the g in G with h g = g' h for some g' in   *)
(*     G form a subgroup K (the intersection of G with h^-1 G h); if G h G   *)
(*     is the disjoint union of the cosets G y, y in s, the y are g h (q y)  *)
(*     with representatives q y of the cosets of K in G, and for h of        *)
(*     positive determinant the sum of the f | y is the trace from K to G of *)
(*     f | h, for every function f that is invariant under G.                *)
(*   MODULAR_FORMS_DOUBLE_COSET, CUSP_FORMS_DOUBLE_COSET: for h of positive  *)
(*     determinant and a finite s as above, f |-> sum of the f | y maps the  *)
(*     forms (the cusp forms) for G to themselves.                           *)
(*                                                                           *)
(* The general facts used here are in earlier files. Library/grouptheory.ml  *)
(* has the theorems on representatives of cosets (IN_RIGHT_COSET_EQ and      *)
(* RIGHT_COSET_REPRESENTATIVES_EXIST, _ALT, _IMAGE, _CARD, _IN_SUBGROUP,     *)
(* _BIJECTION), GROUP_POW_IN_SUBGROUP_FINITE_INDEX, and the theorems on the  *)
(* cosets of a conjugate subgroup (CARD_EQ_GROUP_COSETS_CONJUGATION with its *)
(* two corollaries FINITE_GROUP_COSETS_CONJUGATION and                       *)
(* CARD_GROUP_COSETS_CONJUGATION); Library/symmetric_group.ml has            *)
(* RIGHT_COSET_REPRESENTATIVES_PERMUTES.                                     *)
(* Multivariate/periodic_holomorphic.ml has EVENTUALLY_BOUNDED_CPRODUCT,     *)
(* QSERIES_BOUNDED_DIV_NOME_POW and NOME_POW_NUM. Modular/modular_group.ml   *)
(* has the translations as the powers of sl2_t                               *)
(* (GROUP_HOMOMORPHISM_MODULAR_TRANSLATION, MODULAR_GROUP_ZPOW_T,            *)
(* MODULAR_GROUP_POW_T) and MODULAR_GROUP_MUL_CONJUGATION_INV.               *)
(* Modular/modular_forms.ml has the lemmas on the slash operator: finite     *)
(* products, functions vanishing after a slash, the slash by two matrices of *)
(* the same coset G x for a function that is invariant under G               *)
(* (MODULAR_SLASH_CPRODUCT, MODULAR_SLASH_EQ_0, MODULAR_SLASH_RIGHT_COSET,   *)
(* MODULAR_SLASH_MUL_MUL_INVARIANT), and the slash by an upper triangular    *)
(* integer matrix h of positive determinant (h$2$1 = &0), which keeps        *)
(* boundedness and limits at +i oo                                           *)
(* (EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR_GEN,                   *)
(* LIM_MODULAR_SLASH_UPPER_TRIANGULAR_GEN).                                  *)
(*                                                                           *)
(* Method. For x in a set r of representatives and g in the modular group,   *)
(* x g = g' p(x) with g' in G and p a permutation of r, so that slashing by  *)
(* g permutes the functions modular_slash k x f; hence their sum and their   *)
(* product are invariant. The product N, of weight k m, is the norm of f.    *)
(* The holomorphic functions on the upper half-plane have no zero divisors   *)
(* (HOLOMORPHIC_FUNCTION_ENTIRE_PRODUCT), so N vanishes only if f does, and  *)
(* the statements on negative weight, on weight 0 (through the norm of       *)
(* f - f(i)) and the Sturm bound follow from those of level one in           *)
(* Modular/level_one.ml. For the Sturm bound, w of the factors of N are the  *)
(* translates f(z + j), j < w, the other factors are bounded at +i oo, and   *)
(* nome (&w) z pow w = nome (&1) z; so if the expansion of f in nome (&w)    *)
(* starts at the index n, then N / nome (&1) z pow n is bounded at +i oo     *)
(* (MODULAR_FORMS_NORM_ORDER) and the expansion of N starts at n as well     *)
(* (QSERIES_BOUNDED_DIV_NOME_POW). The conditions at the cusps for the       *)
(* general slash come from HECKE_MATRICES_EXISTS of Modular/hecke.ml: h x is *)
(* y m with y in the modular group and m upper triangular.                   *)
(* ========================================================================= *)

needs "Modular/hecke.ml";;
needs "Modular/modular_spaces.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Two more facts about groups: the subgroups of the integers are the sets   *)
(* of the multiples of a number d (compare SUBGROUP_OF_CYCLIC_GROUP_EXPLICIT *)
(* of Library/grouptheory.ml, on the subgroups of a cyclic group), and a     *)
(* conjugate of a subgroup is a subgroup (this is a clause of                *)
(* GROUP_ACTION_IMAGE_CONJUGATION_SUBGROUPS of Library/grouptheory.ml, by    *)
(* which conjugation acts on the set of subgroups).                          *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_INTEGER_GROUP = prove
 (`!s. s subgroup_of integer_group <=> ?d. s = {n | &d divides n}`,
  GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    REWRITE_TAC[subgroup_of; INTEGER_GROUP; SUBSET_UNIV; IN_ELIM_THM] THEN
    CONV_TAC INTEGER_RULE] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[INTEGER_GROUP; SUBSET_UNIV] THEN STRIP_TAC THEN
  ASM_CASES_TAC `s = {&0:int}` THENL
   [EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. 1 <= n /\ &n IN (s:int->bool)` MP_TAC THENL
   [SUBGOAL_THEN `?x:int. x IN s /\ ~(x = &0)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `num_of_int(abs x)` THEN
    SUBGOAL_THEN `&(num_of_int(abs x)):int = abs x` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_ABS] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:num` THEN
  SUBGOAL_THEN `!q:int. q * &d IN s` ASSUME_TAC THENL
   [X_GEN_TAC `q:int` THEN
    MP_TAC(ISPECL [`integer_group`; `s:int->bool`; `&d:int`; `q:int`]
      IN_SUBGROUP_ZPOW) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `n:int` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`n:int`; `&d:int`] INT_DIVISION) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    SUBGOAL_THEN `n rem &d IN (s:int->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `n rem &d = n + --(n div &d * &d)` SUBST1_TAC THENL
       [ASM_INT_ARITH_TAC; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(n rem &d)`) THEN
    SUBGOAL_THEN `&(num_of_int(n rem &d)):int = n rem &d` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE] THEN
    ASM_INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:int` SUBST1_TAC) THEN
    ONCE_REWRITE_TAC[INT_MUL_SYM] THEN ASM_REWRITE_TAC[]]);;

let SUBGROUP_OF_IMAGE_GROUP_CONJUGATION = prove
 (`!G h a:A.
        h subgroup_of G /\ a IN group_carrier G
        ==> IMAGE (group_conjugation G a) h subgroup_of G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `G:A group` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the cosets of a subgroup of finite index of the        *)
(* modular group: there is a finite set of them, with as many elements as    *)
(* there are cosets, and one of its elements can be taken in the subgroup.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_COSET_REPRESENTATIVES_EXIST = prove
 (`!G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
       ==> ?r. FINITE r /\ CARD r = CARD(group_cosets modular_group G) /\
               r SUBSET group_carrier modular_group /\
               !g. g IN group_carrier modular_group
                   ==> ?!x. x IN r /\ g IN right_coset modular_group G x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `r:int^2^2->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `r:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_CARD) THEN
  ASM_SIMP_TAC[]);;

let MODULAR_COSET_REPRESENTATIVES_LEMMA = prove
 (`!G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
       ==> ?r x. FINITE r /\ CARD r = CARD(group_cosets modular_group G) /\
                 r SUBSET group_carrier modular_group /\
                 (!g. g IN group_carrier modular_group
                      ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
                 x IN r /\ x IN G`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:int^2^2->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `r:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The width of a cusp: modular_cusp_width G g is the least n >= 1 such      *)
(* that g T^n g^-1 is in G. For a subgroup G of finite index the integers n  *)
(* with g T^n g^-1 in G are a subgroup of the integers that contains some    *)
(* n with 1 <= n <= index, hence the multiples of the width.                 *)
(* ------------------------------------------------------------------------- *)

let modular_cusp_width = new_definition
 `modular_cusp_width (G:int^2^2->bool) (g:int^2^2) =
        minimal n. 1 <= n /\
                   group_conjugation modular_group g
                     (ring_mat2 (&1) (&n) (&0) (&1)) IN G`;;

let MODULAR_TRANSLATION_CONJUGATION_IN_SUBGROUP = prove
 (`!G g. G subgroup_of modular_group /\ g IN group_carrier modular_group
         ==> ?d. !n. group_conjugation modular_group g
                       (ring_mat2 (&1) n (&0) (&1)) IN G <=>
                     &d divides n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_group`; `modular_group`;
    `group_conjugation modular_group g o (\n. ring_mat2 (&1) n (&0) (&1))`;
    `G:int^2^2->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `modular_group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULAR_TRANSLATION;
                 GROUP_HOMOMORPHISM_CONJUGATION];
    REWRITE_TAC[SUBGROUP_OF_INTEGER_GROUP; INTEGER_GROUP; IN_UNIV; o_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM]]);;

let MODULAR_CUSP_WIDTH_LEMMA = prove
 (`!G g n.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        g IN group_carrier modular_group
        ==> 1 <= modular_cusp_width G g /\
            modular_cusp_width G g <= CARD(group_cosets modular_group G) /\
            (group_conjugation modular_group g
               (ring_mat2 (&1) n (&0) (&1)) IN G <=>
             &(modular_cusp_width G g) divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`]
    MODULAR_TRANSLATION_CONJUGATION_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  MP_TAC(ISPECL
   [`modular_group`; `G:int^2^2->bool`;
    `group_conjugation modular_group g sl2_t`]
   GROUP_POW_IN_SUBGROUP_FINITE_INDEX) THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; MODULAR_GROUP_GENERATORS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d divides m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `g:int^2^2`]
      GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`sl2_t`; `m:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_GROUP_POW_T] THEN
    DISCH_TAC THEN REWRITE_TAC[num_divides] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0) /\ d <= m` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_CASES_TAC `d = 0` THENL
     [UNDISCH_TAC `d divides m` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_cusp_width G g = d` SUBST1_TAC THENL
   [REWRITE_TAC[modular_cusp_width] THEN MATCH_MP_TAC MINIMAL_UNIQUE THEN
    ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_REFL] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o MATCH_MP DIVIDES_LE)) THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let MODULAR_CUSP_WIDTH_POS = prove
 (`!G g. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         g IN group_carrier modular_group
         ==> 1 <= modular_cusp_width G g`,
  MESON_TAC[MODULAR_CUSP_WIDTH_LEMMA]);;

let MODULAR_CUSP_WIDTH_LE_INDEX = prove
 (`!G g. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         g IN group_carrier modular_group
         ==> modular_cusp_width G g <= CARD(group_cosets modular_group G)`,
  MESON_TAC[MODULAR_CUSP_WIDTH_LEMMA]);;

let MODULAR_CUSP_WIDTH_DIVIDES = prove
 (`!G g n.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        g IN group_carrier modular_group
        ==> (group_conjugation modular_group g
               (ring_mat2 (&1) n (&0) (&1)) IN G <=>
             &(modular_cusp_width G g) divides n)`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_LEMMA]);;

let MODULAR_CUSP_WIDTH_DIVIDES_NUM = prove
 (`!G g n.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        g IN group_carrier modular_group
        ==> (group_conjugation modular_group g
               (ring_mat2 (&1) (&n) (&0) (&1)) IN G <=>
             modular_cusp_width G g divides n)`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_DIVIDES; num_divides]);;

let MODULAR_CUSP_WIDTH = prove
 (`!G g. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         g IN group_carrier modular_group
         ==> group_conjugation modular_group g
               (ring_mat2 (&1) (&(modular_cusp_width G g)) (&0) (&1)) IN G`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_DIVIDES_NUM; DIVIDES_REFL]);;

let MODULAR_CUSP_WIDTH_LEVEL_ONE = prove
 (`!g. g IN group_carrier modular_group
       ==> modular_cusp_width (group_carrier modular_group) g = 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_cusp_width] THEN
  MATCH_MP_TAC MINIMAL_UNIQUE THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; MODULAR_GROUP_TRANSLATION; LE_REFL] THEN
  ARITH_TAC);;

let MODULAR_CUSP_WIDTH_EQ_1 = prove
 (`!G g. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         g IN group_carrier modular_group
         ==> (modular_cusp_width G g = 1 <=>
              group_conjugation modular_group g sl2_t IN G)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[sl2_t; MODULAR_CUSP_WIDTH_DIVIDES_NUM; DIVIDES_ONE]);;

let MODULAR_CUSP_WIDTH_ID = prove
 (`!G n. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
         ==> (ring_mat2 (&1) n (&0) (&1) IN G <=>
              &(modular_cusp_width G (group_id modular_group)) divides n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `group_id modular_group`; `n:int`]
    MODULAR_CUSP_WIDTH_DIVIDES) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_CONJUGATION_BY_ID;
               MODULAR_GROUP_TRANSLATION]);;

let MODULAR_CUSP_WIDTH_ID_EQ_1 = prove
 (`!G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
       ==> (modular_cusp_width G (group_id modular_group) = 1 <=>
            sl2_t IN G)`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_EQ_1; GROUP_ID; GROUP_CONJUGATION_BY_ID;
           MODULAR_GROUP_GENERATORS]);;

let MODULAR_CUSP_WIDTH_MUL = prove
 (`!G g g' h.
        G subgroup_of modular_group /\ g' IN G /\
        g IN group_carrier modular_group /\
        h IN group_carrier modular_group /\ h$2$1 = &0
        ==> modular_cusp_width G
             (group_mul modular_group g' (group_mul modular_group g h)) =
            modular_cusp_width G g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_cusp_width] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `g' IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `t:int^2^2 = ring_mat2 (&1) (&n) (&0) (&1)` THEN
  SUBGOAL_THEN `t IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation modular_group
      (group_mul modular_group g' (group_mul modular_group g h)) t =
    group_conjugation modular_group g'
      (group_conjugation modular_group g t)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION; GROUP_MUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF] THEN
    EXPAND_TAC "t" THEN
    UNDISCH_TAC `(h:int^2^2)$2$1 = &0` THEN
    UNDISCH_TAC `h IN group_carrier modular_group` THEN
    SPEC_TAC(`h:int^2^2`,`h:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT; IN_MODULAR_GROUP_MAT2;
                MODULAR_GROUP; RING_MAT2_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_EQ_1]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`modular_group`; `G:int^2^2->bool`; `group_inv modular_group g'`;
        `group_conjugation modular_group g'
          (group_conjugation modular_group g t)`]
       IN_SUBGROUP_CONJUGATION) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_CONJUGATION_LINV;
                   GROUP_CONJUGATION];
      MATCH_MP_TAC IN_SUBGROUP_CONJUGATION THEN ASM_REWRITE_TAC[]]]);;

let MODULAR_CUSP_WIDTH_MUL_TRANSLATION = prove
 (`!G g g' n.
        G subgroup_of modular_group /\ g' IN G /\
        g IN group_carrier modular_group
        ==> modular_cusp_width G
             (group_mul modular_group g'
               (group_mul modular_group g (ring_mat2 (&1) n (&0) (&1)))) =
            modular_cusp_width G g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_CUSP_WIDTH_MUL THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; RING_MAT2_COMPONENT]);;

let MODULAR_CUSP_WIDTH_CONJUGATE = prove
 (`!G g h.
        G SUBSET group_carrier modular_group /\
        g IN group_carrier modular_group /\
        h IN group_carrier modular_group
        ==> modular_cusp_width
             (IMAGE (group_conjugation modular_group
                      (group_inv modular_group g)) G) h =
            modular_cusp_width G (group_mul modular_group g h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_cusp_width] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[IN_IMAGE_GROUP_CONJUGATION; GROUP_CONJUGATION; GROUP_INV;
               MODULAR_GROUP_TRANSLATION; GROUP_INV_INV;
               GROUP_CONJUGATION_CONJUGATION]);;

(* ------------------------------------------------------------------------- *)
(* The general slash. For an integer matrix h of positive determinant and    *)
(* g in the modular group, h g = g' m with g' in the modular group and m     *)
(* upper triangular (HECKE_MATRICES_EXISTS), so the slash by h keeps the     *)
(* conditions at the cusps; and if for every g' in G' there is g in G with   *)
(* h g' = g h, it maps functions invariant under G to functions invariant    *)
(* under G'. For h in the modular group this gives the forms for the         *)
(* conjugate subgroup h^-1 G h.                                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_SLASH_UPPER_TRIANGULAR = prove
 (`!k h g f.
        &0 < ring_matrix_det integer_ring h /\
        g IN group_carrier modular_group
        ==> ?g' a b d.
                g' IN group_carrier modular_group /\ &0 < a /\ &0 < d /\
                !z. z IN upper_halfplane
                    ==> modular_slash k g (modular_slash k h f) z =
                        modular_slash k (ring_mat2 a b (&0) d)
                                        (modular_slash k g' f) z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = num_of_int(ring_matrix_det integer_ring (h:int^2^2))` THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (h:int^2^2) = &n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `ring_matrix_mul integer_ring (h:int^2^2) (g:int^2^2)`]
   HECKE_MATRICES_EXISTS) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN ANTS_TAC THENL
   [UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g':int^2^2`; `m:int^2^2`] THEN
  REWRITE_TAC[IN_HECKE_MATRICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `d:num`
      STRIP_ASSUME_TAC))) ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`g':int^2^2`; `&a:int`; `&b:int`; `&d:int`] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
  REPEAT(CONJ_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN EXPAND_TAC "n" THEN
    UNDISCH_TAC `a * d = n:num` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC;
    ALL_TAC]) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(lhand(concl th)))) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (g:int^2^2) /\
    &0 < ring_matrix_det integer_ring (g':int^2^2) /\
    &0 < ring_matrix_det integer_ring (m:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM
     `ring_matrix_det integer_ring:int^2^2->int`) THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
    UNDISCH_TAC `g' IN group_carrier modular_group` THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    ASM_SIMP_TAC[IN_MODULAR_GROUP; INT_MUL_LID; INT_MUL_RID; INT_LT_01] THEN
    REPEAT DISCH_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL] THEN ASM_REWRITE_TAC[]]);;

let EVENTUALLY_BOUNDED_MODULAR_SLASH_SLASH = prove
 (`!k h f.
        &0 < ring_matrix_det integer_ring h /\
        (!g. g IN group_carrier modular_group
             ==> ?B. eventually (\z. norm(modular_slash k g f z) <= B)
                                at_im_posinfinity)
        ==> !g. g IN group_carrier modular_group
                ==> ?B. eventually
                         (\z. norm(modular_slash k g (modular_slash k h f) z)
                              <= B)
                         at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `h:int^2^2`; `g:int^2^2`; `f:complex->complex`]
    MODULAR_SLASH_SLASH_UPPER_TRIANGULAR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g':int^2^2`; `a:int`; `b:int`; `d:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `modular_slash k g (modular_slash k h f)`;
    `modular_slash k (ring_mat2 a b (&0) d) (modular_slash k g' f)`]
   EVENTUALLY_BOUNDED_EQ) THEN
  ANTS_TAC THENL
   [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR THEN
    ASM_SIMP_TAC[]]);;

let LIM_NULL_MODULAR_SLASH_SLASH = prove
 (`!k h f.
        &0 < ring_matrix_det integer_ring h /\
        (!g. g IN group_carrier modular_group
             ==> (modular_slash k g f --> Cx(&0)) at_im_posinfinity)
        ==> !g. g IN group_carrier modular_group
                ==> (modular_slash k g (modular_slash k h f) --> Cx(&0))
                    at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `h:int^2^2`; `g:int^2^2`; `f:complex->complex`]
    MODULAR_SLASH_SLASH_UPPER_TRIANGULAR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g':int^2^2`; `a:int`; `b:int`; `d:int`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `modular_slash k (ring_mat2 a b (&0) d) (modular_slash k g' f)` THEN
  CONJ_TAC THENL
   [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:int`; `a:int`; `b:int`; `d:int`; `modular_slash k g' f`; `Cx(&0)`]
     LIM_MODULAR_SLASH_UPPER_TRIANGULAR) THEN
    ASM_SIMP_TAC[complex_div; COMPLEX_MUL_LZERO]]);;

let MODULAR_SLASH_INVARIANT_SLASH = prove
 (`!k G G' h f.
        &0 < ring_matrix_det integer_ring h /\
        G' SUBSET group_carrier modular_group /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g' z. g' IN G' /\ z IN upper_halfplane
                   ==> modular_slash k g' (modular_slash k h f) z =
                       modular_slash k h f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_MODULAR_GROUP] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`g':int^2^2`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?g:int^2^2. g IN G /\
                ring_matrix_mul integer_ring (h:int^2^2) (g':int^2^2) =
                ring_matrix_mul integer_ring g h`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (g':int^2^2) = &1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (g:int^2^2) = &1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM
     `ring_matrix_det integer_ring:int^2^2->int`) THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_RID] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM INT_MUL_LID] THEN
    REWRITE_TAC[INT_EQ_MUL_RCANCEL] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `h:int^2^2`; `g':int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `h:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let MODULAR_SLASH_MODULAR_FORMS = prove
 (`!k G G' h f.
        &0 < ring_matrix_det integer_ring h /\
        G' SUBSET group_carrier modular_group /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h) /\
        f IN modular_forms k G
        ==> modular_slash k h f IN modular_forms k G'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MODULAR_SLASH];
    MATCH_MP_TAC MODULAR_SLASH_INVARIANT_SLASH THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_SLASH THEN
    ASM_REWRITE_TAC[]]);;

let MODULAR_SLASH_CUSP_FORMS = prove
 (`!k G G' h f.
        &0 < ring_matrix_det integer_ring h /\
        G' SUBSET group_carrier modular_group /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h) /\
        f IN cusp_forms k G
        ==> modular_slash k h f IN cusp_forms k G'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_FORMS] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MODULAR_SLASH];
    MATCH_MP_TAC MODULAR_SLASH_INVARIANT_SLASH THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LIM_NULL_MODULAR_SLASH_SLASH THEN
    ASM_REWRITE_TAC[]]);;

let MODULAR_SLASH_MODULAR_FORMS_CONJUGATE = prove
 (`!k G g f.
        G SUBSET group_carrier modular_group /\
        g IN group_carrier modular_group /\ f IN modular_forms k G
        ==> modular_slash k g f IN
            modular_forms k
             (IMAGE (group_conjugation modular_group
                      (group_inv modular_group g)) G)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[IMAGE_GROUP_CONJUGATION_SUBSET; GROUP_INV] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:int^2^2` THEN
    DISCH_TAC THEN EXISTS_TAC `x:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_GROUP_MUL_CONJUGATION_INV THEN ASM SET_TAC[]]);;

let MODULAR_SLASH_CUSP_FORMS_CONJUGATE = prove
 (`!k G g f.
        G SUBSET group_carrier modular_group /\
        g IN group_carrier modular_group /\ f IN cusp_forms k G
        ==> modular_slash k g f IN
            cusp_forms k
             (IMAGE (group_conjugation modular_group
                      (group_inv modular_group g)) G)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[IMAGE_GROUP_CONJUGATION_SUBSET; GROUP_INV] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:int^2^2` THEN
    DISCH_TAC THEN EXISTS_TAC `x:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_GROUP_MUL_CONJUGATION_INV THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The conditions at the cusps on representatives: it is enough to check     *)
(* them on a set s such that every element of the modular group is g' x h    *)
(* with g' in G, x in s and h in the stabilizer of infinity (h$2$1 = &0).    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CUSP_REPRESENTATIVES = prove
 (`!k G s f.
        G SUBSET group_carrier modular_group /\
        s SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?g' x h.
                     g' IN G /\ x IN s /\
                     h IN group_carrier modular_group /\ h$2$1 = &0 /\
                     g = group_mul modular_group g'
                          (group_mul modular_group x h))
        ==> (f IN modular_forms k G <=>
             f holomorphic_on upper_halfplane /\
             (!g z. g IN G /\ z IN upper_halfplane
                    ==> modular_slash k g f z = f z) /\
             (!x. x IN s
                  ==> ?B. eventually (\z. norm(modular_slash k x f z) <= B)
                                     at_im_posinfinity))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "*"))) THEN
  REWRITE_TAC[IN_MODULAR_FORMS] THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "*" (MP_TAC o SPEC `g:int^2^2`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g':int^2^2`; `x:int^2^2`; `h:int^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`; `modular_slash k g f`;
    `modular_slash k h (modular_slash k x f)`]
   EVENTUALLY_BOUNDED_EQ) THEN
  ANTS_TAC THENL
   [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_SLASH_MUL_MUL_INVARIANT THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR_GEN THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `h IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]]);;

let CUSP_FORMS_CUSP_REPRESENTATIVES = prove
 (`!k G s f.
        G SUBSET group_carrier modular_group /\
        s SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?g' x h.
                     g' IN G /\ x IN s /\
                     h IN group_carrier modular_group /\ h$2$1 = &0 /\
                     g = group_mul modular_group g'
                          (group_mul modular_group x h))
        ==> (f IN cusp_forms k G <=>
             f holomorphic_on upper_halfplane /\
             (!g z. g IN G /\ z IN upper_halfplane
                    ==> modular_slash k g f z = f z) /\
             (!x. x IN s
                  ==> (modular_slash k x f --> Cx(&0)) at_im_posinfinity))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "*"))) THEN
  REWRITE_TAC[IN_CUSP_FORMS] THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "*" (MP_TAC o SPEC `g:int^2^2`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g':int^2^2`; `x:int^2^2`; `h:int^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `modular_slash k h (modular_slash k x f)` THEN
  CONJ_TAC THENL
   [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULAR_SLASH_MUL_MUL_INVARIANT THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:int`; `h:int^2^2`; `modular_slash k x f`; `Cx(&0)`]
     LIM_MODULAR_SLASH_UPPER_TRIANGULAR_GEN) THEN
    ASM_SIMP_TAC[complex_div; COMPLEX_MUL_LZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `h IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]]);;

(* ------------------------------------------------------------------------- *)
(* Expansions at the cusps. If g T^n g^-1 is in G, then modular_slash k g f  *)
(* has the period n for f invariant under G, and for a form f it is the sum  *)
(* of a series in nome (&n); in particular for n the width of the cusp.      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_PERIODIC = prove
 (`!k G f g n z.
        G SUBSET group_carrier modular_group /\
        (!g' w. g' IN G /\ w IN upper_halfplane
                ==> modular_slash k g' f w = f w) /\
        g IN group_carrier modular_group /\
        group_conjugation modular_group g (ring_mat2 (&1) n (&0) (&1)) IN G /\
        z IN upper_halfplane
        ==> modular_slash k g f (z + Cx(real_of_int n)) =
            modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MODULAR_SLASH_TRANSLATION] THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL_MODULAR; MODULAR_GROUP_TRANSLATION] THEN
  MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; GROUP_MUL; MODULAR_GROUP_TRANSLATION] THEN
  UNDISCH_TAC
   `group_conjugation modular_group g (ring_mat2 (&1) n (&0) (&1)) IN G` THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_MUL_ASSOC; GROUP_INV;
               MODULAR_GROUP_TRANSLATION]);;

let MODULAR_FORMS_QSERIES_PERIOD = prove
 (`!k G f g n.
        G SUBSET group_carrier modular_group /\ f IN modular_forms k G /\
        g IN group_carrier modular_group /\ ~(n = 0) /\
        group_conjugation modular_group g
          (ring_mat2 (&1) (&n) (&0) (&1)) IN G
        ==> !z. z IN upper_halfplane
                ==> ((\i. qcoefficient (&n) (modular_slash k g f) i *
                          nome (&n) z pow i)
                     sums modular_slash k g f z) (from 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM upper_halfplane] THEN
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`;
      `&n:int`; `z:complex`] MODULAR_SLASH_PERIODIC) THEN
    ASM_REWRITE_TAC[int_of_num_th]]);;

let MODULAR_FORMS_QSERIES_CUSP = prove
 (`!k G f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN group_carrier modular_group
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&(modular_cusp_width G g))
                                       (modular_slash k g f) n *
                          nome (&(modular_cusp_width G g)) z pow n)
                     sums modular_slash k g f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_QSERIES_PERIOD THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; MODULAR_CUSP_WIDTH] THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let MODULAR_FORMS_LIMIT_CUSP = prove
 (`!k G f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN group_carrier modular_group
        ==> (modular_slash k g f -->
             qcoefficient (&(modular_cusp_width G g)) (modular_slash k g f) 0)
            at_im_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QSERIES_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`&(modular_cusp_width G g):real`; `&0`] THEN
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; REAL_OF_NUM_LT] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC MODULAR_FORMS_QSERIES_CUSP THEN ASM_REWRITE_TAC[]]);;

let CUSP_FORMS_QCOEFFICIENT_CUSPS = prove
 (`!k G f.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
        ==> (f IN cusp_forms k G <=>
             f IN modular_forms k G /\
             !g. g IN group_carrier modular_group
                 ==> qcoefficient (&(modular_cusp_width G g))
                                  (modular_slash k g f) 0 = Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
    EXISTS_TAC `modular_slash k g f` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_LIMIT_CUSP THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `f IN cusp_forms k G` THEN
      REWRITE_TAC[IN_CUSP_FORMS] THEN ASM_SIMP_TAC[]];
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
    REWRITE_TAC[IN_CUSP_FORMS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`]
     MODULAR_FORMS_LIMIT_CUSP) THEN
    ASM_SIMP_TAC[]]);;

let MODULAR_FORMS_QSERIES_WIDTH = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ f IN modular_forms k G
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient
                           (&(modular_cusp_width G (group_id modular_group)))
                           f n *
                          nome
                           (&(modular_cusp_width G (group_id modular_group)))
                           z pow n)
                     sums f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `f:complex->complex`;
    `group_id modular_group`] MODULAR_FORMS_QSERIES_CUSP) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  REWRITE_TAC[MODULAR_GROUP_ID; MODULAR_SLASH_ID]);;

let QCOEFFICIENT_MODULAR_FORMS_WIDTH = prove
 (`!k G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
         ==> (!f1 f2 n.
                f1 IN modular_forms k G /\ f2 IN modular_forms k G
                ==> qcoefficient
                     (&(modular_cusp_width G (group_id modular_group)))
                     (\z. f1 z + f2 z) n =
                    qcoefficient
                     (&(modular_cusp_width G (group_id modular_group)))
                     f1 n +
                    qcoefficient
                     (&(modular_cusp_width G (group_id modular_group)))
                     f2 n) /\
             (!f1 f2 n.
                f1 IN modular_forms k G /\ f2 IN modular_forms k G
                ==> qcoefficient
                     (&(modular_cusp_width G (group_id modular_group)))
                     (\z. f1 z - f2 z) n =
                    qcoefficient
                     (&(modular_cusp_width G (group_id modular_group)))
                     f1 n -
                    qcoefficient
                     (&(modular_cusp_width G (group_id modular_group)))
                     f2 n) /\
             (!c f n.
                f IN modular_forms k G
                ==> qcoefficient
                     (&(modular_cusp_width G (group_id modular_group)))
                     (\z. c * f z) n =
                    c * qcoefficient
                         (&(modular_cusp_width G (group_id modular_group)))
                         f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w = modular_cusp_width G (group_id modular_group)` THEN
  SUBGOAL_THEN `&0 < &w` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN EXPAND_TAC "w" THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `group_id modular_group`]
      MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN modular_forms k G
        ==> !z. &0 < Im z
                ==> ((\n. qcoefficient (&w) f n * nome (&w) z pow n)
                     sums f z) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN EXPAND_TAC "w" THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
      MODULAR_FORMS_QSERIES_WIDTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THENL
   [MATCH_MP_TAC QCOEFFICIENT_ADD THEN
    MAP_EVERY EXISTS_TAC
     [`qcoefficient (&w) f1`; `qcoefficient (&w) f2`; `&0`; `&0`];
    MATCH_MP_TAC QCOEFFICIENT_SUB THEN
    MAP_EVERY EXISTS_TAC
     [`qcoefficient (&w) f1`; `qcoefficient (&w) f2`; `&0`; `&0`];
    MATCH_MP_TAC QCOEFFICIENT_CMUL THEN
    MAP_EVERY EXISTS_TAC [`qcoefficient (&w) f`; `&0`]] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Trace and norm. Let G' SUBSET G be subgroups of the modular group and r   *)
(* a finite set of representatives of the cosets G' x in G. The slash by an  *)
(* element of G permutes the functions modular_slash k x f, x in r, for f    *)
(* invariant under G'; so their sum (the trace) and their product (the       *)
(* norm) are invariant under G. The theorems without _GEN are the case       *)
(* where G is the modular group.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_COSET_PERMUTES = prove
 (`!k G G' r f g.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        (!g' z. g' IN G' /\ z IN upper_halfplane
                ==> modular_slash k g' f z = f z) /\
        g IN G
        ==> ?p. p permutes r /\
                !x z. x IN r /\ z IN upper_halfplane
                      ==> modular_slash k g (modular_slash k x f) z =
                          modular_slash k (p x) f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`; `r:int^2^2->bool`; `g:int^2^2`]
   RIGHT_COSET_REPRESENTATIVES_PERMUTES) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:int^2^2->int^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `G SUBSET group_carrier modular_group /\
    G' SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\
    g IN group_carrier modular_group /\
    (p:int^2^2->int^2^2) x IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL_MODULAR] THEN
  MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `G':int^2^2->bool` THEN ASM_SIMP_TAC[]);;

let MODULAR_FORMS_TRACE_GEN = prove
 (`!k G G' r f.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE r /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        f IN modular_forms k G'
        ==> (\z. vsum r (\x. modular_slash k x f z)) IN modular_forms k G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN r ==> &0 < ring_matrix_det integer_ring x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier modular_group` MP_TAC THENL
     [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET];
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_VSUM] THEN REWRITE_TAC[ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `G':int^2^2->bool`; `r:int^2^2->bool`;
      `f:complex->complex`; `g:int^2^2`] MODULAR_SLASH_COSET_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `vsum r ((\x. modular_slash k x f z) o (p:int^2^2->int^2^2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[o_THM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_BIJECTION THEN
      RULE_ASSUM_TAC(REWRITE_RULE[PERMUTES_ALT]) THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:int`; `x:int^2^2`; `f:complex->complex`]
      EVENTUALLY_BOUNDED_MODULAR_SLASH_SLASH) THEN
    ASM_SIMP_TAC[]]);;

let CUSP_FORMS_TRACE_GEN = prove
 (`!k G G' r f.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE r /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        f IN cusp_forms k G'
        ==> (\z. vsum r (\x. modular_slash k x f z)) IN cusp_forms k G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `G':int^2^2->bool`; `r:int^2^2->bool`;
    `f:complex->complex`] MODULAR_FORMS_TRACE_GEN) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULAR_SLASH_VSUM] THEN REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `Cx(&0) = vsum r (\x:int^2^2. Cx(&0))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MP_TAC(SPECL [`k:int`; `x:int^2^2`; `f:complex->complex`]
    LIM_NULL_MODULAR_SLASH_SLASH) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  UNDISCH_TAC `f IN cusp_forms k G'` THEN SIMP_TAC[IN_CUSP_FORMS] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` MP_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET];
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]]);;

let MODULAR_FORMS_NORM_GEN = prove
 (`!k G G' r f.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE r /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        f IN modular_forms k G'
        ==> (\z. cproduct r (\x. modular_slash k x f z)) IN
            modular_forms (k * &(CARD r)) G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN r ==> &0 < ring_matrix_det integer_ring x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier modular_group` MP_TAC THENL
     [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET];
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (k * &(CARD r)) g
                (\z. cproduct r (\x. modular_slash k x f z)) z =
              cproduct r (\x. modular_slash k g (modular_slash k x f) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `g:int^2^2`; `\x:int^2^2. modular_slash k x f`;
      `r:int^2^2->bool`; `z:complex`] MODULAR_SLASH_CPRODUCT) THEN
    ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `G':int^2^2->bool`; `r:int^2^2->bool`;
      `f:complex->complex`; `g:int^2^2`] MODULAR_SLASH_COSET_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `cproduct r ((\x. modular_slash k x f z) o (p:int^2^2->int^2^2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[o_THM];
      REWRITE_TAC[cproduct] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        (MATCH_MP ITERATE_PERMUTE MONOIDAL_COMPLEX_MUL)) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`at_im_posinfinity`;
      `modular_slash (k * &(CARD(r:int^2^2->bool))) g
        (\z. cproduct r (\x. modular_slash k x f z))`;
      `\z. cproduct r (\x. modular_slash k g (modular_slash k x f) z)`]
     EVENTUALLY_BOUNDED_EQ) THEN
    ANTS_TAC THENL
     [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:int`; `x:int^2^2`; `f:complex->complex`]
      EVENTUALLY_BOUNDED_MODULAR_SLASH_SLASH) THEN
    ASM_SIMP_TAC[]]);;

let MODULAR_FORMS_TRACE = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        f IN modular_forms k G
        ==> (\z. vsum r (\x. modular_slash k x f z)) IN
            modular_forms k (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_TRACE_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET]);;

let CUSP_FORMS_TRACE = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        f IN cusp_forms k G
        ==> (\z. vsum r (\x. modular_slash k x f z)) IN
            cusp_forms k (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_TRACE_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET]);;

let MODULAR_FORMS_NORM = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        f IN modular_forms k G
        ==> (\z. cproduct r (\x. modular_slash k x f z)) IN
            modular_forms (k * &(CARD r)) (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_NORM_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Trace and norm do not depend on the set of representatives, and the norm  *)
(* vanishes on the upper half-plane only if f does (for any finite set r of  *)
(* elements of the modular group that is not empty).                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_REPRESENTATIVES_BIJECTION = prove
 (`!k G G' r r' f.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\
        r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        r' SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r' /\ g IN right_coset modular_group G' x) /\
        (!g z. g IN G' /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> ?q. IMAGE q r = r' /\
                (!x y. x IN r /\ y IN r /\ q x = q y ==> x = y) /\
                (!x z. x IN r /\ z IN upper_halfplane
                       ==> modular_slash k (q x) f z =
                           modular_slash k x f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`; `r:int^2^2->bool`; `r':int^2^2->bool`]
   RIGHT_COSET_REPRESENTATIVES_BIJECTION) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int^2^2->int^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `G':int^2^2->bool` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

let MODULAR_FORMS_TRACE_UNIQUE_GEN = prove
 (`!k G G' r r' f z.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\
        FINITE r /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        r' SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r' /\ g IN right_coset modular_group G' x) /\
        (!g w. g IN G' /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> vsum r' (\x. modular_slash k x f z) =
            vsum r (\x. modular_slash k x f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `G':int^2^2->bool`; `r:int^2^2->bool`;
    `r':int^2^2->bool`; `f:complex->complex`]
   MODULAR_SLASH_REPRESENTATIVES_BIJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[o_THM]);;

let MODULAR_FORMS_NORM_UNIQUE_GEN = prove
 (`!k G G' r r' f z.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\
        r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        r' SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r' /\ g IN right_coset modular_group G' x) /\
        (!g w. g IN G' /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> cproduct r' (\x. modular_slash k x f z) =
            cproduct r (\x. modular_slash k x f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `G':int^2^2->bool`; `r:int^2^2->bool`;
    `r':int^2^2->bool`; `f:complex->complex`]
   MODULAR_SLASH_REPRESENTATIVES_BIJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[o_THM]);;

let MODULAR_FORMS_TRACE_UNIQUE = prove
 (`!k G r r' f z.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        r' SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r' /\ g IN right_coset modular_group G x) /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> vsum r' (\x. modular_slash k x f z) =
            vsum r (\x. modular_slash k x f z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_TRACE_UNIQUE_GEN THEN
  MAP_EVERY EXISTS_TAC [`group_carrier modular_group`; `G:int^2^2->bool`] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET]);;

let MODULAR_FORMS_NORM_UNIQUE = prove
 (`!k G r r' f z.
        G subgroup_of modular_group /\
        r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        r' SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r' /\ g IN right_coset modular_group G x) /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> cproduct r' (\x. modular_slash k x f z) =
            cproduct r (\x. modular_slash k x f z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_NORM_UNIQUE_GEN THEN
  MAP_EVERY EXISTS_TAC [`group_carrier modular_group`; `G:int^2^2->bool`] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET]);;

let MODULAR_SLASH_CPRODUCT_EQ_0 = prove
 (`!k r f.
        FINITE r /\ ~(r = {}) /\ r SUBSET group_carrier modular_group /\
        f holomorphic_on upper_halfplane
        ==> ((!z. z IN upper_halfplane
                  ==> cproduct r (\x. modular_slash k x f z) = Cx(&0)) <=>
             (!z. z IN upper_halfplane ==> f z = Cx(&0)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`\x:int^2^2. modular_slash k x f`; `upper_halfplane`;
      `r:int^2^2->bool`] HOLOMORPHIC_FUNCTION_ENTIRE_PRODUCT) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x IN group_carrier modular_group` MP_TAC THENL
       [ASM SET_TAC[]; SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
      DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC MODULAR_SLASH_EQ_0 THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `x:int^2^2`] THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[modular_slash; complex_div; COMPLEX_ENTIRE] THEN
    DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Forms of negative weight vanish and forms of weight 0 are constant, by    *)
(* the same statements for the norm, which is a form of level one: for       *)
(* weight 0, the norm of f - f(i) is constant and vanishes at i.             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_NEGATIVE_WEIGHT_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        k < &0 /\ f IN modular_forms k G
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_LEMMA) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int^2^2->bool`; `x0:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `r:int^2^2->bool`; `f:complex->complex`]
    MODULAR_SLASH_CPRODUCT_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `f IN modular_forms k G` THEN
    SIMP_TAC[IN_MODULAR_FORMS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k * &(CARD(r:int^2^2->bool)):int`;
                 `\z. cproduct r (\x. modular_slash k x f z)`]
    MODULAR_FORMS_NEGATIVE_WEIGHT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `~(CARD(r:int^2^2->bool) = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MP_TAC(SPEC `CARD(r:int^2^2->bool)` INT_POS) THEN
    SPEC_TAC(`&(CARD(r:int^2^2->bool)):int`,`m:int`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (--k) * m:int` MP_TAC THENL
     [MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC; INT_ARITH_TAC];
    MATCH_MP_TAC MODULAR_FORMS_NORM THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[]]);;

let MODULAR_FORMS_WEIGHT_ZERO_GEN = prove
 (`!G f. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G)
         ==> (f IN modular_forms (&0) G <=>
              ?c. !z. z IN upper_halfplane ==> f z = c)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MATCH_MP_TAC MODULAR_FORMS_EQ THEN
    EXISTS_TAC `\z:complex. (c:complex)` THEN
    ASM_SIMP_TAC[MODULAR_FORMS_CONST; SUBGROUP_OF_IMP_SUBSET]] THEN
  DISCH_TAC THEN EXISTS_TAC `(f:complex->complex) ii` THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  ABBREV_TAC `f' = \z. (f:complex->complex) z - f ii` THEN
  SUBGOAL_THEN `!z. (f:complex->complex) z - f ii = f' z`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "f'" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `f' IN modular_forms (&0) G` ASSUME_TAC THENL
   [EXPAND_TAC "f'" THEN MATCH_MP_TAC MODULAR_FORMS_SUB THEN
    ASM_REWRITE_TAC[MODULAR_FORMS_CONST];
    ALL_TAC] THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_LEMMA) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int^2^2->bool`; `x0:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0:int`; `r:int^2^2->bool`; `f':complex->complex`]
    MODULAR_SLASH_CPRODUCT_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `f' IN modular_forms (&0) G` THEN
    SIMP_TAC[IN_MODULAR_FORMS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPECL
   [`&0:int`; `G:int^2^2->bool`; `r:int^2^2->bool`; `f':complex->complex`]
   MODULAR_FORMS_NORM) THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO; MODULAR_FORMS_WEIGHT_ZERO] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `c = Cx(&0)` (fun th -> ASM_MESON_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
  REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `x0:int^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `(f':complex->complex) ii` THEN CONJ_TAC THENL
   [UNDISCH_TAC `f' IN modular_forms (&0) G` THEN
    REWRITE_TAC[IN_MODULAR_FORMS] THEN
    ASM_SIMP_TAC[II_IN_UPPER_HALFPLANE];
    EXPAND_TAC "f'" THEN REWRITE_TAC[COMPLEX_SUB_REFL]]);;

let CUSP_FORMS_WEIGHT_ZERO_GEN = prove
 (`!G f. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G)
         ==> (f IN cusp_forms (&0) G <=>
              !z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
    ASM_SIMP_TAC[MODULAR_FORMS_WEIGHT_ZERO_GEN] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    SUBGOAL_THEN `c = Cx(&0)` (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
    EXISTS_TAC `f:complex->complex` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_EVENTUALLY THEN
      MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[];
      ASM_MESON_TAC[CUSP_FORMS_LIM_NULL]];
    DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[CUSP_FORMS_0; SUBGROUP_OF_IMP_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound. Let w be the width at the identity. The matrices T^j,    *)
(* j < w, lie in w different cosets, and the corresponding factors of the    *)
(* norm are the translates f(z + j); so if the expansion of f in nome (&w)   *)
(* starts at the index m, the norm divided by nome (&1) z pow m is bounded   *)
(* at +i oo, and its expansion starts at m as well. The bound of level one   *)
(* for the norm gives the bound for f.                                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_NORM_ORDER = prove
 (`!k G r f m.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        f IN modular_forms k G /\
        (!n. n < m
             ==> qcoefficient
                  (&(modular_cusp_width G (group_id modular_group))) f n =
                 Cx(&0))
        ==> ?B. eventually
                 (\z. norm(cproduct r (\x. modular_slash k x f z) /
                           nome (&1) z pow m) <= B)
                 at_im_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w = modular_cusp_width G (group_id modular_group)` THEN
  SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `group_id modular_group`]
      MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(r:int^2^2->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `r:int^2^2->bool`]
      RIGHT_COSET_REPRESENTATIVES_CARD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
  SUBGOAL_THEN
   `!j. ?B. eventually
             (\z. norm(f(z + Cx(&j)) / nome (&w) z pow m) <= B)
             at_im_posinfinity`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN
     `?B. eventually (\z. norm(f z / nome (&w) z pow m) <= B)
                     at_im_posinfinity`
    (X_CHOOSE_TAC `B:real`) THENL
     [MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
      MAP_EVERY EXISTS_TAC
       [`&w:real`; `\i. qcoefficient (&w) (f:complex->complex) (i + m)`;
        `&0`] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
      MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN EXPAND_TAC "w" THEN
      MATCH_MP_TAC MODULAR_FORMS_QSERIES_WIDTH THEN
      EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `B * norm(nome (&w) (Cx(&j)) pow m)` THEN
    MP_TAC(ISPECL
     [`\z. norm((f:complex->complex) z / nome (&w) z pow m) <= B`;
      `&1`; `Cx(&j)`] EVENTUALLY_AT_IM_POSINFINITY_AFFINE) THEN
    ASM_REWRITE_TAC[REAL_LT_01; COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[NOME_ADD; COMPLEX_POW_MUL; complex_div; COMPLEX_INV_MUL;
                COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
    REWRITE_TAC[REAL_MUL_ASSOC; GSYM real_div] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC REAL_LE_LDIV_EQ THEN
    REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_POW_EQ_0; NOME_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p. !j. p j IN r /\
            ring_mat2 (&1) (&j) (&0) (&1) IN right_coset modular_group G (p j)`
  (X_CHOOSE_TAC `p:num->int^2^2`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mat2 (&1) (&j) (&0) (&1):int^2^2` o
      check (fun th -> is_forall(concl th) &&
                       free_in `r:int^2^2->bool` (concl th))) THEN
    REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < w /\ j < w /\ (p:num->int^2^2) i = p j ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `&i - &j:int`] MODULAR_CUSP_WIDTH_ID) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      MAP_EVERY UNDISCH_TAC [`i:num < w`; `j:num < w`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC] THEN
    MP_TAC(SPECL [`&i:int`; `&j:int`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV
       GROUP_HOMOMORPHISM_MODULAR_TRANSLATION)) THEN
    REWRITE_TAC[INTEGER_GROUP; IN_UNIV; group_div; GSYM INT_SUB] THEN
    REWRITE_TAC[GSYM group_div] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`modular_group`; `G:int^2^2->bool`;
      `ring_mat2 (&1) (&i) (&0) (&1):int^2^2`;
      `ring_mat2 (&1) (&j) (&0) (&1):int^2^2`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `j:num` th) THEN MP_TAC(SPEC `i:num` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(p:num->int^2^2) j IN group_carrier modular_group`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `right_coset modular_group G ((p:num->int^2^2) j)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    W(MP_TAC o PART_MATCH (rand o rand) IN_RIGHT_COSET_EQ o snd) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u = IMAGE (p:num->int^2^2) {j | j < w}` THEN
  SUBGOAL_THEN `FINITE(u:int^2^2->bool) /\ u SUBSET r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `\z. cproduct r (\x. modular_slash k x f z) / nome (&1) z pow m`;
    `\z. cproduct {j | j < w} (\j. f(z + Cx(&j)) / nome (&w) z pow m) *
         cproduct (r DIFF u) (\x. modular_slash k x f z)`]
   EVENTUALLY_BOUNDED_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_CPRODUCT THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_DIFF] THEN
    X_GEN_TAC `x:int^2^2` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]] THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cproduct r (\x. modular_slash k x f z) =
    cproduct {j | j < w} (\j. f(z + Cx(&j))) *
    cproduct (r DIFF u) (\x. modular_slash k x f z)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `r = (u:int^2^2->bool) UNION (r DIFF u)` (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_UNION o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN
    ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "u" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o lhand o snd) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `modular_slash k (ring_mat2 (&1) (&j) (&0) (&1)) f z` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
      EXISTS_TAC `G:int^2^2->bool` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
      REWRITE_TAC[MODULAR_SLASH_TRANSLATION; int_of_num_th]];
    ALL_TAC] THEN
  REWRITE_TAC[complex_div] THEN
  SIMP_TAC[CPRODUCT_MUL; FINITE_NUMSEG_LT; CPRODUCT_CONST; CARD_NUMSEG_LT] THEN
  REWRITE_TAC[COMPLEX_POW_INV; COMPLEX_POW_POW] THEN
  MP_TAC(SPECL [`w:num`; `z:complex`] NOME_POW_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_POW_POW] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
   [MULT_SYM] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let MODULAR_FORMS_STURM_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\
        (!n. &12 * &n <= k * &(CARD(group_cosets modular_group G))
             ==> qcoefficient
                  (&(modular_cusp_width G (group_id modular_group))) f n =
                 Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_LEMMA) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int^2^2->bool`; `x0:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `r:int^2^2->bool`; `f:complex->complex`]
    MODULAR_SLASH_CPRODUCT_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `f IN modular_forms k G` THEN
    SIMP_TAC[IN_MODULAR_FORMS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ABBREV_TAC `m = CARD(group_cosets modular_group (G:int^2^2->bool))` THEN
  ABBREV_TAC `N = \z. cproduct r (\x. modular_slash k x f z)` THEN
  SUBGOAL_THEN
   `N IN modular_forms (k * &m) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    UNDISCH_THEN `CARD(r:int^2^2->bool) = m` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULAR_FORMS_NORM THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. cproduct r (\x. modular_slash k x f z) = (N:complex->complex) z`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "N" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_STURM THEN
  EXISTS_TAC `k * &m:int` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `N:complex->complex`; `qcoefficient (&1) N`; `&0`; `n + 1`]
   QSERIES_BOUNDED_DIV_NOME_POW) THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k * &m:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    EXPAND_TAC "N" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_FORMS_NORM_ORDER THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    TRANS_TAC INT_LE_TRANS `&12 * &n:int` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN ASM_ARITH_TAC]);;

let MODULAR_FORMS_STURM_EQ_GEN = prove
 (`!k G f f'.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ f' IN modular_forms k G /\
        (!n. &12 * &n <= k * &(CARD(group_cosets modular_group G))
             ==> qcoefficient
                  (&(modular_cusp_width G (group_id modular_group))) f n =
                 qcoefficient
                  (&(modular_cusp_width G (group_id modular_group))) f' n)
        ==> !z. z IN upper_halfplane ==> f z = f' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `\z. (f:complex->complex) z - f' z`]
   MODULAR_FORMS_STURM_GEN) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_SUB; COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`]
    QCOEFFICIENT_MODULAR_FORMS_WIDTH) THEN
  ASM_SIMP_TAC[COMPLEX_SUB_REFL]);;

let MODULAR_FORMS_STURM = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        f IN modular_forms k G /\
        (!n. &12 * &n <= k * &(CARD(group_cosets modular_group G))
             ==> qcoefficient (&1) f n = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_STURM_GEN THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
  SUBGOAL_THEN `modular_cusp_width G (group_id modular_group) = 1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULAR_CUSP_WIDTH_ID_EQ_1]; ASM_REWRITE_TAC[]]);;

let MODULAR_FORMS_STURM_EQ = prove
 (`!k G f f'.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        f IN modular_forms k G /\ f' IN modular_forms k G /\
        (!n. &12 * &n <= k * &(CARD(group_cosets modular_group G))
             ==> qcoefficient (&1) f n = qcoefficient (&1) f' n)
        ==> !z. z IN upper_halfplane ==> f z = f' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_STURM_EQ_GEN THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
  SUBGOAL_THEN `modular_cusp_width G (group_id modular_group) = 1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULAR_CUSP_WIDTH_ID_EQ_1]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite dimension. The coefficients of the expansion at +i oo are module   *)
(* homomorphisms, and by the Sturm bound the first d of them together are    *)
(* injective as soon as k m < 12 d, m the index. So the module of the forms  *)
(* of weight k is a finite free module over the complex numbers, of          *)
(* dimension at most d, and so is its submodule of the cusp forms.           *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_QCOEFFICIENT_WIDTH = prove
 (`!k G n.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
        ==> module_homomorphism complex_ring
             (modular_forms_module k G,ring_module complex_ring)
             (\f. qcoefficient
                   (&(modular_cusp_width G (group_id modular_group))) f n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              MODULAR_FORMS_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_UNIV] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[QCOEFFICIENT_RESTRICTION_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `f':complex->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&(modular_cusp_width G (group_id modular_group)))
                   (\z. (f:complex->complex) z + f' z) n` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      SIMP_TAC[RESTRICTION];
      MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`]
        QCOEFFICIENT_MODULAR_FORMS_WIDTH) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `c:complex` THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&(modular_cusp_width G (group_id modular_group)))
                   (\z. c * (f:complex->complex) z) n` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      SIMP_TAC[RESTRICTION];
      MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`]
        QCOEFFICIENT_MODULAR_FORMS_WIDTH) THEN
      ASM_SIMP_TAC[]]]);;

let MODULE_HOMOMORPHISM_QCOEFFICIENTS_WIDTH = prove
 (`!k G d.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
        ==> module_homomorphism complex_ring
             (modular_forms_module k G,free_module complex_ring {n | n < d})
             (\f. RESTRICTION {n | n < d}
                   (qcoefficient
                     (&(modular_cusp_width G (group_id modular_group))) f))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[free_module; SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `modular_forms_module k G`;
    `\n:num. ring_module complex_ring`;
    `\n (f:complex->complex).
        qcoefficient (&(modular_cusp_width G (group_id modular_group))) f n`;
    `{n:num | n < d}`]
   MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_QCOEFFICIENT_WIDTH] THEN
  REWRITE_TAC[ETA_AX]);;

let MODULE_MONOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS_GEN = prove
 (`!k G d.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        k * &(CARD(group_cosets modular_group G)) < &12 * &d
        ==> module_monomorphism complex_ring
             (modular_forms_module k G,free_module complex_ring {n | n < d})
             (\f. RESTRICTION {n | n < d}
                   (qcoefficient
                     (&(modular_cusp_width G (group_id modular_group))) f))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_GEN;
               MODULE_HOMOMORPHISM_QCOEFFICIENTS_WIDTH] THEN
  REWRITE_TAC[MODULAR_FORMS_MODULE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_GSPEC] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  X_GEN_TAC `f':complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[QCOEFFICIENT_RESTRICTION_UPPER_HALFPLANE;
              RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_STURM_EQ_GEN THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_INT_ARITH_TAC);;

let MODULE_MONOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS = prove
 (`!k G d.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        k * &(CARD(group_cosets modular_group G)) < &12 * &d
        ==> module_monomorphism complex_ring
             (modular_forms_module k G,free_module complex_ring {n | n < d})
             (\f. RESTRICTION {n | n < d} (qcoefficient (&1) f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `d:num`]
    MODULE_MONOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS_GEN) THEN
  SUBGOAL_THEN `modular_cusp_width G (group_id modular_group) = 1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULAR_CUSP_WIDTH_ID_EQ_1]; ASM_REWRITE_TAC[]]);;

let MODULAR_FORMS_MODULE_DIMENSION_BOUND = prove
 (`!k G d.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        k * &(CARD(group_cosets modular_group G)) < &12 * &d
        ==> finite_free_module complex_ring (modular_forms_module k G) /\
            module_dimension complex_ring (modular_forms_module k G) <= d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    MODULE_MONOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS_GEN) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `modular_forms_module k G`;
    `free_module complex_ring {n:num | n < d}`;
    `\f. RESTRICTION {n | n < d}
          (qcoefficient
            (&(modular_cusp_width G (group_id modular_group))) f)`]
   MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE;
               MODULE_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
               FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
               FINITE_FREE_MODULE_IMP_FINITELY_GENERATED;
               FINITE_FREE_MODULE_FREE_MODULE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[finite_free_module] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(modular_forms_module k G)`;
    `SND(modular_forms_module k G)`]
   FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[PAIR; FIELD_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let FINITE_FREE_MODULE_MODULAR_FORMS_MODULE = prove
 (`!k G. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G)
         ==> finite_free_module complex_ring (modular_forms_module k G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`;
    `num_of_int
      (abs(k * &(CARD(group_cosets modular_group (G:int^2^2->bool))))) + 1`]
   MODULAR_FORMS_MODULE_DIMENSION_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

let MODULAR_FORMS_MODULE_FINITE_DIMENSION = prove
 (`!k G. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G)
         ==> finite_free_module complex_ring (modular_forms_module (&k) G) /\
             module_dimension complex_ring (modular_forms_module (&k) G) <=
             (k * CARD(group_cosets modular_group G)) DIV 12 + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORMS_MODULE_DIMENSION_BOUND THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LT] THEN ARITH_TAC);;

let MODULE_MONOMORPHISM_CUSP_FORMS_MODULE = prove
 (`!k G. module_monomorphism complex_ring
          (cusp_forms_module k G,modular_forms_module k G) (\f. f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; CUSP_FORMS_MODULE; MODULAR_FORMS_MODULE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  SIMP_TAC[] THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:complex->complex` THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;

let CUSP_FORMS_MODULE_FINITE_DIMENSION = prove
 (`!k G. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G)
         ==> finite_free_module complex_ring (cusp_forms_module k G) /\
             module_dimension complex_ring (cusp_forms_module k G) <=
             module_dimension complex_ring (modular_forms_module k G)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `cusp_forms_module k G`; `modular_forms_module k G`;
    `\f:complex->complex. f`] MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE;
               MODULE_CUSP_FORMS_MODULE; MODULE_MONOMORPHISM_CUSP_FORMS_MODULE;
               FINITE_FREE_MODULE_IMP_FINITELY_GENERATED;
               FINITE_FREE_MODULE_MODULAR_FORMS_MODULE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[finite_free_module] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k G)`;
    `SND(cusp_forms_module k G)`] FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[PAIR; FIELD_COMPLEX_RING; MODULE_CUSP_FORMS_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* More on representatives of cosets. For subgroups G' SUBSET G of the       *)
(* modular group with G' of finite index there is a finite set of            *)
(* representatives of the cosets G' x in G. Sets of representatives of the   *)
(* cosets G y in a set D of integer matrices are carried along by a          *)
(* bijection p of D onto a set D' that turns left multiplication by G into   *)
(* left multiplication by G (p (g y) = g' (p y)): for example by left        *)
(* multiplication with an element x of the modular group that normalizes G.  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SUBGROUP_COSET_REPRESENTATIVES_EXIST = prove
 (`!G G'.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE(group_cosets modular_group G')
        ==> ?r. FINITE r /\ r SUBSET G /\
                !g. g IN G
                    ==> ?!x. x IN r /\
                             g IN right_coset modular_group G' x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`] RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:int^2^2->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`; `r:int^2^2->bool`]
   RIGHT_COSET_REPRESENTATIVES_CARD) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `G':int^2^2->bool`]
    CARD_GROUP_COSETS_TOWER) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MODULAR_COSET_REPRESENTATIVES_IMAGE = prove
 (`!G (D:int^2^2->bool) (D':int^2^2->bool) p q r.
        (!y. y IN D ==> p y IN D') /\
        (!y. y IN D' ==> q y IN D) /\
        (!y. y IN D ==> q(p y) = y) /\
        (!y. y IN D' ==> p(q y) = y) /\
        (!g y. g IN G /\ y IN D
               ==> ?g'. g' IN G /\
                        p(ring_matrix_mul integer_ring g y) =
                        ring_matrix_mul integer_ring g' (p y)) /\
        (!g y. g IN G /\ y IN D'
               ==> ?g'. g' IN G /\
                        q(ring_matrix_mul integer_ring g y) =
                        ring_matrix_mul integer_ring g' (q y)) /\
        r SUBSET D /\
        (!y. y IN D
             ==> ?!u. u IN r /\
                      ?g. g IN G /\ y = ring_matrix_mul integer_ring g u)
        ==> IMAGE p r SUBSET D' /\
            (!y. y IN D'
                 ==> ?!u. u IN IMAGE p r /\
                          ?g. g IN G /\
                              y = ring_matrix_mul integer_ring g u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D") (CONJUNCTS_THEN2
   (LABEL_TAC "D'") (CONJUNCTS_THEN2 (LABEL_TAC "QP") (CONJUNCTS_THEN2
    (LABEL_TAC "PQ") (CONJUNCTS_THEN2 (LABEL_TAC "pmul")
     (CONJUNCTS_THEN2 (LABEL_TAC "qmul") (CONJUNCTS_THEN2
       (LABEL_TAC "rD" o REWRITE_RULE[SUBSET]) (LABEL_TAC "rep")))))))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `u:int^2^2` THEN
    DISCH_TAC THEN USE_THEN "D" MATCH_MP_TAC THEN
    USE_THEN "rD" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "rep" (MP_TAC o SPEC `(q:int^2^2->int^2^2) y`) THEN
  ANTS_TAC THENL
   [USE_THEN "D'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:int^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yu")))))
   (LABEL_TAC "uniq")) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(p:int^2^2->int^2^2) u` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "pmul" (MP_TAC o SPECL [`g:int^2^2`; `u:int^2^2`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "rD" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g':int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "yu" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "PQ" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  SUBGOAL_THEN
   `!v:int^2^2.
        (?u1. v = (p:int^2^2->int^2^2) u1 /\ u1 IN r) /\
        (?g1:int^2^2.
            g1 IN G /\ (y:int^2^2) = ring_matrix_mul integer_ring g1 v)
        ==> v = p(u:int^2^2)`
   (fun th -> SMT_TAC[th]) THEN
  X_GEN_TAC `v:int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u1:int^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "v") ASSUME_TAC))
   (X_CHOOSE_THEN `g1:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yv")))) THEN
  REMOVE_THEN "v" SUBST_ALL_TAC THEN AP_TERM_TAC THEN
  USE_THEN "uniq" MATCH_MP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `g:int^2^2` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "yu" ACCEPT_TAC]] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(u1:int^2^2) IN D /\ (p:int^2^2->int^2^2) u1 IN D'`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "rD" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "D" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  USE_THEN "qmul" (MP_TAC o SPECL
   [`g1:int^2^2`; `(p:int^2^2->int^2^2) u1`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g':int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  USE_THEN "yv" (SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  AP_TERM_TAC THEN USE_THEN "QP" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let MODULAR_COSET_REPRESENTATIVES_LMUL = prove
 (`!G x (D:int^2^2->bool) D' r.
        G subgroup_of modular_group /\
        x IN group_carrier modular_group /\
        (!g. g IN G
             ==> group_conjugation modular_group x g IN G /\
                 group_conjugation modular_group
                   (group_inv modular_group x) g IN G) /\
        (!y. y IN D ==> ring_matrix_mul integer_ring x y IN D') /\
        (!y. y IN D'
             ==> ring_matrix_mul integer_ring
                   (group_inv modular_group x) y IN D) /\
        r SUBSET D /\
        (!y. y IN D
             ==> ?!u. u IN r /\
                      ?g. g IN G /\ y = ring_matrix_mul integer_ring g u)
        ==> IMAGE (ring_matrix_mul integer_ring x) r SUBSET D' /\
            (!y. y IN D'
                 ==> ?!u. u IN IMAGE (ring_matrix_mul integer_ring x) r /\
                          ?g. g IN G /\
                              y = ring_matrix_mul integer_ring g u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_COSET_REPRESENTATIVES_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`D:int^2^2->bool`;
    `ring_matrix_mul integer_ring (group_inv modular_group x):
     int^2^2->int^2^2`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `group_inv modular_group x IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_GROUP_MATRIX_MUL_CANCEL] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`g:int^2^2`; `y:int^2^2`] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `group_conjugation modular_group x g`;
    EXISTS_TAC
     `group_conjugation modular_group (group_inv modular_group x) g`] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULAR_GROUP_CONJUGATION_MUL THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Growth of forms for a subgroup G of finite index of the modular group.    *)
(* At every cusp a form differs from its constant term by                    *)
(* O(exp(-2 pi y / w)), w the width of the cusp, uniformly on Im z >= b for  *)
(* every b > 0; and a function f that is invariant under G is everywhere of  *)
(* the form (f | x) | h with x in a set of representatives of the cosets     *)
(* G x and h z in the fundamental domain.                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_TAIL_BOUND_CUSP = prove
 (`!k G f g b.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN group_carrier modular_group /\ &0 < b
        ==> ?C. !z. b <= Im z
                    ==> norm(modular_slash k g f z -
                             qcoefficient (&(modular_cusp_width G g))
                                          (modular_slash k g f) 0) <=
                        C * exp(--(&2 * pi * Im z /
                                   &(modular_cusp_width G g)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&(modular_cusp_width G g):real`; `modular_slash k g f`;
    `qcoefficient (&(modular_cusp_width G g)) (modular_slash k g f)`;
    `&0`; `b:real`] QSERIES_TAIL_BOUND) THEN
  ASM_REWRITE_TAC[NORM_NOME; REAL_OF_NUM_LT; GSYM IN_UPPER_HALFPLANE] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC MODULAR_FORMS_QSERIES_CUSP THEN ASM_REWRITE_TAC[]]);;

let MODULAR_SLASH_FUNDAMENTAL_DOMAIN_COSETS = prove
 (`!k G f r z.
        G SUBSET group_carrier modular_group /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?x. x IN r /\ g IN right_coset modular_group G x) /\
        z IN upper_halfplane
        ==> ?x h. x IN r /\ h IN group_carrier modular_group /\
                  fractional_linear h z IN modular_fundamental_domain /\
                  modular_slash k h (modular_slash k x f) z = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `group_inv modular_group h IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_inv modular_group h` o check
   (is_exists o snd o dest_imp o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x:int^2^2`; `h:int^2^2`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `modular_slash k h (modular_slash k (group_inv modular_group h) f) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`k:int`; `group_inv modular_group h`; `f:complex->complex`;
      `z:complex`] MODULAR_SLASH_INV) THEN
    ASM_SIMP_TAC[GROUP_INV_INV]]);;

(* ------------------------------------------------------------------------- *)
(* A cusp form f for G decays exponentially at every cusp: modular_slash k g *)
(* f is O(exp(-2 pi y / w)) at +i oo, with w the width of the cusp. Hence    *)
(* |f| |g| y^k is bounded on the upper half-plane for a cusp form f and a    *)
(* modular form g of weight k for G: it is invariant under G, and on the     *)
(* translates of the fundamental domain by a finite set of representatives   *)
(* of the cosets it is bounded, by the decay of f at the cusps. In           *)
(* particular |f|^2 y^k is bounded; and a modular form of weight k >= 0      *)
(* satisfies |f(z)| <= C max(1, y^-k).                                       *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_EXPONENTIAL_DECAY_CUSP = prove
 (`!k G f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN cusp_forms k G /\ g IN group_carrier modular_group
        ==> ?B. eventually
                 (\z. norm(modular_slash k g f z) <=
                      B * exp(--(&2 * pi * Im z / &(modular_cusp_width G g))))
                 at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  ABBREV_TAC `w = modular_cusp_width G g` THEN
  SUBGOAL_THEN `&0 < &w` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN EXPAND_TAC "w" THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&w:real`; `\z. modular_slash k g f z / nome (&w) z`;
    `\n. qcoefficient (&w) (modular_slash k g f) (n + 1)`; `&0`]
   QSERIES_IMP_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`&w:real`; `modular_slash k g f`;
      `qcoefficient (&w) (modular_slash k g f)`; `&0`; `1`]
     QSERIES_DIV_NOME_POW) THEN
    REWRITE_TAC[COMPLEX_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN EXPAND_TAC "w" THEN
      MATCH_MP_TAC MODULAR_FORMS_QSERIES_CUSP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`; FORALL_UNWIND_THM2] THEN
      EXPAND_TAC "w" THEN
      MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
        CUSP_FORMS_QCOEFFICIENT_CUSPS) THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; NORM_NOME] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT]]);;

let CUSP_FORMS_MUL_BOUNDED_GEN = prove
 (`!k G f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN cusp_forms k G /\ g IN modular_forms k G
        ==> ?B. !z. z IN upper_halfplane
                    ==> norm(f z) * norm(g z) * Im z zpow k <= B`,
  let lemma1 = prove
   (`!w n y. &0 < w /\ &0 <= y
             ==> exp(--(&2 * pi * y / w)) * (&4 * y) pow n <=
                 (&4 * w) pow n * &n pow n`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&4 * y = (&4 * w) * y / w` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < w` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= y / w` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SPEC_TAC(`y / w:real`,`t:real`) THEN X_GEN_TAC `t:real` THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
    GEN_REWRITE_TAC LAND_CONV
     [REAL_ARITH `(e:real) * a * b = a * e * b`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(--(&2 * pi * t)) * &n pow n * exp t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      ASM_CASES_TAC `n = 0` THENL
       [ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
        MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
      SUBGOAL_THEN `exp t = exp(t / &n) pow n` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
        UNDISCH_TAC `&0 < (&n:real)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `t = &n * t / &n`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
      THENL
       [UNDISCH_TAC `&0 < (&n:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
      MP_TAC(SPEC `t / &n` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV
       [REAL_ARITH `(e1:real) * p * e2 = p * e1 * e2`] THEN
      REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`&2`; `pi`; `t:real`] REAL_LE_RMUL) THEN
      MP_TAC PI_APPROX_32 THEN ASM_REAL_ARITH_TAC])
  and lemma2 = prove
   (`!y k. &1 / &2 <= y ==> y zpow k <= (&4 * y) pow (num_of_int(abs k))`,
    GEN_TAC THEN
    REWRITE_TAC[FORALL_INT_CASES; REAL_ZPOW_POW; INT_ABS_NEG; INT_ABS_NUM;
                NUM_OF_INT_OF_NUM] THEN
    CONJ_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_POW_INV] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN
      MP_TAC(SPECL [`&1 / &2`; `y:real`] REAL_LE_INV2) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC])
  and lemma3 = prove
   (`!f t. f holomorphic_on upper_halfplane
           ==> ?D. !z. z IN modular_fundamental_domain /\ Im z <= t
                       ==> norm(f z) <= D`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:complex->complex`;
      `{z | z IN modular_fundamental_domain /\ Im z <= t}`]
     COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC[COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
      MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE THEN
      SET_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_ELIM_THM]]) in
  let lemma4 = prove
   (`!k G f g x.
          G subgroup_of modular_group /\
          FINITE(group_cosets modular_group G) /\
          f IN cusp_forms k G /\ g IN modular_forms k G /\
          x IN group_carrier modular_group
          ==> ?B. !z. z IN modular_fundamental_domain
                      ==> norm(modular_slash k x f z) *
                          norm(modular_slash k x g z) * Im z zpow k <= B`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `x:int^2^2`]
     CUSP_FORMS_EXPONENTIAL_DECAY_CUSP) THEN
    ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
    ABBREV_TAC `w = modular_cusp_width G x` THEN
    SUBGOAL_THEN `&0 < &w` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN EXPAND_TAC "w" THEN
      MP_TAC(SPECL [`G:int^2^2->bool`; `x:int^2^2`]
        MODULAR_CUSP_WIDTH_POS) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_TAC `b1:real`)) THEN
    SUBGOAL_THEN
     `?B. eventually (\z. norm(modular_slash k x g z) <= B)
                     at_im_posinfinity`
    MP_TAC THENL
     [UNDISCH_TAC `g IN modular_forms k G` THEN
      REWRITE_TAC[IN_MODULAR_FORMS] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY]] THEN
    DISCH_THEN(X_CHOOSE_THEN `B2:real` (X_CHOOSE_TAC `b2:real`)) THEN
    SUBGOAL_THEN
     `modular_slash k x f holomorphic_on upper_halfplane /\
      modular_slash k x g holomorphic_on upper_halfplane`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
      (CONJ_TAC THENL
        [UNDISCH_TAC `x IN group_carrier modular_group` THEN
         SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
         ASM_SMT_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS]]);
      ALL_TAC] THEN
    ABBREV_TAC `c = max b1 b2` THEN
    ABBREV_TAC `n = num_of_int(abs(k:int))` THEN
    MP_TAC(ISPECL [`modular_slash k x f`; `c:real`] lemma3) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D1:real`) THEN
    MP_TAC(ISPECL [`modular_slash k x g`; `c:real`] lemma3) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D2:real`) THEN
    EXISTS_TAC
     `max (abs B1 * abs B2 * (&4 * &w) pow n * &n pow n)
          (abs D1 * abs D2 * (&4 * abs c) pow n)` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
    MP_TAC(SPECL [`Im z`; `k:int`] lemma2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= Im z zpow k` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_ZPOW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `c <= Im z` THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= a ==> x <= max a b`) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(abs B1 * exp(--(&2 * pi * Im z / &w))) *
        abs B2 * (&4 * Im z) pow n` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC `B1 * exp(--(&2 * pi * Im z / &w))` THEN CONJ_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_LE_RMUL THEN
            REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC];
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
          MATCH_MP_TAC REAL_LE_MUL2 THEN
          ASM_REWRITE_TAC[NORM_POS_LE] THEN
          MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
        GEN_REWRITE_TAC LAND_CONV
         [REAL_ARITH `(a * e:real) * b * p = (a * b) * e * p`] THEN
        GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
          MATCH_MP_TAC lemma1 THEN ASM_REAL_ARITH_TAC]];
      MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= max a b`) THEN
      SUBGOAL_THEN
       `norm(modular_slash k x f z) <= D1 /\
        norm(modular_slash k x g z) <= D2`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(&4 * Im z) pow n` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?b. !x. x IN r
            ==> !z. z IN modular_fundamental_domain
                    ==> norm(modular_slash k x f z) *
                        norm(modular_slash k x g z) * Im z zpow k <= b x`
  (X_CHOOSE_TAC `b:int^2^2->real`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC lemma4 THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:int^2^2->real`; `r:int^2^2->bool`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w = fractional_linear h z` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_inv modular_group h IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `z = fractional_linear (group_inv modular_group h) w`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_NORM_MODULAR] THEN
  SUBGOAL_THEN
   `?x. x IN r /\
        group_inv modular_group h IN right_coset modular_group G x`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash k (group_inv modular_group h) f w =
    modular_slash k x f w /\
    modular_slash k (group_inv modular_group h) g w =
    modular_slash k x g w`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
    EXISTS_TAC `G:int^2^2->bool` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    (CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]]) THEN
    ASM_SMT_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(b:int^2^2->real) x` THEN ASM_SIMP_TAC[]]);;

let CUSP_FORMS_NORM_POW_2_BOUNDED_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ f IN cusp_forms k G
        ==> ?B. !z. z IN upper_halfplane
                    ==> norm(f z) pow 2 * Im z zpow k <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`;
                `f:complex->complex`] CUSP_FORMS_MUL_BOUNDED_GEN) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  REWRITE_TAC[REAL_POW_2; GSYM REAL_MUL_ASSOC]);;

let MODULAR_FORMS_GROWTH_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ f IN modular_forms (&k) G
        ==> ?C. !z. z IN upper_halfplane
                    ==> norm(f z) <= C * max (&1) (inv(Im z) pow k)`,
  let lemma = prove
   (`!k G f x.
          G subgroup_of modular_group /\
          FINITE(group_cosets modular_group G) /\
          f IN modular_forms k G /\ x IN group_carrier modular_group
          ==> ?B. !z. z IN modular_fundamental_domain
                      ==> norm(modular_slash k x f z) <= B`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `x:int^2^2`;
      `&1 / &2`] MODULAR_FORMS_TAIL_BOUND_CUSP) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < &1 / &2`] THEN
    ABBREV_TAC `w = modular_cusp_width G x` THEN
    SUBGOAL_THEN `&0 < &w` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN EXPAND_TAC "w" THEN
      MP_TAC(SPECL [`G:int^2^2->bool`; `x:int^2^2`]
        MODULAR_CUSP_WIDTH_POS) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    EXISTS_TAC
     `norm(qcoefficient (&w) (modular_slash k x f) 0) + abs C` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NORM_ARITH
     `x <= c ==> norm(v - a) <= x ==> norm v <= norm a + c`) THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= c * &1 ==> x <= c`) THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[PI_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?b. !x. x IN r
            ==> !z. z IN modular_fundamental_domain
                    ==> norm(modular_slash (&k) x f z) <= b x`
  (X_CHOOSE_TAC `b:int^2^2->real`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC lemma THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:int^2^2->real`; `r:int^2^2->bool`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `abs B` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`&k:int`; `G:int^2^2->bool`; `f:complex->complex`; `r:int^2^2->bool`;
    `z:complex`] MODULAR_SLASH_FUNDAMENTAL_DOMAIN_COSETS) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` (X_CHOOSE_THEN `h:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))))) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MODULAR_SLASH] THEN
  REWRITE_TAC[COMPLEX_ZPOW_NUM; COMPLEX_NORM_DIV; COMPLEX_NORM_POW] THEN
  SUBGOAL_THEN
   `norm(modular_slash (&k) x f (fractional_linear h z)) <= abs B`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:int^2^2->real) x` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:int^2^2`; `z:complex`]
    NORM_AUTOMORPHY_FACTOR_LOWER_BOUND) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`j = norm(automorphy_factor h z)`; `y = Im z`;
    `v = norm(modular_slash (&k) x f (fractional_linear h z))`] THEN
  SUBGOAL_THEN `&0 <= v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < j` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_INV_POW] THEN
  DISJ_CASES_TAC(REAL_ARITH `&1 <= j \/ j < &1`) THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> x <= max (&1) y`) THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_INV_LE_1];
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= max (&1) y`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hence the bounds for the q-coefficients, if T is in G: |a(n)| <= C n^k    *)
(* for a modular form of weight k, and |a(n)|^2 <= C n^k for a cusp form     *)
(* (Hecke), by Cauchy's inequality on the line Im z = 1 / n.                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_QCOEFFICIENT_BOUND_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        f IN modular_forms (&k) G
        ==> ?C. !n. 1 <= n ==> norm(qcoefficient (&1) f n) <= C * &n pow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `G:int^2^2->bool`; `f:complex->complex`]
    MODULAR_FORMS_GROWTH_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `abs C * exp(&2 * pi)` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &1 <= &n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`;
    `abs C * &n pow k`; `inv(&n)`; `n:num`] QSERIES_COEFFICIENT_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_LT_INV_EQ; REAL_DIV_1; REAL_MUL_RINV;
               REAL_LT_IMP_NZ; REAL_MUL_RID] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `G:int^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; REAL_LT_INV_EQ; REAL_INV_INV] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= b ==> x <= y ==> x <= b`) THEN
    SUBGOAL_THEN `max (&1) (&n pow k) = &n pow k` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 <= p ==> max (&1) p = p`) THEN
      ASM_SIMP_TAC[REAL_POW_LE_1];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]]);;

let CUSP_FORMS_QCOEFFICIENT_BOUND_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        f IN cusp_forms (&k) G
        ==> ?C. !n. 1 <= n
                    ==> norm(qcoefficient (&1) f n) pow 2 <= C * &n pow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&k:int`; `G:int^2^2->bool`; `f:complex->complex`]
    CUSP_FORMS_NORM_POW_2_BOUNDED_GEN) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_NUM] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  EXISTS_TAC `C * exp(&2 * pi) pow 2` THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. Im z = inv(&n)
        ==> norm((f:complex->complex) z) pow 2 <= C * &n pow k`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; REAL_LT_INV_EQ; REAL_POW_INV] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * &n pow k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(inv(&n))`) THEN
    REWRITE_TAC[IM_MUL_II; RE_CX] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= y ==> &0 <= y`) THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`;
    `sqrt(C * &n pow k)`; `inv(&n)`; `n:num`] QSERIES_COEFFICIENT_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_LT_INV_EQ; REAL_DIV_1; REAL_MUL_RINV;
               REAL_LT_IMP_NZ; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
      MAP_EVERY EXISTS_TAC [`&k:int`; `G:int^2^2->bool`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(sqrt(C * &n pow k) * exp(&2 * pi)) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2] THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Double cosets. For an integer matrix h, the g in G with h g = g' h for    *)
(* some g' in G form a subgroup K of G (the intersection of G with           *)
(* h^-1 G h). If the double coset G h G is the disjoint union of the cosets  *)
(* G y, y in s, then each y is g h (q y) with g and q y in G, and the q y    *)
(* represent the cosets of K in G; so the sum of the f | y is the trace      *)
(* from K to G of f | h, for every function f that is invariant under G.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SUBGROUP_INTER_CONJUGATE = prove
 (`!G h. G subgroup_of modular_group
         ==> {g | g IN G /\
                  ?g'. g' IN G /\
                       ring_matrix_mul integer_ring h g =
                       ring_matrix_mul integer_ring g' h}
             subgroup_of modular_group`,
  let lemma = prove
   (`!(h:int^2^2) (g:int^2^2) (g':int^2^2).
          g IN group_carrier modular_group /\
          g' IN group_carrier modular_group /\
          ring_matrix_mul integer_ring h g = ring_matrix_mul integer_ring g' h
          ==> ring_matrix_mul integer_ring h (group_inv modular_group g) =
              ring_matrix_mul integer_ring (group_inv modular_group g') h`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
    REPEAT GEN_TAC THEN SIMP_TAC[MODULAR_GROUP] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    CONV_TAC INT_RING) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!g. g IN G ==> g IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; IN_ELIM_THM; SUBSET] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN EXISTS_TAC `group_id modular_group` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
    REWRITE_TAC[MODULAR_GROUP_ID; INTEGER_MATRIX_MUL_LID;
                INTEGER_MATRIX_MUL_RID];
    X_GEN_TAC `g:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN
    EXISTS_TAC `group_inv modular_group g'` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN MATCH_MP_TAC lemma THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g1:int^2^2`; `g2:int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g1':int^2^2` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g2':int^2^2` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    EXISTS_TAC `group_mul modular_group g1' g2'` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    REWRITE_TAC[MODULAR_GROUP_MUL; INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_REWRITE_TAC[]]);;

let MODULAR_DOUBLE_COSET_REPRESENTATIVES = prove
 (`!G h s.
        G subgroup_of modular_group /\
        (!y. y IN s
             ==> ?g1 g2. g1 IN G /\ g2 IN G /\
                         y = ring_matrix_mul integer_ring g1
                               (ring_matrix_mul integer_ring h g2)) /\
        (!g. g IN G
             ==> ?y g'. y IN s /\ g' IN G /\
                        ring_matrix_mul integer_ring h g =
                        ring_matrix_mul integer_ring g' y) /\
        (!y y' g g'.
             y IN s /\ y' IN s /\ g IN G /\ g' IN G /\
             ring_matrix_mul integer_ring g y =
             ring_matrix_mul integer_ring g' y'
             ==> y = y')
        ==> ?q. (!y. y IN s
                     ==> q y IN G /\
                         ?g. g IN G /\
                             y = ring_matrix_mul integer_ring g
                                   (ring_matrix_mul integer_ring h (q y))) /\
                (!y y'. y IN s /\ y' IN s /\ q y = q y' ==> y = y') /\
                (!g. g IN G
                     ==> ?!x. x IN IMAGE q s /\
                              g IN right_coset modular_group
                                    {g | g IN G /\
                                         ?g'. g' IN G /\
                                              ring_matrix_mul integer_ring
                                                h g =
                                              ring_matrix_mul integer_ring
                                                g' h}
                                    x)`,
  let lemma1 = prove
   (`!(l:int^2^2) (x:int^2^2).
          l IN group_carrier modular_group
          ==> ring_matrix_mul integer_ring (group_inv modular_group l)
                (ring_matrix_mul integer_ring l x) = x /\
              ring_matrix_mul integer_ring l
                (ring_matrix_mul integer_ring (group_inv modular_group l) x) =
              x`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
    REPEAT GEN_TAC THEN SIMP_TAC[MODULAR_GROUP] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    CONV_TAC INT_RING)
  and lemma2 = prove
   (`!(h:int^2^2) (g:int^2^2) (x:int^2^2) (g':int^2^2).
          x IN group_carrier modular_group
          ==> (ring_matrix_mul integer_ring h
                 (group_mul modular_group g (group_inv modular_group x)) =
               ring_matrix_mul integer_ring g' h <=>
               ring_matrix_mul integer_ring h g =
               ring_matrix_mul integer_ring g'
                 (ring_matrix_mul integer_ring h x))`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
    REPEAT GEN_TAC THEN SIMP_TAC[MODULAR_GROUP] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    DISCH_TAC THEN EQ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING)
  and lemma3 = prove
   (`!(f:A->B) r P.
          (?!y. y IN r /\ P(f y)) ==> ?!z. z IN IMAGE f r /\ P z`,
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE] THEN MESON_TAC[])
  and lemma4 = prove
   (`!r P Q. (!y:A. y IN r ==> (P y <=> Q y))
             ==> ((?!y. y IN r /\ P y) <=> (?!y. y IN r /\ Q y))`,
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "U" o ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c /\ d /\ e ==> f <=>
        a /\ b /\ c /\ d /\ ~f ==> ~e`])))) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SWAP_EXISTS_THM] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int^2^2->int^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int^2^2->int^2^2` (LABEL_TAC "I")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!g. g IN G ==> g IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN s
        ==> (l:int^2^2->int^2^2) y IN G /\ (q:int^2^2->int^2^2) y IN G /\
            ring_matrix_mul integer_ring (group_inv modular_group (l y)) y =
            ring_matrix_mul integer_ring h (q y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "I" (MP_TAC o SPEC `y:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASM_REWRITE_TAC[] THEN
                GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]))) THEN
    MP_TAC(ISPECL
     [`(l:int^2^2->int^2^2) y`;
      `ring_matrix_mul integer_ring (h:int^2^2) ((q:int^2^2->int^2^2) y)`]
     lemma1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "I" (MP_TAC o SPEC `y:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    REMOVE_THEN "I" (K ALL_TAC)] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:int^2^2`; `y':int^2^2`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPECL
     [`y:int^2^2`; `y':int^2^2`;
      `group_inv modular_group ((l:int^2^2->int^2^2) y)`;
      `group_inv modular_group ((l:int^2^2->int^2^2) y')`]) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV];
    ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC lemma3 THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN s
        ==> (g IN right_coset modular_group
                   {g | g IN G /\
                        ?g'. g' IN G /\
                             ring_matrix_mul integer_ring h g =
                             ring_matrix_mul integer_ring g' h}
                   ((q:int^2^2->int^2^2) y) <=>
             ?g'. g' IN G /\
                  ring_matrix_mul integer_ring h g =
                  ring_matrix_mul integer_ring g' y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:int^2^2` o
      check (free_in `l:int^2^2->int^2^2` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) IN_RIGHT_COSET o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; lemma2] THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC
       `group_mul modular_group g'
         (group_inv modular_group ((l:int^2^2->int^2^2) y))` THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV] THEN
      REWRITE_TAC[MODULAR_GROUP_MUL; GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `group_mul modular_group g' ((l:int^2^2->int^2^2) y)` THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
      REWRITE_TAC[MODULAR_GROUP_MUL; GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (free_in `q:int^2^2->int^2^2` o concl) o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[lemma1]];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP lemma4) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o
      check (is_exists o rand o snd o strip_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`y:int^2^2`; `y':int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g1:int^2^2` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g2:int^2^2` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPECL
     [`y:int^2^2`; `y':int^2^2`; `g1:int^2^2`; `g2:int^2^2`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

let MODULAR_DOUBLE_COSET_TRACE = prove
 (`!G k h s.
        G subgroup_of modular_group /\
        &0 < ring_matrix_det integer_ring h /\
        FINITE s /\
        (!y. y IN s
             ==> ?g1 g2. g1 IN G /\ g2 IN G /\
                         y = ring_matrix_mul integer_ring g1
                               (ring_matrix_mul integer_ring h g2)) /\
        (!g. g IN G
             ==> ?y g'. y IN s /\ g' IN G /\
                        ring_matrix_mul integer_ring h g =
                        ring_matrix_mul integer_ring g' y) /\
        (!y y' g g'.
             y IN s /\ y' IN s /\ g IN G /\ g' IN G /\
             ring_matrix_mul integer_ring g y =
             ring_matrix_mul integer_ring g' y'
             ==> y = y')
        ==> ?r. FINITE r /\ CARD r = CARD s /\ r SUBSET G /\
                (!g. g IN G
                     ==> ?!x. x IN r /\
                              g IN right_coset modular_group
                                    {g | g IN G /\
                                         ?g'. g' IN G /\
                                              ring_matrix_mul integer_ring
                                                h g =
                                              ring_matrix_mul integer_ring
                                                g' h}
                                    x) /\
                !f z. (!g w. g IN G /\ w IN upper_halfplane
                             ==> modular_slash k g f w = f w) /\
                      z IN upper_halfplane
                      ==> vsum s (\y. modular_slash k y f z) =
                          vsum r (\x. modular_slash k x
                                        (modular_slash k h f) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP MODULAR_DOUBLE_COSET_REPRESENTATIVES
     (CONJ (ASSUME `G subgroup_of modular_group`) th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int^2^2->int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     ASSUME_TAC))) THEN
  EXISTS_TAC `IMAGE (q:int^2^2->int^2^2) s` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!g. g IN G ==> g IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:int^2^2` o
    check (is_conj o rand o snd o strip_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x = (q:int^2^2->int^2^2) y` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (g:int^2^2) = &1 /\
    ring_matrix_det integer_ring (x:int^2^2) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring
          (ring_matrix_mul integer_ring (h:int^2^2) (x:int^2^2))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_RID]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`;
    `ring_matrix_mul integer_ring (h:int^2^2) (x:int^2^2)`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `h:int^2^2`; `x:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let MODULAR_FORMS_DOUBLE_COSET = prove
 (`!G k h s f.
        G subgroup_of modular_group /\
        &0 < ring_matrix_det integer_ring h /\
        FINITE s /\
        (!y. y IN s
             ==> ?g1 g2. g1 IN G /\ g2 IN G /\
                         y = ring_matrix_mul integer_ring g1
                               (ring_matrix_mul integer_ring h g2)) /\
        (!g. g IN G
             ==> ?y g'. y IN s /\ g' IN G /\
                        ring_matrix_mul integer_ring h g =
                        ring_matrix_mul integer_ring g' y) /\
        (!y y' g g'.
             y IN s /\ y' IN s /\ g IN G /\ g' IN G /\
             ring_matrix_mul integer_ring g y =
             ring_matrix_mul integer_ring g' y'
             ==> y = y') /\
        f IN modular_forms k G
        ==> (\z. vsum s (\y. modular_slash k y f z)) IN modular_forms k G`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `h:int^2^2`; `s:int^2^2->bool`]
   MODULAR_DOUBLE_COSET_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(K ALL_TAC o
    check (is_eq o rand o snd o strip_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC MODULAR_FORMS_EQ THEN
  EXISTS_TAC
   `\z. vsum r (\x. modular_slash k x (modular_slash k h f) z)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_TRACE_GEN THEN
    EXISTS_TAC
     `{g | g IN G /\
           ?g'. g' IN G /\
                ring_matrix_mul integer_ring (h:int^2^2) g =
                ring_matrix_mul integer_ring g' h}` THEN
    ASM_SIMP_TAC[MODULAR_SUBGROUP_INTER_CONJUGATE] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; MESON_TAC[]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_MODULAR_FORMS]]);;

let CUSP_FORMS_DOUBLE_COSET = prove
 (`!G k h s f.
        G subgroup_of modular_group /\
        &0 < ring_matrix_det integer_ring h /\
        FINITE s /\
        (!y. y IN s
             ==> ?g1 g2. g1 IN G /\ g2 IN G /\
                         y = ring_matrix_mul integer_ring g1
                               (ring_matrix_mul integer_ring h g2)) /\
        (!g. g IN G
             ==> ?y g'. y IN s /\ g' IN G /\
                        ring_matrix_mul integer_ring h g =
                        ring_matrix_mul integer_ring g' y) /\
        (!y y' g g'.
             y IN s /\ y' IN s /\ g IN G /\ g' IN G /\
             ring_matrix_mul integer_ring g y =
             ring_matrix_mul integer_ring g' y'
             ==> y = y') /\
        f IN cusp_forms k G
        ==> (\z. vsum s (\y. modular_slash k y f z)) IN cusp_forms k G`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `h:int^2^2`; `s:int^2^2->bool`]
   MODULAR_DOUBLE_COSET_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(K ALL_TAC o
    check (is_eq o rand o snd o strip_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC CUSP_FORMS_EQ THEN
  EXISTS_TAC
   `\z. vsum r (\x. modular_slash k x (modular_slash k h f) z)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_TRACE_GEN THEN
    EXISTS_TAC
     `{g | g IN G /\
           ?g'. g' IN G /\
                ring_matrix_mul integer_ring (h:int^2^2) g =
                ring_matrix_mul integer_ring g' h}` THEN
    ASM_SIMP_TAC[MODULAR_SUBGROUP_INTER_CONJUGATE] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; MESON_TAC[]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_CUSP_FORMS]]);;
