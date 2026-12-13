(* ========================================================================= *)
(* The congruence subgroups Gamma_0(n), Gamma_1(n) and Gamma(n) of the       *)
(* modular group.                                                            *)
(*                                                                           *)
(* The three families are the sets of matrices congruence_subgroup_0 n,      *)
(* congruence_subgroup_1 n and principal_congruence_subgroup n of            *)
(* Library/matrix_groups.ml (n divides c; moreover a == d == 1; moreover n   *)
(* divides b), whose indices are computed in Library/sl2z.ml. This file has  *)
(* the group theory of these subgroups that modular forms of level n use,    *)
(* stated for modular_group. It defines no constant. Matrices are written    *)
(* ring_mat2 a b c d, with the rows (a,b) and (c,d), or are given by their   *)
(* entries g$i$j; -I is ring_mat2 (-- &1) (&0) (&0) (-- &1); the             *)
(* translations are T^h = ring_mat2 (&1) h (&0) (&1) with an integer h, and  *)
(* sl2_t is T^1; group_conjugation modular_group g x is g x g^-1 and         *)
(* group_div modular_group g h is g h^-1, as in Library/grouptheory.ml.      *)
(* Everything holds for all natural numbers n, including n = 0 (where        *)
(* Gamma_0(0) consists of the matrices T^h and -T^h), unless n > 0 is        *)
(* assumed.                                                                  *)
(*                                                                           *)
(* Main results:                                                             *)
(*   IN_CONGRUENCE_SUBGROUP_0, IN_CONGRUENCE_SUBGROUP_1,                     *)
(*     IN_PRINCIPAL_CONGRUENCE_SUBGROUP: membership in terms of the entries. *)
(*   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0, SUBGROUP_OF_CONGRUENCE_SUBGROUP_1,   *)
(*     NORMAL_SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP: they are subgroups  *)
(*     of modular_group, and Gamma(n) is normal.                             *)
(*   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0,                              *)
(*     INDEX_MODULAR_CONGRUENCE_SUBGROUP_0 (and the same for the other two   *)
(*     families): for n > 0 the index is finite, and it is n prod (1 + 1/p), *)
(*     n^2 prod (1 - 1/p^2) and n^3 prod (1 - 1/p^2) over the primes p       *)
(*     dividing n (restated from Library/sl2z.ml); so the index of           *)
(*     Gamma_1(n) is phi(n) times that of Gamma_0(n) and the index of        *)
(*     Gamma(n) is n times that of Gamma_1(n)                                *)
(*     (CARD_GROUP_COSETS_CONGRUENCE_SUBGROUP_1,                             *)
(*     CARD_GROUP_COSETS_PRINCIPAL_CONGRUENCE_SUBGROUP).                     *)
(*   CONGRUENCE_SUBGROUPS_LEVEL_ONE, CONGRUENCE_SUBGROUP_0_SUBSET,           *)
(*     CONGRUENCE_SUBGROUP_0_INTER (and the same for the other two           *)
(*     families): for n = 1 the subgroups are the whole group; the subgroup  *)
(*     of level m is contained in that of level n iff n divides m; the       *)
(*     intersection of the subgroups of levels m and n is the subgroup of    *)
(*     level lcm(m,n). Also which of -I, sl2_s, sl2_t and the translations   *)
(*     are elements.                                                         *)
(*   GROUP_EPIMORPHISM_CONGRUENCE_SUBGROUP_0_UNIT_GROUP,                     *)
(*     GROUP_KERNEL_CONGRUENCE_SUBGROUP_0_UNIT_GROUP,                        *)
(*     ISOMORPHIC_GROUP_QUOTIENT_CONGRUENCE_SUBGROUP_1: g |-> g$2$2 rem &n   *)
(*     is a homomorphism of Gamma_0(n) onto the group of units of            *)
(*     integer_mod_ring n with kernel Gamma_1(n). So Gamma_1(n) is a normal  *)
(*     subgroup of Gamma_0(n), of index phi(n) for n > 0, with quotient that *)
(*     unit group (NORMAL_SUBGROUP_OF_CONGRUENCE_SUBGROUP_1,                 *)
(*     CONGRUENCE_SUBGROUP_1_CONJUGATION,                                    *)
(*     INDEX_CONGRUENCE_SUBGROUP_1_IN_CONGRUENCE_SUBGROUP_0), and g h^-1 is  *)
(*     in Gamma_1(n) for g and h in Gamma_0(n) iff g$2$2 == h$2$2 (mod n)    *)
(*     (CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1).                 *)
(*   CONGRUENCE_SUBGROUP_0_DILATION, CONGRUENCE_SUBGROUP_0_FRICKE (and the   *)
(*     same for Gamma_1): for g in Gamma_0(n d) there is g' in Gamma_0(n)    *)
(*     with a g = g' a, where a = ring_mat2 (&d) (&0) (&0) (&1), and for g   *)
(*     in Gamma_0(n) there is g' in Gamma_0(n) with w g = g' w, where        *)
(*     w = ring_mat2 (&0) (-- &1) (&n) (&0) is the Fricke matrix; the        *)
(*     diagonal entries of g' are those of g, exchanged in the second case.  *)
(*     These relations are behind the maps f(z) |-> f(d z) and the Fricke    *)
(*     involution of forms. FRICKE_MATRIX_SQUARE: w w = -n I.                *)
(*   GROUP_DIV_IN_CONGRUENCE_SUBGROUP_0,                                     *)
(*     RIGHT_COSET_CONGRUENCE_SUBGROUP_0_EQ (and the same for the other two  *)
(*     families): for g and h in the modular group, g h^-1 is in Gamma_0(n), *)
(*     that is, the cosets Gamma_0(n) g and Gamma_0(n) h are equal, iff      *)
(*     g$2$1 * h$2$2 == h$2$1 * g$2$2 (mod n), so the cosets are the points  *)
(*     of the projective line over Z/n; for Gamma_1(n) the lower rows have   *)
(*     to be congruent, and for Gamma(n) all entries.                        *)
(*     A pair (c,d) is congruent mod n to the lower row of an element of the *)
(*     modular group iff gcd(c,d) is coprime to n                            *)
(*     (MODULAR_GROUP_LOWER_ROW_MOD of Modular/modular_group.ml).            *)
(*   CONGRUENCE_SUBGROUP_0_CONJUGATION_TRANSLATION,                          *)
(*     CONGRUENCE_SUBGROUP_0_CUSP_WIDTH (and the same for Gamma_1, and the   *)
(*     first for Gamma): for g in the modular group and c = g$2$1,           *)
(*     g T^h g^-1 is in Gamma_0(n) iff n divides h c^2, that is, for n > 0,  *)
(*     iff n / gcd(n,c^2) divides h; it is in Gamma_1(n) iff n divides h c,  *)
(*     and in Gamma(n) iff n divides h.                                      *)
(*     CONGRUENCE_SUBGROUP_1_NEG_CONJUGATION_TRANSLATION,                    *)
(*     CONGRUENCE_SUBGROUP_1_REGULAR_CUSPS: -g T^h g^-1 can be in Gamma_1(n) *)
(*     only if n divides 4, so the cusps of Gamma_1(n) are regular for n = 3 *)
(*     and n >= 5; CONGRUENCE_SUBGROUP_1_IRREGULAR_CUSP is the exception for *)
(*     n = 4.                                                                *)
(*   The cusps of Gamma_0(n). Two elements g and h of the modular group give *)
(*   the same cusp of a subgroup G if h = x g t with x in G and t in the     *)
(*   stabilizer Gamma_0(0) of +i oo (IN_CONGRUENCE_SUBGROUP_0_ZERO), that    *)
(*   is, if the double cosets group_setmul modular_group                     *)
(*   (right_coset modular_group G g) (congruence_subgroup_0 0) of g and h    *)
(*   are equal (GROUP_SETMUL_RIGHT_COSET_EQ of Library/grouptheory.ml).      *)
(*   CONGRUENCE_SUBGROUP_0_SAME_CUSP: g and h give the same cusp of          *)
(*     Gamma_0(n) iff gcd(c c',n) divides c d' - c' d, where (c,d) and       *)
(*     (c',d') are the lower rows of g and h; then t can be taken as a       *)
(*     translation (CONGRUENCE_SUBGROUP_0_SAME_CUSP_TRANSLATION).            *)
(*   CONGRUENCE_SUBGROUP_0_SAME_CUSP_GCD,                                    *)
(*     CONGRUENCE_SUBGROUP_0_CUSP_NORMAL_FORM,                               *)
(*     CONGRUENCE_SUBGROUP_0_SAME_CUSP_DIVISOR: gcd(c,n) depends only on the *)
(*     cusp; some x g with x in Gamma_0(n) has the entry gcd(c,n) at (2,1);  *)
(*     and for a divisor e > 0 of n two matrices with the first columns      *)
(*     (a,e) and (a',e) give the same cusp iff a == a' (mod gcd(e,n DIV e)). *)
(*   HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS,                                   *)
(*     CONGRUENCE_SUBGROUP_0_CUSP_REPRESENTATIVES: for n > 0 the number of   *)
(*     cusps of Gamma_0(n) is the sum over the divisors d of n of            *)
(*     phi(gcd(d,n DIV d)), which is 2 for a prime n                         *)
(*     (HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS_PRIME), and there is a set of   *)
(*     representatives of that size.                                         *)
(*     HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS_GEN is the count for any         *)
(*     function on the modular group that separates the cusps.               *)
(*   CONGRUENCE_SUBGROUP_0_PRIME_CUSPS: for a prime p every element of the   *)
(*     modular group is x h or x sl2_s h with x in Gamma_0(p) and h upper    *)
(*     triangular (the cusps of Gamma_0(p) are those of I and of sl2_s).     *)
(*   CONGRUENCE_SUBGROUP_0_CONJUGATION, CONGRUENCE_SUBGROUP_1_NORMALIZED:    *)
(*     conjugation by an element of Gamma_0(n) preserves Gamma_0(n) and the  *)
(*     diagonal entries mod n, and for h in Gamma_0(n) and g in Gamma_1(n)   *)
(*     there is g' in Gamma_1(n) with h g = g' h.                            *)
(*   CONGRUENCE_SUBGROUP_0_RESIDUE: for n > 0 the residue                    *)
(*     num_of_int(g$2$2 rem &n) of the lower right entry of a matrix g of    *)
(*     Gamma_0(n) is coprime to n.                                           *)
(*   CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL: the three families are closed     *)
(*     under the change of the signs of the off-diagonal entries.            *)
(*   CONGRUENCE_SUBGROUP_0_EXPAND: an element of Gamma_0(n) is               *)
(*     ring_mat2 a b (&n * s) d with a d - n b s = 1.                        *)
(*   FRICKE_MATRIX_DET, FRACTIONAL_LINEAR_FRICKE, AUTOMORPHY_FACTOR_FRICKE,  *)
(*     FRICKE_IN_UPPER_HALFPLANE, CONGRUENCE_SUBGROUP_1_FRICKE_ALT: the      *)
(*     Fricke matrix w has the determinant n; it acts by z |-> -1 / (n z),   *)
(*     which maps the upper half-plane to itself for n > 0, with the         *)
(*     automorphy factor n z; and for g in Gamma_1(n) there is g' in         *)
(*     Gamma_1(n) with g w = w g' and the diagonal entries of g exchanged.   *)
(*   IN_RIGHT_COSET_CONGRUENCE_SUBGROUP_1: g is in the coset Gamma_1(n) h    *)
(*     iff the lower rows of g and h are congruent mod n.                    *)
(*   CONGRUENCE_SUBGROUP_1_COPRIME_SPLIT: for coprime p and q, every element *)
(*     of Gamma_1(b) has the lower row, mod b p, of an element of            *)
(*     Gamma_1(b q) whose upper right entry is divisible by q.               *)
(*   CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_COPRIME,                    *)
(*     CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_CONJUGATE: so a set r of  *)
(*     representatives of the cosets of Gamma_1(b q p) in Gamma_1(b q) is    *)
(*     one for the cosets of Gamma_1(b p) in Gamma_1(b), and so is the set   *)
(*     of the ring_mat2 (x$1$1) (&q * x$1$2) (x$2$1 div &q) (x$2$2), x in r, *)
(*     the conjugates of the x by the diagonal matrix with the entries q and *)
(*     1 (both by CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_LEMMA:         *)
(*     representatives are carried along by a map of the groups that is      *)
(*     compatible with the cosets).                                          *)
(*   CONGRUENCE_SUBGROUP_0_4_GENERATED,                                      *)
(*     INDEX_MODULAR_CONGRUENCE_SUBGROUP_0_4, CONGRUENCE_SUBGROUP_0_4_CUSPS: *)
(*     Gamma_0(4) is generated by sl2_t, the matrix with the rows (1,0) and  *)
(*     (4,1), and -I; its index is 6; and every element of the modular group *)
(*     is x r T^j with x in Gamma_0(4) and r one of I, sl2_s and the matrix  *)
(*     with the rows (1,0) and (2,1) (the cusps +i oo, 0 and 1/2).           *)
(*                                                                           *)
(* The general facts used here are in earlier files.                         *)
(* Modular/modular_group.ml has the entries of products and inverses in the  *)
(* modular group and the product with -I (MODULAR_GROUP_MUL_COMPONENT,       *)
(* MODULAR_GROUP_INV_COMPONENT, MODULAR_GROUP_NEG_1_MUL),                    *)
(* MODULAR_GROUP_LOWER_ROW_MOD and MODULAR_GROUP_FIRST_COLUMN_MOD (for c     *)
(* other than 0, every residue coprime to a modulus m is the residue of the  *)
(* upper left entry of a matrix with the entry c at (2,1)).                  *)
(* Library/integer.ml has INT_DIVIDES_MUL_DIV_GCD (for n other than 0, n     *)
(* divides h x iff n / gcd(n,x) divides h), Library/card.ml has              *)
(* HAS_SIZE_PRODUCT_DEPENDENT_NSUM (the size of a set of pairs (x,y) with y  *)
(* in a set depending on x), and Library/grouptheory.ml has the lemmas on    *)
(* double cosets (IN_GROUP_SETMUL_RIGHT_COSET, GROUP_SETMUL_RIGHT_COSET_EQ). *)
(*                                                                           *)
(* With the matrices written out, the statements about entries are           *)
(* statements about the divisibility of integers, and most of them are       *)
(* proved by INTEGER_RULE; the existence statements use Bezout coefficients  *)
(* and INT_DET2_LIFT and INT_COPRIME_ADD_MUL_EXISTS of Library/sl2z.ml. The  *)
(* cusps are counted by a bijection of the double cosets with the pairs      *)
(* (e,u) of a divisor e of n and a number u < gcd(e,n DIV e) coprime to      *)
(* gcd(e,n DIV e): the class of g has a representative with the first column *)
(* (a,e), e = gcd(c,n), and u is the residue of a.                           *)
(* ========================================================================= *)

needs "Modular/modular_action.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The three families of congruence subgroups: membership in terms of the    *)
(* entries, and the basic facts of Library/matrix_groups.ml and              *)
(* Library/sl2z.ml restated for modular_group. They are subgroups, of        *)
(* finite index for n > 0, with the known indices.                           *)
(* ------------------------------------------------------------------------- *)

let IN_CONGRUENCE_SUBGROUP_0 = prove
 (`!n g. g IN congruence_subgroup_0 n <=>
         g IN group_carrier modular_group /\ &n divides g$2$1`,
  REWRITE_TAC[congruence_subgroup_0; modular_group; IN_ELIM_THM]);;

let IN_CONGRUENCE_SUBGROUP_1 = prove
 (`!n g. g IN congruence_subgroup_1 n <=>
         g IN group_carrier modular_group /\
         (g$1$1 == &1) (mod &n) /\ &n divides g$2$1 /\
         (g$2$2 == &1) (mod &n)`,
  REWRITE_TAC[congruence_subgroup_1; modular_group; IN_ELIM_THM]);;

let IN_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n g. g IN principal_congruence_subgroup n <=>
         g IN group_carrier modular_group /\
         (g$1$1 == &1) (mod &n) /\ &n divides g$1$2 /\
         &n divides g$2$1 /\ (g$2$2 == &1) (mod &n)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT]);;

let SUBGROUP_OF_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. congruence_subgroup_0 n subgroup_of modular_group`,
  REWRITE_TAC[modular_group; CONGRUENCE_SUBGROUP_0]);;

let SUBGROUP_OF_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. congruence_subgroup_1 n subgroup_of modular_group`,
  REWRITE_TAC[modular_group; CONGRUENCE_SUBGROUP_1]);;

let NORMAL_SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. principal_congruence_subgroup n normal_subgroup_of modular_group`,
  REWRITE_TAC[modular_group; PRINCIPAL_CONGRUENCE_SUBGROUP]);;

let SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. principal_congruence_subgroup n subgroup_of modular_group`,
  SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP;
           NORMAL_SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP]);;

let INDEX_MODULAR_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_cosets modular_group (congruence_subgroup_0 n)) /\
           &(CARD(group_cosets modular_group (congruence_subgroup_0 n))) =
           &n * product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`,
  REWRITE_TAC[modular_group; INDEX_CONGRUENCE_SUBGROUP_0_PRODUCT]);;

let INDEX_MODULAR_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_cosets modular_group (congruence_subgroup_1 n)) /\
           &(CARD(group_cosets modular_group (congruence_subgroup_1 n))) =
           &n pow 2 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
  REWRITE_TAC[modular_group; INDEX_CONGRUENCE_SUBGROUP_1_PRODUCT]);;

let INDEX_MODULAR_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_cosets modular_group
                    (principal_congruence_subgroup n)) /\
           &(CARD(group_cosets modular_group
                    (principal_congruence_subgroup n))) =
           &n pow 3 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
  REWRITE_TAC[modular_group; INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT]);;

let FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_cosets modular_group (congruence_subgroup_0 n))`,
  SIMP_TAC[INDEX_MODULAR_CONGRUENCE_SUBGROUP_0]);;

let FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_cosets modular_group (congruence_subgroup_1 n))`,
  SIMP_TAC[INDEX_MODULAR_CONGRUENCE_SUBGROUP_1]);;

let FINITE_GROUP_COSETS_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_cosets modular_group
                    (principal_congruence_subgroup n))`,
  SIMP_TAC[INDEX_MODULAR_PRINCIPAL_CONGRUENCE_SUBGROUP]);;

let CARD_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. ~(n = 0)
       ==> CARD(group_cosets modular_group (congruence_subgroup_1 n)) =
           phi n *
           CARD(group_cosets modular_group (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[INDEX_MODULAR_CONGRUENCE_SUBGROUP_0;
               INDEX_MODULAR_CONGRUENCE_SUBGROUP_1; PHI_PRODUCT] THEN
  SUBGOAL_THEN
   `product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2)) =
    product {p | prime p /\ p divides n} (\p. &1 - inv(&p)) *
    product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_SPECIAL_DIVISORS] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[REAL_POW_2; REAL_INV_MUL] THEN
    REAL_ARITH_TAC;
    SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 - inv(&p))`,
             `q1:real`) THEN
    SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`,
             `q2:real`) THEN
    SPEC_TAC(`&n:real`,`x:real`) THEN CONV_TAC REAL_RING]);;

let CARD_GROUP_COSETS_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. ~(n = 0)
       ==> CARD(group_cosets modular_group
                  (principal_congruence_subgroup n)) =
           n * CARD(group_cosets modular_group (congruence_subgroup_1 n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[INDEX_MODULAR_PRINCIPAL_CONGRUENCE_SUBGROUP;
               INDEX_MODULAR_CONGRUENCE_SUBGROUP_1] THEN
  SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
           `q:real`) THEN
  SPEC_TAC(`&n:real`,`x:real`) THEN CONV_TAC REAL_RING);;

let INDEX_MODULAR_CONGRUENCE_SUBGROUP_0_PRIME = prove
 (`!p. prime p
       ==> group_cosets modular_group (congruence_subgroup_0 p)
           HAS_SIZE p + 1`,
  REWRITE_TAC[modular_group; INDEX_CONGRUENCE_SUBGROUP_0_PRIME]);;

let INDEX_MODULAR_CONGRUENCE_SUBGROUP_1_PRIME = prove
 (`!p. prime p
       ==> group_cosets modular_group (congruence_subgroup_1 p)
           HAS_SIZE p EXP 2 - 1`,
  REWRITE_TAC[modular_group; INDEX_CONGRUENCE_SUBGROUP_1_PRIME]);;

let INDEX_MODULAR_PRINCIPAL_CONGRUENCE_SUBGROUP_PRIME = prove
 (`!p. prime p
       ==> group_cosets modular_group (principal_congruence_subgroup p)
           HAS_SIZE p * (p EXP 2 - 1)`,
  REWRITE_TAC[modular_group; INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Level one, the elements -I, S and T and the translations, and the         *)
(* inclusions and intersections of the subgroups of different levels.        *)
(* (The inclusions for one level are CONGRUENCE_SUBGROUPS_SUBSET in          *)
(* Library/matrix_groups.ml.)                                                *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUPS_LEVEL_ONE = prove
 (`congruence_subgroup_0 1 = group_carrier modular_group /\
   congruence_subgroup_1 1 = group_carrier modular_group /\
   principal_congruence_subgroup 1 = group_carrier modular_group`,
  REWRITE_TAC[EXTENSION; IN_CONGRUENCE_SUBGROUP_0; IN_CONGRUENCE_SUBGROUP_1;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP; INT_DIVIDES_1;
              INT_CONG_MOD_1]);;

let CONGRUENCE_SUBGROUP_0_NEG_1 = prove
 (`!n. ring_mat2 (-- &1) (&0) (&0) (-- &1) IN congruence_subgroup_0 n`,
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; MODULAR_GROUP_NEG_1;
              RING_MAT2_COMPONENT; INT_DIVIDES_0]);;

let CONGRUENCE_SUBGROUP_1_NEG_1 = prove
 (`!n. ring_mat2 (-- &1) (&0) (&0) (-- &1) IN congruence_subgroup_1 n <=>
       n = 1 \/ n = 2`,
  GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; INT_DIVIDES_0] THEN
  REWRITE_TAC[INTEGER_RULE
   `(-- &1:int == &1) (mod n) <=> n divides &2`] THEN
  REWRITE_TAC[GSYM num_divides] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  MESON_TAC[prime; PRIME_2; DIVIDES_1; DIVIDES_REFL]);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_NEG_1 = prove
 (`!n. ring_mat2 (-- &1) (&0) (&0) (-- &1) IN
       principal_congruence_subgroup n <=>
       n = 1 \/ n = 2`,
  GEN_TAC THEN REWRITE_TAC[GSYM CONGRUENCE_SUBGROUP_1_NEG_1] THEN
  REWRITE_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_1_MAT2; INT_DIVIDES_0]);;

let CONGRUENCE_SUBGROUP_0_NEG = prove
 (`!n g. group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1)) g IN
         congruence_subgroup_0 n <=>
         g IN congruence_subgroup_0 n`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; MODULAR_GROUP_NEG_1_MUL;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_RNEG] THEN
  REWRITE_TAC[INT_ARITH `--a * --d - --b * --c:int = a * d - b * c`]);;

let CONGRUENCE_SUBGROUP_0_TRANSLATION = prove
 (`!n b. ring_mat2 (&1) b (&0) (&1) IN congruence_subgroup_0 n`,
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_0] THEN
  INT_ARITH_TAC);;

let CONGRUENCE_SUBGROUP_1_TRANSLATION = prove
 (`!n b. ring_mat2 (&1) b (&0) (&1) IN congruence_subgroup_1 n`,
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; INT_DIVIDES_0;
              INT_CONG_REFL] THEN
  INT_ARITH_TAC);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_TRANSLATION = prove
 (`!n b. ring_mat2 (&1) b (&0) (&1) IN principal_congruence_subgroup n <=>
         &n divides b`,
  REWRITE_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2; INT_DIVIDES_0;
              INT_CONG_REFL] THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN INT_ARITH_TAC);;

let SL2_T_IN_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. sl2_t IN congruence_subgroup_0 n`,
  REWRITE_TAC[sl2_t; CONGRUENCE_SUBGROUP_0_TRANSLATION]);;

let SL2_T_IN_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. sl2_t IN congruence_subgroup_1 n`,
  REWRITE_TAC[sl2_t; CONGRUENCE_SUBGROUP_1_TRANSLATION]);;

let SL2_S_IN_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. sl2_s IN congruence_subgroup_0 n <=> n = 1`,
  GEN_TAC THEN REWRITE_TAC[sl2_s; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN INT_ARITH_TAC);;

let CONGRUENCE_SUBGROUP_0_SUBSET = prove
 (`!m n. congruence_subgroup_0 m SUBSET congruence_subgroup_0 n <=>
         n divides m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_divides] THEN EQ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mat2 (&1) (&0) (&m) (&1):int^2^2`) THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_REFL] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> p /\ q) ==> q`) THEN INT_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_0] THEN
    MESON_TAC[INT_DIVIDES_TRANS]]);;

let CONGRUENCE_SUBGROUP_1_SUBSET = prove
 (`!m n. congruence_subgroup_1 m SUBSET congruence_subgroup_1 n <=>
         n divides m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_divides] THEN EQ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mat2 (&1) (&0) (&m) (&1):int^2^2`) THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; INT_DIVIDES_REFL;
                INT_CONG_REFL] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> p /\ q) ==> q`) THEN INT_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE]);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_SUBSET = prove
 (`!m n. principal_congruence_subgroup m SUBSET
         principal_congruence_subgroup n <=>
         n divides m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_divides] THEN EQ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mat2 (&1) (&0) (&m) (&1):int^2^2`) THEN
    REWRITE_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2; INT_DIVIDES_REFL;
                INT_CONG_REFL; INT_DIVIDES_0] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> p /\ q) ==> q`) THEN INT_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
    DISCH_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE]);;

let CONGRUENCE_SUBGROUP_0_INTER = prove
 (`!m n. congruence_subgroup_0 m INTER congruence_subgroup_0 n =
         congruence_subgroup_0 (lcm(m,n))`,
  REWRITE_TAC[EXTENSION; IN_INTER; IN_CONGRUENCE_SUBGROUP_0; NUM_LCM;
              INT_LCM_DIVIDES] THEN
  MESON_TAC[]);;

let CONGRUENCE_SUBGROUP_1_INTER = prove
 (`!m n. congruence_subgroup_1 m INTER congruence_subgroup_1 n =
         congruence_subgroup_1 (lcm(m,n))`,
  REWRITE_TAC[EXTENSION; IN_INTER; IN_CONGRUENCE_SUBGROUP_1; NUM_LCM;
              INT_LCM_DIVIDES;
              INTEGER_RULE `(x:int == y) (mod n) <=> n divides (x - y)`] THEN
  MESON_TAC[]);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_INTER = prove
 (`!m n. principal_congruence_subgroup m INTER
         principal_congruence_subgroup n =
         principal_congruence_subgroup (lcm(m,n))`,
  REWRITE_TAC[EXTENSION; IN_INTER; IN_PRINCIPAL_CONGRUENCE_SUBGROUP; NUM_LCM;
              INT_LCM_DIVIDES;
              INTEGER_RULE `(x:int == y) (mod n) <=> n divides (x - y)`] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map of Gamma_0(n) to the units mod n. For g in Gamma_0(n) the         *)
(* diagonal entries are units mod n, inverse to each other, and              *)
(* g |-> g$2$2 is multiplicative mod n; every unit occurs, and Gamma_1(n)    *)
(* is the set of the g with g$2$2 == 1.                                      *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_COPRIME = prove
 (`!n g. g IN congruence_subgroup_0 n
         ==> coprime(g$1$1,&n) /\ coprime(g$2$2,&n)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_0_DIAGONAL = prove
 (`!n g. g IN congruence_subgroup_0 n
         ==> (g$1$1 * g$2$2 == &1) (mod &n)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL = prove
 (`!n g h.
        g IN congruence_subgroup_0 n /\ h IN congruence_subgroup_0 n
        ==> ((group_mul modular_group g h)$1$1 == g$1$1 * h$1$1) (mod &n) /\
            ((group_mul modular_group g h)$2$2 == g$2$2 * h$2$2) (mod &n)`,
  REWRITE_TAC[MODULAR_GROUP_MUL_COMPONENT; IN_CONGRUENCE_SUBGROUP_0] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o CONJUNCT2)) THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_0_INV_DIAGONAL = prove
 (`!n g. g IN congruence_subgroup_0 n
         ==> ((group_inv modular_group g)$1$1 * g$1$1 == &1) (mod &n) /\
             ((group_inv modular_group g)$2$2 * g$2$2 == &1) (mod &n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONGRUENCE_SUBGROUP_0_DIAGONAL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CONGRUENCE_SUBGROUP_0]) THEN
  ASM_SIMP_TAC[MODULAR_GROUP_INV_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let IN_CONGRUENCE_SUBGROUP_1_ALT = prove
 (`!n g. g IN congruence_subgroup_1 n <=>
         g IN congruence_subgroup_0 n /\ (g$2$2 == &1) (mod &n)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_1_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS = prove
 (`!n d:int.
        coprime(d,&n)
        ==> ?g. g IN congruence_subgroup_0 n /\ g$2$1 = &n /\ g$2$2 = d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a b:int. a * d - b * &n = &1` STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 a b (&n) d:int^2^2` THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                  INT_DIVIDES_REFL]);;

let CONGRUENCE_SUBGROUP_0_DIV_IN_CONGRUENCE_SUBGROUP_1 = prove
 (`!n g h.
        g IN congruence_subgroup_0 n /\ h IN congruence_subgroup_0 n
        ==> (group_div modular_group g h IN congruence_subgroup_1 n <=>
             (g$2$2 == h$2$2) (mod &n))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; group_div] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Gamma_1(n) is normal in Gamma_0(n) and Gamma(n) in the modular group,     *)
(* in terms of conjugates.                                                   *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_1_CONJUGATION = prove
 (`!n g h.
        g IN congruence_subgroup_0 n /\ h IN congruence_subgroup_1 n
        ==> group_conjugation modular_group g h IN congruence_subgroup_1 n`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; group_conjugation] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_CONGRUENCE_SUBGROUP_1_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_CONJUGATION = prove
 (`!n g h.
        g IN group_carrier modular_group /\
        h IN principal_congruence_subgroup n
        ==> group_conjugation modular_group g h IN
            principal_congruence_subgroup n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NORMAL_SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP) THEN
  REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map g |-> g$2$2 rem &n is a homomorphism of the group Gamma_0(n)      *)
(* onto the group of units of integer_mod_ring n, with kernel Gamma_1(n);    *)
(* so the quotient is isomorphic to that unit group, and the index of        *)
(* Gamma_1(n) in Gamma_0(n) is phi(n) for n > 0.                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_EPIMORPHISM_CONGRUENCE_SUBGROUP_0_UNIT_GROUP = prove
 (`!n. group_epimorphism
        (subgroup_generated modular_group (congruence_subgroup_0 n),
         unit_group(integer_mod_ring n))
        (\g:int^2^2. g$2$2 rem &n)`,
  GEN_TAC THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_ALT; GROUP_HOMOMORPHISM; group_image] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM; INT_COPRIME_LREM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[CONGRUENCE_SUBGROUP_0_COPRIME];
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
    SIMP_TAC[CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL];
    X_GEN_TAC `d:int` THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    MP_TAC(SPECL [`n:num`; `d:int`] CONGRUENCE_SUBGROUP_0_COPRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ]]);;

let GROUP_KERNEL_CONGRUENCE_SUBGROUP_0_UNIT_GROUP = prove
 (`!n. group_kernel
        (subgroup_generated modular_group (congruence_subgroup_0 n),
         unit_group(integer_mod_ring n))
        (\g:int^2^2. g$2$2 rem &n) =
       congruence_subgroup_1 n`,
  GEN_TAC THEN REWRITE_TAC[group_kernel] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING_CLAUSES; INT_REM_EQ] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_1_ALT]);;

let NORMAL_SUBGROUP_OF_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. congruence_subgroup_1 n normal_subgroup_of
       subgroup_generated modular_group (congruence_subgroup_0 n)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM GROUP_KERNEL_CONGRUENCE_SUBGROUP_0_UNIT_GROUP] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
  MP_TAC(SPEC `n:num` GROUP_EPIMORPHISM_CONGRUENCE_SUBGROUP_0_UNIT_GROUP) THEN
  SIMP_TAC[group_epimorphism]);;

let ISOMORPHIC_GROUP_QUOTIENT_CONGRUENCE_SUBGROUP_1 = prove
 (`!n. quotient_group
        (subgroup_generated modular_group (congruence_subgroup_0 n))
        (congruence_subgroup_1 n) isomorphic_group
       unit_group(integer_mod_ring n)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM GROUP_KERNEL_CONGRUENCE_SUBGROUP_0_UNIT_GROUP] THEN
  MATCH_MP_TAC FIRST_GROUP_EPIMORPHISM_THEOREM THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_CONGRUENCE_SUBGROUP_0_UNIT_GROUP]);;

let INDEX_CONGRUENCE_SUBGROUP_1_IN_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. ~(n = 0)
       ==> group_cosets
            (subgroup_generated modular_group (congruence_subgroup_0 n))
            (congruence_subgroup_1 n) HAS_SIZE phi n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` ISOMORPHIC_GROUP_QUOTIENT_CONGRUENCE_SUBGROUP_1) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  SIMP_TAC[QUOTIENT_GROUP_CARRIER; NORMAL_SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
           UNIT_GROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th]) THEN
  ASM_SIMP_TAC[HAS_SIZE_INTEGER_MOD_RING_UNITS]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation by the matrix a = ring_mat2 (&d) (&0) (&0) (&1): for g in     *)
(* the subgroup of level n d there is g' in the subgroup of level n with     *)
(* a g = g' a and with the same diagonal entries: for                        *)
(* g = ring_mat2 a b (n d k) e it is g' = ring_mat2 a (d b) (n k) e. For a   *)
(* function f invariant under the subgroup of level n this makes f(d z)      *)
(* invariant under the subgroup of level n d.                                *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_DILATION = prove
 (`!n d g.
        g IN congruence_subgroup_0 (n * d)
        ==> ?g'. g' IN congruence_subgroup_0 n /\
                 g'$1$1 = g$1$1 /\ g'$2$2 = g$2$2 /\
                 ring_matrix_mul integer_ring
                   (ring_mat2 (&d) (&0) (&0) (&1)) g =
                 ring_matrix_mul integer_ring
                   g' (ring_mat2 (&d) (&0) (&0) (&1))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              GSYM INT_OF_NUM_MUL; int_divides] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k:int`)) THEN
  EXISTS_TAC `ring_mat2 a (&d * b) (&n * k) e:int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let CONGRUENCE_SUBGROUP_1_DILATION = prove
 (`!n d g.
        g IN congruence_subgroup_1 (n * d)
        ==> ?g'. g' IN congruence_subgroup_1 n /\
                 g'$1$1 = g$1$1 /\ g'$2$2 = g$2$2 /\
                 ring_matrix_mul integer_ring
                   (ring_mat2 (&d) (&0) (&0) (&1)) g =
                 ring_matrix_mul integer_ring
                   g' (ring_mat2 (&d) (&0) (&0) (&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONGRUENCE_SUBGROUP_0_DILATION) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `((g:int^2^2)$2$2 == &1) (mod &(n * d))` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_DILATION = prove
 (`!n d g.
        g IN principal_congruence_subgroup (n * d)
        ==> ?g'. g' IN principal_congruence_subgroup n /\
                 g'$1$1 = g$1$1 /\ g'$2$2 = g$2$2 /\
                 ring_matrix_mul integer_ring
                   (ring_mat2 (&d) (&0) (&0) (&1)) g =
                 ring_matrix_mul integer_ring
                   g' (ring_mat2 (&d) (&0) (&0) (&1))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(&n * &d:int) divides c` THEN
  GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `ring_mat2 a (&d * b) (&n * k) e:int^2^2` THEN
  REWRITE_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REWRITE_TAC[INTEGER_RULE `(n:int) divides n * k`] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * e - b * (&n * &d) * k:int = &1` THEN
    CONV_TAC INT_RING;
    UNDISCH_TAC `(a:int == &1) (mod (&n * &d))` THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(&n * &d:int) divides b` THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(e:int == &1) (mod (&n * &d))` THEN CONV_TAC INTEGER_RULE;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation by the Fricke matrix w = ring_mat2 (&0) (-- &1) (&n) (&0):    *)
(* for g in Gamma_0(n) there is g' in Gamma_0(n) with w g = g' w and with    *)
(* the diagonal entries exchanged: for g = ring_mat2 a b (n k) e it is       *)
(* g' = ring_mat2 e (--k) (--(n b)) a. The same holds for Gamma_1(n), and    *)
(* w w is the scalar matrix -n.                                              *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_FRICKE = prove
 (`!n g. g IN congruence_subgroup_0 n
         ==> ?g'. g' IN congruence_subgroup_0 n /\
                  g'$1$1 = g$2$2 /\ g'$2$2 = g$1$1 /\
                  ring_matrix_mul integer_ring
                    (ring_mat2 (&0) (-- &1) (&n) (&0)) g =
                  ring_matrix_mul integer_ring
                    g' (ring_mat2 (&0) (-- &1) (&n) (&0))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              int_divides] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k:int`)) THEN
  EXISTS_TAC `ring_mat2 e (--k) (--(&n * b)) a:int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REWRITE_TAC[INTEGER_RULE `(n:int) divides --(n * b)`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let CONGRUENCE_SUBGROUP_1_FRICKE = prove
 (`!n g. g IN congruence_subgroup_1 n
         ==> ?g'. g' IN congruence_subgroup_1 n /\
                  g'$1$1 = g$2$2 /\ g'$2$2 = g$1$1 /\
                  ring_matrix_mul integer_ring
                    (ring_mat2 (&0) (-- &1) (&n) (&0)) g =
                  ring_matrix_mul integer_ring
                    g' (ring_mat2 (&0) (-- &1) (&n) (&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_CONGRUENCE_SUBGROUP_1_ALT]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONGRUENCE_SUBGROUP_0_FRICKE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CONGRUENCE_SUBGROUP_1]) THEN
  ASM_REWRITE_TAC[]);;

let FRICKE_MATRIX_SQUARE = prove
 (`!n. ring_matrix_mul integer_ring
         (ring_mat2 (&0) (-- &1) (&n) (&0))
         (ring_mat2 (&0) (-- &1) (&n) (&0)) =
       ring_mat2 (-- &n) (&0) (&0) (-- &n)`,
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cosets. For g and h in the modular group, g h^-1 is in Gamma_0(n) iff     *)
(* the lower rows of g and h are proportional mod n, in Gamma_1(n) iff       *)
(* they are congruent, and in Gamma(n) iff g and h are congruent; these      *)
(* are the conditions for the cosets of g and h to be equal. (The lower rows *)
(* mod n are the pairs (c,d) with gcd(c,d) coprime to n:                     *)
(* MODULAR_GROUP_LOWER_ROW_MOD of Modular/modular_group.ml.)                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_DIV_IN_CONGRUENCE_SUBGROUP_0 = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (group_div modular_group g h IN congruence_subgroup_0 n <=>
             (g$2$1 * h$2$2 == h$2$1 * g$2$2) (mod &n))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; group_div] THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let GROUP_DIV_IN_CONGRUENCE_SUBGROUP_1 = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (group_div modular_group g h IN congruence_subgroup_1 n <=>
             (g$2$1 == h$2$1) (mod &n) /\ (g$2$2 == h$2$2) (mod &n))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; group_div] THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let GROUP_DIV_IN_PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (group_div modular_group g h IN
             principal_congruence_subgroup n <=>
             (g$1$1 == h$1$1) (mod &n) /\ (g$1$2 == h$1$2) (mod &n) /\
             (g$2$1 == h$2$1) (mod &n) /\ (g$2$2 == h$2$2) (mod &n))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; group_div] THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let RIGHT_COSET_CONGRUENCE_SUBGROUP_0_EQ = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (right_coset modular_group (congruence_subgroup_0 n) g =
             right_coset modular_group (congruence_subgroup_0 n) h <=>
             (g$2$1 * h$2$2 == h$2$1 * g$2$2) (mod &n))`,
  SIMP_TAC[RIGHT_COSET_EQ; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
           GROUP_DIV_IN_CONGRUENCE_SUBGROUP_0]);;

let RIGHT_COSET_CONGRUENCE_SUBGROUP_1_EQ = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (right_coset modular_group (congruence_subgroup_1 n) g =
             right_coset modular_group (congruence_subgroup_1 n) h <=>
             (g$2$1 == h$2$1) (mod &n) /\ (g$2$2 == h$2$2) (mod &n))`,
  SIMP_TAC[RIGHT_COSET_EQ; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
           GROUP_DIV_IN_CONGRUENCE_SUBGROUP_1]);;

let RIGHT_COSET_PRINCIPAL_CONGRUENCE_SUBGROUP_EQ = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (right_coset modular_group (principal_congruence_subgroup n) g =
             right_coset modular_group (principal_congruence_subgroup n) h <=>
             (g$1$1 == h$1$1) (mod &n) /\ (g$1$2 == h$1$2) (mod &n) /\
             (g$2$1 == h$2$1) (mod &n) /\ (g$2$2 == h$2$2) (mod &n))`,
  SIMP_TAC[RIGHT_COSET_EQ; SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP;
           GROUP_DIV_IN_PRINCIPAL_CONGRUENCE_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Widths of cusps. The conjugate g T^h g^-1 of a translation by an          *)
(* element g of the modular group with first column (a,c) is the matrix      *)
(* with the rows (1 - a c h, a^2 h) and (-c^2 h, 1 + a c h). It is in        *)
(* Gamma_0(n) iff n divides h c^2, in Gamma_1(n) iff n divides h c, and in   *)
(* Gamma(n) iff n divides h; for n > 0 the h for which it is in Gamma_0(n)   *)
(* or Gamma_1(n) are the multiples of n / gcd(n,c^2) or n / gcd(n,c).        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_CONJUGATION_TRANSLATION = prove
 (`!g h. g IN group_carrier modular_group
         ==> group_conjugation modular_group g (ring_mat2 (&1) h (&0) (&1)) =
             ring_mat2 (&1 - g$1$1 * g$2$1 * h) (g$1$1 pow 2 * h)
                       (--(g$2$1 pow 2 * h)) (&1 + g$1$1 * g$2$1 * h)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; group_conjugation;
              RING_MAT2_COMPONENT] THEN
  SIMP_TAC[MODULAR_GROUP; RING_MAT2_EQ] THEN CONV_TAC INT_RING);;

let CONGRUENCE_SUBGROUP_0_CONJUGATION_TRANSLATION = prove
 (`!n g h.
        g IN group_carrier modular_group
        ==> (group_conjugation modular_group g (ring_mat2 (&1) h (&0) (&1)) IN
             congruence_subgroup_0 n <=>
             &n divides h * g$2$1 pow 2)`,
  SIMP_TAC[MODULAR_GROUP_CONJUGATION_TRANSLATION;
           IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INTEGER_RULE
   `(n:int) divides --(c * h) <=> n divides h * c`] THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN CONV_TAC INT_RING);;

let CONGRUENCE_SUBGROUP_1_CONJUGATION_TRANSLATION = prove
 (`!n g h.
        g IN group_carrier modular_group
        ==> (group_conjugation modular_group g (ring_mat2 (&1) h (&0) (&1)) IN
             congruence_subgroup_1 n <=>
             &n divides h * g$2$1)`,
  SIMP_TAC[MODULAR_GROUP_CONJUGATION_TRANSLATION;
           IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
                           RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_CONJUGATION_TRANSLATION = prove
 (`!n g h.
        g IN group_carrier modular_group
        ==> (group_conjugation modular_group g (ring_mat2 (&1) h (&0) (&1)) IN
             principal_congruence_subgroup n <=>
             &n divides h)`,
  SIMP_TAC[MODULAR_GROUP_CONJUGATION_TRANSLATION;
           IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2] THEN
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
                           RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_0_CUSP_WIDTH = prove
 (`!n g h.
        ~(n = 0) /\ g IN group_carrier modular_group
        ==> (group_conjugation modular_group g (ring_mat2 (&1) h (&0) (&1)) IN
             congruence_subgroup_0 n <=>
             (&n div gcd(&n,g$2$1 pow 2)) divides h)`,
  SIMP_TAC[CONGRUENCE_SUBGROUP_0_CONJUGATION_TRANSLATION;
           INT_DIVIDES_MUL_DIV_GCD; INT_OF_NUM_EQ]);;

let CONGRUENCE_SUBGROUP_1_CUSP_WIDTH = prove
 (`!n g h.
        ~(n = 0) /\ g IN group_carrier modular_group
        ==> (group_conjugation modular_group g (ring_mat2 (&1) h (&0) (&1)) IN
             congruence_subgroup_1 n <=>
             (&n div gcd(&n,g$2$1)) divides h)`,
  SIMP_TAC[CONGRUENCE_SUBGROUP_1_CONJUGATION_TRANSLATION;
           INT_DIVIDES_MUL_DIV_GCD; INT_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Regular cusps. The matrix -g T^h g^-1 is in Gamma_0(n) iff g T^h g^-1     *)
(* is, since -I is in Gamma_0(n). It is in Gamma_1(n) only if n divides 4,   *)
(* and in Gamma(n) only if n divides 2; for n = 4 it can be in Gamma_1(n)    *)
(* without g T^h g^-1 being there (an irregular cusp).                       *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_1_NEG_CONJUGATION_TRANSLATION = prove
 (`!n g h.
        g IN group_carrier modular_group
        ==> (group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1))
               (group_conjugation modular_group g
                  (ring_mat2 (&1) h (&0) (&1))) IN
             congruence_subgroup_1 n <=>
             n divides 4 /\ &n divides h * g$2$1 pow 2 /\
             (g$1$1 * g$2$1 * h == &2) (mod &n))`,
  SIMP_TAC[MODULAR_GROUP_CONJUGATION_TRANSLATION; MODULAR_GROUP_NEG_1_MUL;
           IN_CONGRUENCE_SUBGROUP_1_MAT2; num_divides] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INTEGER_RULE
               `(--(&1 - x):int == &1) (mod n) <=> (x == &2) (mod n)`;
              INTEGER_RULE
               `(--(&1 + x):int == &1) (mod n) <=> (x == -- &2) (mod n)`;
              INTEGER_RULE
               `(n:int) divides --(--(c * h)) <=> n divides h * c`] THEN
  MATCH_MP_TAC(TAUT
   `e /\ (p /\ r <=> s /\ p) ==> (e /\ p /\ q /\ r <=> s /\ q /\ p)`) THEN
  CONJ_TAC THENL
   [CONV_TAC INT_RING;
    SPEC_TAC(`(g:int^2^2)$1$1 * g$2$1 * h`,`x:int`) THEN
    CONV_TAC INTEGER_RULE]);;

let CONGRUENCE_SUBGROUP_1_REGULAR_CUSPS = prove
 (`!n g h.
        ~(n divides 4) /\ g IN group_carrier modular_group
        ==> ~(group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1))
                (group_conjugation modular_group g
                   (ring_mat2 (&1) h (&0) (&1))) IN
              congruence_subgroup_1 n)`,
  SIMP_TAC[CONGRUENCE_SUBGROUP_1_NEG_CONJUGATION_TRANSLATION]);;

let CONGRUENCE_SUBGROUP_1_IRREGULAR_CUSP = prove
 (`group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1))
     (group_conjugation modular_group
        (ring_mat2 (&1) (&0) (&2) (&1)) sl2_t) IN
   congruence_subgroup_1 4`,
  MP_TAC(SPECL [`4`; `ring_mat2 (&1) (&0) (&2) (&1):int^2^2`; `&1:int`]
    CONGRUENCE_SUBGROUP_1_NEG_CONJUGATION_TRANSLATION) THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT; GSYM sl2_t] THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIVIDES_REFL; INT_DIVIDES_REFL; INT_CONG_REFL]);;

let PRINCIPAL_CONGRUENCE_SUBGROUP_NEG_CONJUGATION_TRANSLATION = prove
 (`!n g h.
        g IN group_carrier modular_group
        ==> (group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1))
               (group_conjugation modular_group g
                  (ring_mat2 (&1) h (&0) (&1))) IN
             principal_congruence_subgroup n <=>
             n divides 2 /\ &n divides h)`,
  SIMP_TAC[MODULAR_GROUP_CONJUGATION_TRANSLATION; MODULAR_GROUP_NEG_1_MUL;
           IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2; num_divides] THEN
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
                           RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `h:int`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[INTEGER_RULE
               `(--(&1 - x):int == &1) (mod n) <=> (x == &2) (mod n)`;
              INTEGER_RULE
               `(--(&1 + x):int == &1) (mod n) <=> (x == -- &2) (mod n)`;
              INTEGER_RULE
               `(n:int) divides --(--(c * h)) <=> n divides h * c`;
              INTEGER_RULE
               `(n:int) divides --(c * h) <=> n divides h * c`] THEN
  MATCH_MP_TAC(TAUT `e /\ (p <=> q) ==> (e /\ p <=> q)`) THEN
  CONJ_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
  EQ_TAC THENL [STRIP_TAC; CONV_TAC INTEGER_RULE] THEN
  SUBGOAL_THEN `(&n:int) divides h` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&n:int) divides &2 * a * c * h` ASSUME_TAC THENL
     [UNDISCH_TAC `(a * c * h:int == -- &2) (mod &n)` THEN
      UNDISCH_TAC `(a * c * h:int == &2) (mod &n)` THEN
      SPEC_TAC(`a * c * h:int`,`z:int`) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `h:int = d pow 2 * (h * a pow 2) + b pow 2 * (h * c pow 2) -
              (b * d) * (&2 * a * c * h)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
      ASM_SIMP_TAC[INT_DIVIDES_ADD; INT_DIVIDES_SUB; INT_DIVIDES_LMUL]];
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a * c * h:int == &2) (mod &n)` THEN
    SUBGOAL_THEN `(&n:int) divides a * c * h` MP_TAC THENL
     [ASM_SIMP_TAC[INT_DIVIDES_LMUL];
      SPEC_TAC(`a * c * h:int`,`z:int`) THEN CONV_TAC INTEGER_RULE]]);;

(* ------------------------------------------------------------------------- *)
(* The cusps of Gamma_0(n). The stabilizer of +i oo in the modular group     *)
(* is Gamma_0(0), the matrices T^j and -T^j. Two elements g and h of the     *)
(* modular group, with the lower rows (c,d) and (c',d'), give the same       *)
(* cusp, h = x g t with x in Gamma_0(n) and t in Gamma_0(0), iff             *)
(* gcd(c c',n) divides c d' - c' d; then t can be taken as a translation.    *)
(* ------------------------------------------------------------------------- *)

let IN_CONGRUENCE_SUBGROUP_0_ZERO = prove
 (`!g. g IN congruence_subgroup_0 0 <=>
       ?j. g = ring_mat2 (&1) j (&0) (&1) \/
           g = ring_mat2 (-- &1) j (&0) (-- &1)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INT_DIVIDES_ZERO; RING_MAT2_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  ASM_CASES_TAC `c:int = &0` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_EQ_1] THEN
  MESON_TAC[]);;

let CONGRUENCE_SUBGROUP_0_SAME_CUSP_TRANSLATION = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> ((?x j. x IN congruence_subgroup_0 n /\
                    h = group_mul modular_group x
                          (group_mul modular_group g
                             (ring_mat2 (&1) j (&0) (&1)))) <=>
             gcd(g$2$1 * h$2$1,&n) divides g$2$1 * h$2$2 - h$2$1 * g$2$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `j:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
                IN_CONGRUENCE_SUBGROUP_0_MAT2; MODULAR_GROUP;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`;
      `p:int`; `q:int`; `r:int`; `s:int`] THEN
    DISCH_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    DISCH_TAC THEN
    SUBGOAL_THEN
     `?j. ((h:int^2^2)$2$1 * ((g:int^2^2)$2$1 * j + g$2$2 * &1) ==
           (g$2$1 * &1 + g$2$2 * &0) * h$2$2) (mod &n)`
    STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN
      SPEC_TAC(`(h:int^2^2)$2$2`,`d':int`) THEN
      SPEC_TAC(`(h:int^2^2)$2$1`,`c':int`) THEN
      SPEC_TAC(`(g:int^2^2)$2$2`,`d:int`) THEN
      SPEC_TAC(`(g:int^2^2)$2$1`,`c:int`) THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`group_div modular_group h
        (group_mul modular_group g (ring_mat2 (&1) j (&0) (&1)))`;
      `j:int`] THEN
    ASM_SIMP_TAC[GROUP_DIV_IN_CONGRUENCE_SUBGROUP_0; GROUP_MUL;
                 MODULAR_GROUP_TRANSLATION; MODULAR_GROUP_MUL_COMPONENT;
                 RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                 GROUP_MUL_RID; MODULAR_GROUP_TRANSLATION]]);;

let CONGRUENCE_SUBGROUP_0_SAME_CUSP = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> ((?x t. x IN congruence_subgroup_0 n /\
                    t IN congruence_subgroup_0 0 /\
                    h = group_mul modular_group x
                          (group_mul modular_group g t)) <=>
             gcd(g$2$1 * h$2$1,&n) divides g$2$1 * h$2$2 - h$2$1 * g$2$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_CONGRUENCE_SUBGROUP_0_ZERO] THEN
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `t:int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
                IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`;
      `p:int`; `q:int`; `r:int`; `s:int`] THEN
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[MODULAR_GROUP; RING_MAT2_COMPONENT] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[GSYM CONGRUENCE_SUBGROUP_0_SAME_CUSP_TRANSLATION] THEN
    MESON_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION]]);;

let CONGRUENCE_SUBGROUP_0_DOUBLE_COSET_EQ = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (group_setmul modular_group
               (right_coset modular_group (congruence_subgroup_0 n) g)
               (congruence_subgroup_0 0) =
             group_setmul modular_group
               (right_coset modular_group (congruence_subgroup_0 n) h)
               (congruence_subgroup_0 0) <=>
             gcd(g$2$1 * h$2$1,&n) divides g$2$1 * h$2$2 - h$2$1 * g$2$2)`,
  SIMP_TAC[GROUP_SETMUL_RIGHT_COSET_EQ; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
           CONGRUENCE_SUBGROUP_0_SAME_CUSP]);;

(* ------------------------------------------------------------------------- *)
(* Normal form of the cusps of Gamma_0(n): gcd(c,n) is the same for all      *)
(* matrices of a class; a class contains a matrix with the entry gcd(c,n)    *)
(* at (2,1); and two matrices with the first columns (a,e) and (a',e),       *)
(* e > 0 a divisor of n, are in the same class iff                           *)
(* a == a' (mod gcd(e,n DIV e)). Conversely every residue coprime to a       *)
(* modulus m is the residue of the upper left entry of a matrix with a       *)
(* given nonzero entry at (2,1) (MODULAR_GROUP_FIRST_COLUMN_MOD of           *)
(* Modular/modular_group.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_SAME_CUSP_GCD = prove
 (`!n g x t.
        x IN congruence_subgroup_0 n /\ t IN congruence_subgroup_0 0
        ==> gcd((group_mul modular_group x (group_mul modular_group g t))$2$1,
                &n) =
            gcd(g$2$1,&n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_ZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `j:int` (DISJ_CASES_THEN SUBST1_TAC))) THEN
  SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
  SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; MODULAR_GROUP;
              RING_MAT2_COMPONENT] THEN
  SIMP_TAC[GSYM INT_DIVIDES_ANTISYM_POS; INT_GCD_POS] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_0_CUSP_NORMAL_FORM = prove
 (`!n g. g IN group_carrier modular_group
         ==> ?x. x IN congruence_subgroup_0 n /\
                 (group_mul modular_group x g)$2$1 = gcd(g$2$1,&n)`,
  GEN_TAC THEN REWRITE_TAC[MODULAR_GROUP_MUL_COMPONENT] THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:int`; `&n:int`] INT_GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `e = gcd(c:int,&n)` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:int`; `n1:int`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `e:int = &0` THENL
   [EXISTS_TAC `ring_mat2 (&1) (&0) (&0) (&1):int^2^2` THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                INT_DIVIDES_0] THEN
    MAP_EVERY UNDISCH_TAC [`c:int = c1 * e`; `e:int = &0`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `?r0 s0:int. n1 * a * r0 + c1 * s0 = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(c1:int,n1)` THEN
    UNDISCH_TAC `a * d - b * c:int = &1` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`e:int`; `s0:int`; `n1 * a:int`]
    INT_COPRIME_ADD_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `n1 * a * r0 + c1 * s0:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  ABBREV_TAC `s:int = s0 + t * n1 * a` THEN
  ABBREV_TAC `r:int = r0 - t * c1` THEN
  SUBGOAL_THEN `n1 * a * r + c1 * s:int = &1` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["r"; "s"] THEN
    UNDISCH_TAC `n1 * a * r0 + c1 * s0:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `?p q:int. p * s - q * (&n * r) = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `n1 * a * r + c1 * s:int = &1` THEN
    UNDISCH_TAC `coprime(e:int,s)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 p q (&n * r) s:int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`n1 * a * r + c1 * s:int = &1`; `&n:int = n1 * e`;
      `c:int = c1 * e`] THEN
    CONV_TAC INT_RING]);;

let CONGRUENCE_SUBGROUP_0_CUSP_NORMAL_FORM_DIVISOR = prove
 (`!n g. g IN group_carrier modular_group
         ==> ?e x. e divides n /\ x IN congruence_subgroup_0 n /\
                   (group_mul modular_group x g)$2$1 = &e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `g:int^2^2`]
    CONGRUENCE_SUBGROUP_0_CUSP_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`num_of_int(gcd((g:int^2^2)$2$1,&n))`; `x:int^2^2`] THEN
  ASM_SIMP_TAC[num_divides; INT_OF_NUM_OF_INT; INT_GCD_POS;
               INT_GCD_DIVIDES]);;

let CONGRUENCE_SUBGROUP_0_SAME_CUSP_DIVISOR = prove
 (`!n e g h.
        ~(e = 0) /\ e divides n /\
        g IN group_carrier modular_group /\ h IN group_carrier modular_group /\
        g$2$1 = &e /\ h$2$1 = &e
        ==> ((?x t. x IN congruence_subgroup_0 n /\
                    t IN congruence_subgroup_0 0 /\
                    h = group_mul modular_group x
                          (group_mul modular_group g t)) <=>
             (g$1$1 == h$1$1) (mod &(gcd(e,n DIV e))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_SAME_CUSP] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  ASM_SIMP_TAC[DIV_MULT; GSYM INT_OF_NUM_MUL; NUM_GCD; INT_GCD_LMUL;
               INT_ABS_NUM; GSYM INT_SUB_LDISTRIB; INT_DIVIDES_LMUL2_EQ;
               INT_OF_NUM_EQ] THEN
  MAP_EVERY UNDISCH_TAC
   [`(h:int^2^2)$2$1 = &e`; `(g:int^2^2)$2$1 = &e`;
    `h IN group_carrier modular_group`;
    `g IN group_carrier modular_group`] THEN
  SPEC_TAC(`h:int^2^2`,`h:int^2^2`) THEN
  SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  UNDISCH_TAC `a' * d' - b' * &e:int = &1` THEN
  UNDISCH_TAC `a * d - b * &e:int = &1` THEN
  SPEC_TAC(`&m:int`,`m:int`) THEN SPEC_TAC(`&e:int`,`e:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The number of cusps of Gamma_0(n), n > 0, is the sum over the divisors    *)
(* d of n of phi(gcd(d,n DIV d)): first for the image of any function dc     *)
(* on the modular group such that dc g = dc h iff g and h give the same      *)
(* cusp, then for the set of the double cosets (there are two of them if     *)
(* n is prime), and as the existence of a set of representatives of that     *)
(* size.                                                                     *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS_GEN = prove
 (`!n (dc:int^2^2->A).
        ~(n = 0) /\
        (!g h. g IN group_carrier modular_group /\
               h IN group_carrier modular_group
               ==> (dc g = dc h <=>
                    ?x t. x IN congruence_subgroup_0 n /\
                          t IN congruence_subgroup_0 0 /\
                          h = group_mul modular_group x
                                (group_mul modular_group g t)))
        ==> IMAGE dc (group_carrier modular_group) HAS_SIZE
            nsum {d | d divides n} (\d. phi(gcd(d,n DIV d)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?r:num->num->int^2^2.
        !e u. e divides n /\ coprime(u,gcd(e,n DIV e))
              ==> r e u IN group_carrier modular_group /\
                  (r e u)$2$1 = &e /\
                  ((r e u)$1$1 == &u) (mod &(gcd(e,n DIV e)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_GROUP_FIRST_COLUMN_MOD THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; GSYM num_coprime] THEN
    ASM_MESON_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (dc:int^2^2->A) (group_carrier modular_group) =
    IMAGE (\p. dc ((r:num->num->int^2^2) (FST p) (SND p)))
          {(e,u) | e IN {d | d divides n} /\
                   u IN {u | coprime(u,gcd(e,n DIV e)) /\
                             u < gcd(e,n DIV e)}}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `g:int^2^2`]
      CONGRUENCE_SUBGROUP_0_CUSP_NORMAL_FORM_DIVISOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `x:int^2^2`
      STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `h = group_mul modular_group x g` THEN
    SUBGOAL_THEN `h IN group_carrier modular_group` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    ABBREV_TAC `m = gcd(e,n DIV e)` THEN
    SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(m = 0) /\ m divides e` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[GCD_ZERO; GCD];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`e:num`; `num_of_int((h:int^2^2)$1$1 rem &m)`] THEN
    SUBGOAL_THEN `&(num_of_int((h:int^2^2)$1$1 rem &m)) = h$1$1 rem &m`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `u = num_of_int((h:int^2^2)$1$1 rem &m)` THEN
    SUBGOAL_THEN `coprime(u:num,m) /\ u < m` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[num_coprime; GSYM INT_OF_NUM_LT; INT_COPRIME_LREM] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`e:num`; `h:int^2^2`]
          CONGRUENCE_SUBGROUP_0_COPRIME) THEN
        ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; INT_DIVIDES_REFL] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        UNDISCH_TAC `(m:num) divides e` THEN REWRITE_TAC[num_divides] THEN
        CONV_TAC INTEGER_RULE;
        MATCH_MP_TAC INT_LT_REM THEN ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]];
      ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e:num`; `u:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(dc:int^2^2->A) h` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`x:int^2^2`; `group_id modular_group`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`n:num`; `e:num`; `h:int^2^2`;
                    `(r:num->num->int^2^2) e u`]
        CONGRUENCE_SUBGROUP_0_SAME_CUSP_DIVISOR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC
       `(((r:num->num->int^2^2) e u)$1$1 == (h:int^2^2)$1$1 rem &m)
        (mod &m)` THEN
      MP_TAC(SPECL [`(h:int^2^2)$1$1`; `&m:int`] INT_REM_MOD_SELF) THEN
      SPEC_TAC(`(h:int^2^2)$1$1 rem &m`,`z:int`) THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `u:num`; `e':num`; `u':num`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`e:num`; `u:num`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e':num`; `u':num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?x t. x IN congruence_subgroup_0 n /\
            t IN congruence_subgroup_0 0 /\
            (r:num->num->int^2^2) e' u' =
            group_mul modular_group x (group_mul modular_group (r e u) t)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `e':num = e` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `x:int^2^2` (X_CHOOSE_THEN `t:int^2^2`
       (STRIP_ASSUME_TAC o GSYM))) THEN
      MP_TAC(SPECL [`n:num`; `(r:num->num->int^2^2) e u`;
                    `x:int^2^2`; `t:int^2^2`]
        CONGRUENCE_SUBGROUP_0_SAME_CUSP_GCD) THEN
      ASM_REWRITE_TAC[GSYM NUM_GCD; INT_OF_NUM_EQ] THEN
      ASM_MESON_TAC[DIVIDES_GCD_LEFT];
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `gcd(e,n DIV e)` THEN
    ASM_REWRITE_TAC[num_congruent] THEN
    MP_TAC(SPECL [`n:num`; `e:num`; `(r:num->num->int^2^2) e u`;
                  `(r:num->num->int^2^2) e u'`]
      CONGRUENCE_SUBGROUP_0_SAME_CUSP_DIVISOR) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(((r:num->num->int^2^2) e u')$1$1 == &u')
      (mod &(gcd (e,n DIV e)))` THEN
    UNDISCH_TAC
     `(((r:num->num->int^2^2) e u)$1$1 == &u) (mod &(gcd (e,n DIV e)))` THEN
    CONV_TAC INTEGER_RULE;
    MP_TAC(ISPECL
     [`{d:num | d divides n}`;
      `\d. {u | coprime(u,gcd(d,n DIV d)) /\ u < gcd(d,n DIV d)}`]
     HAS_SIZE_PRODUCT_DEPENDENT_NSUM) THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; GSYM PHI_ALT] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{u:num | u < gcd(d,n DIV d)}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]]);;

let HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS = prove
 (`!n. ~(n = 0)
       ==> {group_setmul modular_group
              (right_coset modular_group (congruence_subgroup_0 n) g)
              (congruence_subgroup_0 0) | g IN group_carrier modular_group}
           HAS_SIZE nsum {d | d divides n} (\d. phi(gcd(d,n DIV d)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
  MATCH_MP_TAC HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS_GEN THEN
  ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET_EQ;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS_PRIME = prove
 (`!p. prime p
       ==> {group_setmul modular_group
              (right_coset modular_group (congruence_subgroup_0 p) g)
              (congruence_subgroup_0 0) | g IN group_carrier modular_group}
           HAS_SIZE 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `{d | d divides p} = {1,p}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[prime; DIVIDES_1; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(1 = p)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[DIV_1; DIV_REFL] THEN
  REWRITE_TAC[GCD_1; PHI_1] THEN CONV_TAC NUM_REDUCE_CONV);;

let CONGRUENCE_SUBGROUP_0_CUSP_REPRESENTATIVES = prove
 (`!n. ~(n = 0)
       ==> ?s. s SUBSET group_carrier modular_group /\
               s HAS_SIZE nsum {d | d divides n} (\d. phi(gcd(d,n DIV d))) /\
               !g. g IN group_carrier modular_group
                   ==> ?!r. r IN s /\
                            ?x t. x IN congruence_subgroup_0 n /\
                                  t IN congruence_subgroup_0 0 /\
                                  g = group_mul modular_group x
                                        (group_mul modular_group r t)`,
  let lemma = prove
   (`!(f:A->B) s n.
          IMAGE f s HAS_SIZE n
          ==> ?t. t SUBSET s /\ t HAS_SIZE n /\
                  !x. x IN s ==> ?!y. y IN t /\ f y = f x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A->B`; `IMAGE (f:A->B) s`; `s:A->bool`]
      SUBSET_IMAGE_INJ) THEN
    REWRITE_TAC[SUBSET_REFL] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A->B`; `t:A->bool`; `n:num`]
        HAS_SIZE_IMAGE_INJ_EQ) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM SET_TAC[]]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_SIZE_CONGRUENCE_SUBGROUP_0_CUSPS) THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN DISCH_THEN(MP_TAC o MATCH_MP lemma) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:int^2^2->bool` THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `r:int^2^2` THEN
  BETA_TAC THEN
  ASM_CASES_TAC `(r:int^2^2) IN s` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `r IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET_EQ;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

(* ------------------------------------------------------------------------- *)
(* Further facts about the congruence subgroups. The cusps of Gamma_0(p) for *)
(* a prime p are those of the identity and of sl2_s: an element of the       *)
(* modular group is x h or x sl2_s h with x in Gamma_0(p) and h upper        *)
(* triangular. Conjugation by an element of Gamma_0(n) preserves Gamma_0(n)  *)
(* and the diagonal entries mod n, and Gamma_0(n) normalizes Gamma_1(n). For *)
(* n > 0 the residue num_of_int(g$2$2 rem &n) of the lower right entry of a  *)
(* matrix of Gamma_0(n) is coprime to n. The three families are closed under *)
(* the change of the signs of the off-diagonal entries. An element of        *)
(* Gamma_0(n) is ring_mat2 a b (&n * s) d with a d - n b s = 1.              *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_PRIME_CUSPS = prove
 (`!p g. prime p /\ g IN group_carrier modular_group
         ==> ?g' x h.
                g' IN congruence_subgroup_0 p /\
                (x = group_id modular_group \/ x = sl2_s) /\
                h IN group_carrier modular_group /\ h$2$1 = &0 /\
                g = group_mul modular_group g'
                      (group_mul modular_group x h)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(&p:int) divides (g:int^2^2)$2$1` THENL
   [MAP_EVERY EXISTS_TAC
     [`g:int^2^2`; `group_id modular_group`; `group_id modular_group`] THEN
    ASM_SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0; GROUP_ID; GROUP_MUL_LID;
                 GROUP_MUL_RID] THEN
    REWRITE_TAC[MODULAR_GROUP; RING_MAT2_COMPONENT];
    MP_TAC(SPECL [`p:num`; `sl2_s`; `g:int^2^2`]
      CONGRUENCE_SUBGROUP_0_SAME_CUSP_TRANSLATION) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[sl2_s; RING_MAT2_COMPONENT] THEN
      SUBGOAL_THEN `coprime(&p:int,(g:int^2^2)$2$1)` MP_TAC THENL
       [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
        CONV_TAC INTEGER_RULE];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `j:int`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`x:int^2^2`; `sl2_s`; `ring_mat2 (&1) j (&0) (&1):int^2^2`] THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; RING_MAT2_COMPONENT]]]);;

let CONGRUENCE_SUBGROUP_0_CONJUGATION = prove
 (`!n g h.
        g IN congruence_subgroup_0 n /\ h IN congruence_subgroup_0 n
        ==> group_conjugation modular_group g h IN congruence_subgroup_0 n /\
            ((group_conjugation modular_group g h)$1$1 == h$1$1) (mod &n) /\
            ((group_conjugation modular_group g h)$2$2 == h$2$2) (mod &n)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; group_conjugation] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; IN_CONGRUENCE_SUBGROUP_0_MAT2;
               RING_MAT2_COMPONENT] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_1_NORMALIZED = prove
 (`!n h g.
        h IN congruence_subgroup_0 n /\ g IN congruence_subgroup_1 n
        ==> ?g'. g' IN congruence_subgroup_1 n /\
                 ring_matrix_mul integer_ring h g =
                 ring_matrix_mul integer_ring g' h`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `group_conjugation modular_group h g` THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_1_CONJUGATION] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_GROUP_CONJUGATION_MUL THEN
  ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_CONGRUENCE_SUBGROUP_1]);;

let CONGRUENCE_SUBGROUP_0_RESIDUE = prove
 (`!n g. ~(n = 0) /\ g IN congruence_subgroup_0 n
         ==> num_of_int(g$2$2 rem &n) < n /\
             coprime(num_of_int(g$2$2 rem &n),n) /\
             (g$2$2 == &(num_of_int(g$2$2 rem &n))) (mod &n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; num_coprime; INT_OF_NUM_OF_INT_REM] THEN
  ASM_SIMP_TAC[INT_LT_REM; INT_OF_NUM_LT; LE_1; INT_COPRIME_LREM;
               CONGRUENCE_SUBGROUP_0_COPRIME] THEN
  MP_TAC(SPECL [`(g:int^2^2)$2$2`; `&n:int`] INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(g:int^2^2)$2$2 rem &n`,`r:int`) THEN CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL = prove
 (`!n a b c d.
        (ring_mat2 a (--b) (--c) d IN congruence_subgroup_0 n <=>
         ring_mat2 a b c d IN congruence_subgroup_0 n) /\
        (ring_mat2 a (--b) (--c) d IN congruence_subgroup_1 n <=>
         ring_mat2 a b c d IN congruence_subgroup_1 n) /\
        (ring_mat2 a (--b) (--c) d IN principal_congruence_subgroup n <=>
         ring_mat2 a b c d IN principal_congruence_subgroup n)`,
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_CONGRUENCE_SUBGROUP_1_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2; INT_NEG_MUL2;
              INT_DIVIDES_RNEG]);;

let CONGRUENCE_SUBGROUP_0_EXPAND = prove
 (`!n x. x IN congruence_subgroup_0 n
         ==> ?s. x = ring_mat2 (x$1$1) (x$1$2) (&n * s) (x$2$2) /\
                 x$1$1 * x$2$2 - &n * x$1$2 * s = &1`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; int_divides] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `s:int` SUBST_ALL_TAC)) THEN
  EXISTS_TAC `s:int` THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Fricke matrix w = ring_mat2 (&0) (-- &1) (&n) (&0): its determinant   *)
(* is n, it acts by z |-> -1 / (n z), with the automorphy factor n z, and it *)
(* normalizes Gamma_1(n): for g in Gamma_1(n), g w = w g' with g' in         *)
(* Gamma_1(n) and the diagonal entries of g exchanged.                       *)
(* ------------------------------------------------------------------------- *)

let FRICKE_MATRIX_DET = prove
 (`!n. ring_matrix_det integer_ring (ring_mat2 (&0) (-- &1) (&n) (&0)) = &n`,
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC);;

let FRACTIONAL_LINEAR_FRICKE = prove
 (`!n z. fractional_linear (ring_mat2 (&0) (-- &1) (&n) (&0)) z =
         --inv(Cx(&n) * z)`,
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; int_neg_th; CX_NEG] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              complex_div; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let AUTOMORPHY_FACTOR_FRICKE = prove
 (`!n z. automorphy_factor (ring_mat2 (&0) (-- &1) (&n) (&0)) z =
         Cx(&n) * z`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_of_num_th; COMPLEX_ADD_RID]);;

let FRICKE_IN_UPPER_HALFPLANE = prove
 (`!n z. ~(n = 0) /\ z IN upper_halfplane
         ==> --inv(Cx(&n) * z) IN upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FRACTIONAL_LINEAR_FRICKE] THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[FRICKE_MATRIX_DET; INT_OF_NUM_LT; LT_NZ]);;

let CONGRUENCE_SUBGROUP_1_FRICKE_ALT = prove
 (`!n g. g IN congruence_subgroup_1 n
         ==> ?g'. g' IN congruence_subgroup_1 n /\
                  g'$1$1 = g$2$2 /\ g'$2$2 = g$1$1 /\
                  ring_matrix_mul integer_ring
                    (ring_mat2 (&0) (-- &1) (&n) (&0)) g' =
                  ring_matrix_mul integer_ring
                    g (ring_mat2 (&0) (-- &1) (&n) (&0))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(&n:int) divides r` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `ring_mat2 s (--t) (--(&n * q)) p:int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN TRY INT_ARITH_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Cosets of Gamma_1. Two elements of the modular group are in the same      *)
(* coset Gamma_1(n) x iff their lower rows are congruent mod n. For coprime  *)
(* p and q an element of Gamma_1(b) agrees mod b p in its lower row with an  *)
(* element of Gamma_1(b q) whose upper right entry is divisible by q; hence  *)
(* a set of representatives of the cosets of Gamma_1(b q p) in Gamma_1(b q)  *)
(* also represents the cosets of Gamma_1(b p) in Gamma_1(b), and so do their *)
(* conjugates by the matrix with the rows (q,0), (0,1). (The lemma is the    *)
(* common part: representatives are carried along by a map c of the groups   *)
(* that is compatible with the cosets.)                                      *)
(* ------------------------------------------------------------------------- *)

let IN_RIGHT_COSET_CONGRUENCE_SUBGROUP_1 = prove
 (`!n g h.
        g IN group_carrier modular_group /\ h IN group_carrier modular_group
        ==> (g IN right_coset modular_group (congruence_subgroup_1 n) h <=>
             (g$2$1 == h$2$1) (mod &n) /\ (g$2$2 == h$2$2) (mod &n))`,
  SIMP_TAC[IN_RIGHT_COSET_EQ; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
           RIGHT_COSET_CONGRUENCE_SUBGROUP_1_EQ]);;

let CONGRUENCE_SUBGROUP_1_COPRIME_SPLIT = prove
 (`!b p q g.
        coprime(p,q) /\ g IN congruence_subgroup_1 b
        ==> ?h. h IN congruence_subgroup_1 (b * q) /\ &q divides h$1$2 /\
                (h$2$1 == g$2$1) (mod &(b * p)) /\
                (h$2$2 == g$2$2) (mod &(b * p))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[num_coprime; int_coprime; FORALL_RING_MAT2;
              IN_CONGRUENCE_SUBGROUP_1_MAT2; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b0:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `t:int`)) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`b * p * q:num`; `c * &q * t:int`; `d * &q * t + &p * s:int`]
   MODULAR_GROUP_LOWER_ROW_MOD) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2;
              IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
  STRIP_TAC THEN
  EXISTS_TAC `ring_mat2 (a' - b' * c') (b' * (&1 - d')) c' d':int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_LEMMA = prove
 (`!m n m' n' r (c:int^2^2->int^2^2).
        r SUBSET congruence_subgroup_1 m /\
        (!g. g IN congruence_subgroup_1 m
             ==> ?!x. x IN r /\
                      g IN right_coset modular_group
                             (congruence_subgroup_1 n) x) /\
        (!x. x IN congruence_subgroup_1 m
             ==> c x IN congruence_subgroup_1 m') /\
        (!g. g IN congruence_subgroup_1 m'
             ==> ?h. h IN congruence_subgroup_1 m /\
                     !x. x IN congruence_subgroup_1 m /\
                         (h$2$1 == x$2$1) (mod &n) /\
                         (h$2$2 == x$2$2) (mod &n)
                         ==> (g$2$1 == (c x)$2$1) (mod &n') /\
                             (g$2$2 == (c x)$2$2) (mod &n')) /\
        (!x x'. x IN congruence_subgroup_1 m /\
                x' IN congruence_subgroup_1 m /\
                ((c x)$2$1 == (c x')$2$1) (mod &n') /\
                ((c x)$2$2 == (c x')$2$2) (mod &n')
                ==> (x'$2$1 == x$2$1) (mod &n) /\
                    (x'$2$2 == x$2$2) (mod &n))
        ==> !g. g IN congruence_subgroup_1 m'
                ==> ?!x. x IN r /\
                         g IN right_coset modular_group
                                (congruence_subgroup_1 n') (c x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub" o REWRITE_RULE[SUBSET])
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (CONJUNCTS_THEN2 (LABEL_TAC "c")
     (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un"))))) THEN
  SUBGOAL_THEN
   `!l (x:int^2^2). x IN congruence_subgroup_1 l
                    ==> x IN group_carrier modular_group`
  (LABEL_TAC "mg") THENL [SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1]; ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [USE_THEN "ex" (MP_TAC o C MATCH_MP
     (ASSUME `(g:int^2^2) IN congruence_subgroup_1 m'`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h"))) THEN
    USE_THEN "r" (MP_TAC o C MATCH_MP
     (ASSUME `(h:int^2^2) IN congruence_subgroup_1 m`)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `(x:int^2^2) IN congruence_subgroup_1 m` ASSUME_TAC THENL
     [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:int^2^2->int^2^2) x IN congruence_subgroup_1 m'`
    ASSUME_TAC THENL
     [USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:int^2^2) IN group_carrier modular_group /\
      (h:int^2^2) IN group_carrier modular_group /\
      (x:int^2^2) IN group_carrier modular_group /\
      (c:int^2^2->int^2^2) x IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "mg" MATCH_MP_TAC THENL
       [EXISTS_TAC `m':num`; EXISTS_TAC `m:num`; EXISTS_TAC `m:num`;
        EXISTS_TAC `m':num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET_CONGRUENCE_SUBGROUP_1] THEN
    STRIP_TAC THEN USE_THEN "h" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `x':int^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN congruence_subgroup_1 m /\
    (x':int^2^2) IN congruence_subgroup_1 m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:int^2^2->int^2^2) x IN congruence_subgroup_1 m' /\
    c x' IN congruence_subgroup_1 m'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:int^2^2) IN group_carrier modular_group /\
    (x:int^2^2) IN group_carrier modular_group /\
    (x':int^2^2) IN group_carrier modular_group /\
    (c:int^2^2->int^2^2) x IN group_carrier modular_group /\
    c x' IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "mg" MATCH_MP_TAC THENL
     [EXISTS_TAC `m':num`; EXISTS_TAC `m:num`; EXISTS_TAC `m:num`;
      EXISTS_TAC `m':num`; EXISTS_TAC `m':num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    USE_THEN "un" (MP_TAC o SPECL [`x:int^2^2`; `x':int^2^2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MP_TAC th1 THEN MP_TAC th2 THEN
      CONV_TAC INTEGER_RULE;
      DISCH_TAC])) THEN
  USE_THEN "r" (MP_TAC o C MATCH_MP
   (ASSUME `(x':int^2^2) IN congruence_subgroup_1 m`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:int^2^2`; `x':int^2^2`] o CONJUNCT2 o
    REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET_CONGRUENCE_SUBGROUP_1] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_COPRIME = prove
 (`!b p q r.
        coprime(p,q) /\
        r SUBSET congruence_subgroup_1 (b * q) /\
        (!g. g IN congruence_subgroup_1 (b * q)
             ==> ?!x. x IN r /\
                      g IN right_coset modular_group
                             (congruence_subgroup_1 ((b * q) * p)) x)
        ==> r SUBSET congruence_subgroup_1 b /\
            !g. g IN congruence_subgroup_1 b
                ==> ?!x. x IN r /\
                         g IN right_coset modular_group
                                (congruence_subgroup_1 (b * p)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `congruence_subgroup_1 (b * q)` THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_SUBSET] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b * q:num`; `(b * q) * p:num`; `b:num`; `b * p:num`;
    `r:int^2^2->bool`; `\x:int^2^2. x`]
   CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_LEMMA) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUBSET; CONGRUENCE_SUBGROUP_1_SUBSET] THEN
    CONV_TAC NUMBER_RULE;
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`b:num`; `p:num`; `q:num`; `g:int^2^2`]
      CONGRUENCE_SUBGROUP_1_COPRIME_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `h:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:int^2^2` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `x':int^2^2`] THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2)
     (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2) MP_TAC)) THEN
    UNDISCH_TAC `coprime(p:num,q)` THEN
    REWRITE_TAC[num_coprime; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE]);;

let CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_CONJUGATE = prove
 (`!b p q r.
        coprime(p,q) /\ ~(q = 0) /\
        r SUBSET congruence_subgroup_1 (b * q) /\
        (!g. g IN congruence_subgroup_1 (b * q)
             ==> ?!x. x IN r /\
                      g IN right_coset modular_group
                             (congruence_subgroup_1 ((b * q) * p)) x)
        ==> IMAGE (\x. ring_mat2 (x$1$1) (&q * x$1$2)
                                 (x$2$1 div &q) (x$2$2)) r SUBSET
            congruence_subgroup_1 b /\
            (!g. g IN congruence_subgroup_1 b
                 ==> ?!y. y IN IMAGE (\x. ring_mat2 (x$1$1) (&q * x$1$2)
                                                    (x$2$1 div &q) (x$2$2))
                                     r /\
                          g IN right_coset modular_group
                                 (congruence_subgroup_1 (b * p)) y) /\
            (!x x'. x IN r /\ x' IN r /\
                    ring_mat2 (x$1$1) (&q * x$1$2)
                              (x$2$1 div &q) (x$2$2):int^2^2 =
                    ring_mat2 (x'$1$1) (&q * x'$1$2)
                              (x'$2$1 div &q) (x'$2$2)
                    ==> x = x')`,
  let lemma = prove
   (`!b q a b0 c d:int.
        ~(q = &0) /\
        a * d - b0 * c = &1 /\ (a == &1) (mod (b * q)) /\
        (b * q) divides c /\ (d == &1) (mod (b * q))
        ==> ?e. c = q * b * e /\ c div q = b * e /\
                a * d - (q * b0) * (b * e) = &1`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
    REWRITE_TAC[int_divides] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `e:int` THEN DISCH_THEN SUBST_ALL_TAC THEN
    REPEAT CONJ_TAC THENL
     [INT_ARITH_TAC;
      SUBGOAL_THEN `(b * q) * e:int = q * b * e` SUBST1_TAC THENL
       [INT_ARITH_TAC; ASM_SIMP_TAC[INT_DIV_MUL]];
      POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC INT_RING]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r")))) THEN
  ABBREV_TAC
   `c = \x:int^2^2. ring_mat2 (x$1$1) (&q * x$1$2)
                              (x$2$1 div &q) (x$2$2):int^2^2` THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int^2^2. ring_mat2 (x$1$1) (&q * x$1$2) (x$2$1 div &q) (x$2$2) =
                (c:int^2^2->int^2^2) x`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN congruence_subgroup_1 (b * q)
        ==> (c:int^2^2->int^2^2) x IN congruence_subgroup_1 b`
  (LABEL_TAC "c") THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                IN_CONGRUENCE_SUBGROUP_1_MAT2; GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b0:int`; `c0:int`; `d:int`] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`&b:int`; `&q:int`; `a:int`; `b0:int`; `c0:int`; `d:int`]
      lemma) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x'. x IN congruence_subgroup_1 (b * q) /\
           x' IN congruence_subgroup_1 (b * q) /\
           (((c:int^2^2->int^2^2) x)$2$1 == (c x')$2$1) (mod &(b * p)) /\
           ((c x)$2$2 == (c x')$2$2) (mod &(b * p))
           ==> (x'$2$1 == x$2$1) (mod &((b * q) * p)) /\
               (x'$2$2 == x$2$2) (mod &((b * q) * p))`
  (LABEL_TAC "un") THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                IN_CONGRUENCE_SUBGROUP_1_MAT2; GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b0:int`; `c0:int`; `d:int`;
      `a':int`; `b0':int`; `c0':int`; `d':int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(SPECL [`&b:int`; `&q:int`; `a:int`; `b0:int`; `c0:int`; `d:int`]
      lemma) THEN
    MP_TAC(SPECL
     [`&b:int`; `&q:int`; `a':int`; `b0':int`; `c0':int`; `d':int`]
      lemma) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e':int` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(p:num,q)` THEN REWRITE_TAC[num_coprime] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_conj o concl))) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b * q:num`; `(b * q) * p:num`; `b:num`; `b * p:num`;
    `r:int^2^2->bool`; `c:int^2^2->int^2^2`]
   CONGRUENCE_SUBGROUP_1_COSET_REPRESENTATIVES_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`b:num`; `p:num`; `q:num`; `g:int^2^2`]
      CONGRUENCE_SUBGROUP_1_COPRIME_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(g:int^2^2)$2$2`,`g22:int`) THEN
    SPEC_TAC(`(g:int^2^2)$2$1`,`g21:int`) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                IN_CONGRUENCE_SUBGROUP_1_MAT2; GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    DISCH_THEN(LABEL_TAC "h") THEN
    SUBGOAL_THEN `(b':int) div &q * &q = b'` (LABEL_TAC "w") THENL
     [USE_THEN "h" (fun th -> REWRITE_TAC[INT_MUL_DIV_EQ; th]); ALL_TAC] THEN
    EXISTS_TAC `ring_mat2 a' (b' div &q) (&q * c') d':int^2^2` THEN
    EXPAND_TAC "c" THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; RING_MAT2_COMPONENT;
                FORALL_RING_MAT2; GSYM INT_OF_NUM_MUL] THEN
    CONJ_TAC THENL
     [USE_THEN "h" MP_TAC THEN USE_THEN "w" MP_TAC THEN
      SPEC_TAC(`(b':int) div &q`,`w:int`) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b0:int`; `c0:int`; `d:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (LABEL_TAC "hx")) THEN
    MP_TAC(SPECL [`&b:int`; `&q:int`; `a:int`; `b0:int`; `c0:int`; `d:int`]
      lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))))] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    USE_THEN "hx" MP_TAC THEN USE_THEN "h" MP_TAC THEN
    UNDISCH_TAC `~(&q:int = &0)` THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN(LABEL_TAC "main")] THEN
  SUBGOAL_THEN
   `!x x'. x IN r /\ x' IN r /\ (c:int^2^2->int^2^2) x = c x' ==> x = x'`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`x:int^2^2`; `x':int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:int^2^2->int^2^2) x IN congruence_subgroup_1 b`
    ASSUME_TAC THENL
     [USE_THEN "c" MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "main" (MP_TAC o C MATCH_MP
     (ASSUME `(c:int^2^2->int^2^2) x IN congruence_subgroup_1 b`)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:int^2^2`; `x':int^2^2`] o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    UNDISCH_TAC `(c:int^2^2->int^2^2) x IN congruence_subgroup_1 b` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "c" MATCH_MP_TAC THEN ASM SET_TAC[];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "main" (MP_TAC o C MATCH_MP
     (ASSUME `(g:int^2^2) IN congruence_subgroup_1 b`)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; EXISTS_IN_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    USE_THEN "inj" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The group Gamma_0(4): it is generated by T, the matrix with the rows      *)
(* (1,0) and (4,1), and -I (descent on the lower left entry, with division   *)
(* to the nearest integer); its index is 6; and its cusps are represented by *)
(* I, S and the matrix with the rows (1,0) and (2,1).                        *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_4_GENERATED = prove
 (`group_carrier
    (subgroup_generated modular_group
      {sl2_t, ring_mat2 (&1) (&0) (&4) (&1),
       ring_mat2 (-- &1) (&0) (&0) (-- &1)}) =
   congruence_subgroup_0 4`,
  let lemma = prove
   (`!x y:int. ~(y = &0) ==> ?q. &2 * abs(x - q * y) <= abs y`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x:int`; `y:int`] INT_DIVISION) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `q = x div y` THEN ABBREV_TAC `r = x rem y` THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `&2 * r <= abs(y:int)` THENL
     [EXISTS_TAC `q:int`;
      ASM_CASES_TAC `&0 <= (y:int)` THENL
       [EXISTS_TAC `q + &1:int`; EXISTS_TAC `q - &1:int`] THEN
      REWRITE_TAC[INT_ADD_RDISTRIB; INT_SUB_RDISTRIB; INT_MUL_LID]] THEN
    ASM_INT_ARITH_TAC)
  and lemma2 = INTEGER_RULE
   `!a b c d p:int.
        a * d - b * c = &1 /\ p divides c /\ p divides d ==> p divides &1`
  and lemma3 = prove
   (`!c:int. &4 divides c ==> &2 divides c`,
    GEN_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN EXISTS_TAC `&2 * x:int` THEN
    ASM_INT_ARITH_TAC) in
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; INSERT_SUBSET;
                EMPTY_SUBSET; SL2_T_IN_CONGRUENCE_SUBGROUP_0;
                CONGRUENCE_SUBGROUP_0_NEG_1] THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_REFL] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `h = group_carrier
         (subgroup_generated modular_group
           {sl2_t, ring_mat2 (&1) (&0) (&4) (&1),
            ring_mat2 (-- &1) (&0) (&0) (-- &1)})` THEN
  SUBGOAL_THEN `(h:int^2^2->bool) subgroup_of modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sl2_t IN (h:int^2^2->bool) /\ ring_mat2 (&1) (&0) (&4) (&1) IN h /\
    ring_mat2 (-- &1) (&0) (&0) (-- &1) IN h`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT;
                MODULAR_GROUP_GENERATORS; IN_MODULAR_GROUP_MAT2] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. ring_mat2 (&1) b (&0) (&1) IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM MODULAR_GROUP_ZPOW_T] THEN
    MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_mat2 (&1) (&0) (&4 * m) (&1) IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM MODULAR_GROUP_ZPOW_LOWER_TRIANGULAR] THEN
    MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n a b c d:int.
        a * d - b * c = &1 /\ &4 divides c /\ abs c < &n
        ==> ring_mat2 a b c d IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[INT_ARITH `~(abs(c:int) < &0)`]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `c:int = &0` THENL
     [UNDISCH_TAC `a * d - b * c:int = &1` THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_EQ_1] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`&1:int`; `--b:int`; `&0:int`; `&1:int`]
        MODULAR_GROUP_NEG_1_MUL) THEN
      REWRITE_TAC[INT_NEG_NEG; INT_NEG_0] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`d:int`; `c:int`] lemma) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN
    ABBREV_TAC `d' = d - q * c:int` THEN ABBREV_TAC `b' = b - q * a:int` THEN
    SUBGOAL_THEN `a * d' - b' * c:int = &1` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["d'"; "b'"] THEN
      UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((&2:int) divides d')` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`a:int`; `b':int`; `c:int`; `d':int`; `&2:int`]
        lemma2) THEN
      ASM_SIMP_TAC[lemma3; INT_DIVIDES_ONE] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(d':int = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((&2:int) divides d')` THEN
      ASM_REWRITE_TAC[INT_DIVIDES_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * abs(d':int) < abs c` ASSUME_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `x <= y /\ ~(x = y) ==> x < y:int`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `(&4:int) divides c` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_TAC `v:int`) THEN
      UNDISCH_TAC `~((&2:int) divides d')` THEN REWRITE_TAC[int_divides] THEN
      DISJ_CASES_TAC(INT_ARITH `abs(d':int) = d' \/ abs d' = --d'`) THEN
      DISJ_CASES_TAC(INT_ARITH `abs(c:int) = c \/ abs c = --c`) THENL
       [EXISTS_TAC `v:int`; EXISTS_TAC `--v:int`;
        EXISTS_TAC `--v:int`; EXISTS_TAC `v:int`] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:int`; `&4 * d':int`] lemma) THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
    ABBREV_TAC `c' = c - m * &4 * d':int` THEN
    ABBREV_TAC `a' = a - m * &4 * b':int` THEN
    SUBGOAL_THEN `ring_mat2 a' b' c' d' IN (h:int^2^2->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["a'"; "c'"] THEN
        UNDISCH_TAC `a * d' - b' * c:int = &1` THEN CONV_TAC INT_RING;
        EXPAND_TAC "c'" THEN UNDISCH_TAC `(&4:int) divides c` THEN
        SPEC_TAC(`&4:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
        MAP_EVERY UNDISCH_TAC
         [`&2 * abs(c':int) <= abs(&4 * d')`; `&2 * abs(d':int) < abs c`;
          `abs(c:int) < &(SUC n)`] THEN
        REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM; GSYM INT_OF_NUM_SUC] THEN
        INT_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 a b c d:int^2^2 =
      group_mul modular_group
       (group_mul modular_group (ring_mat2 a' b' c' d')
                                (ring_mat2 (&1) (&0) (&4 * m) (&1)))
       (ring_mat2 (&1) q (&0) (&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP; RING_MAT2_EQ] THEN
      MAP_EVERY EXPAND_TAC ["a'"; "c'"; "b'"; "d'"] THEN
      REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
      ASM_SIMP_TAC[IN_SUBGROUP_MUL]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC(num_of_int(abs c))` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

let INDEX_MODULAR_CONGRUENCE_SUBGROUP_0_4 = prove
 (`group_cosets modular_group (congruence_subgroup_0 4) HAS_SIZE 6`,
  MP_TAC(SPEC `4` INDEX_MODULAR_CONGRUENCE_SUBGROUP_0) THEN
  REWRITE_TAC[ARITH_EQ; HAS_SIZE] THEN
  SUBGOAL_THEN `{p | prime p /\ p divides 4} = {2}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `p:num` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(SPECL [`2`; `p:num`; `2`] PRIME_DIVEXP) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PRIME_2; divides] THEN
      EXISTS_TAC `2` THEN ARITH_TAC];
    REWRITE_TAC[PRODUCT_SING] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SIMP_TAC[REAL_OF_NUM_EQ]]);;

let CONGRUENCE_SUBGROUP_0_4_CUSPS = prove
 (`!g. g IN group_carrier modular_group
       ==> ?x r j. x IN congruence_subgroup_0 4 /\
                   r IN {group_id modular_group, sl2_s,
                         ring_mat2 (&1) (&0) (&2) (&1)} /\
                   g = group_mul modular_group x
                        (group_mul modular_group r
                          (ring_mat2 (&1) j (&0) (&1)))`,
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?r. r IN {group_id modular_group, sl2_s,
              ring_mat2 (&1) (&0) (&2) (&1)} /\
        gcd(r$2$1 * (g:int^2^2)$2$1,&4) divides
        r$2$1 * g$2$2 - g$2$1 * r$2$2`
  (X_CHOOSE_THEN `r:int^2^2` STRIP_ASSUME_TAC) THENL
   [POP_ASSUM MP_TAC THEN SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; EXISTS_IN_INSERT;
                NOT_IN_EMPTY; MODULAR_GROUP; sl2_s; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_MUL_LID; INT_MUL_RID; INT_MUL_RZERO;
                INT_SUB_RZERO; INT_SUB_LZERO] THEN
    MP_TAC(SPECL [`c:int`; `&4:int`] INT_DIVISION) THEN
    MP_TAC(SPECL [`d:int`; `&2:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM] THEN
    MAP_EVERY ABBREV_TAC
     [`e = d div &2`; `s = d rem &2`; `k = c div &4`; `r = c rem &4`] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `r:int = &0 \/ r = &1 \/ r = &2 \/ r = &3`
     (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)
    THENL
     [ASM_INT_ARITH_TAC;
      DISJ1_TAC THEN UNDISCH_TAC `c:int = k * &4 + &0` THEN
      SPEC_TAC(`&4:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
      DISJ2_TAC THEN DISJ1_TAC THEN UNDISCH_TAC `c:int = k * &4 + &1` THEN
      SPEC_TAC(`&4:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
      DISJ2_TAC THEN DISJ2_TAC THEN
      SUBGOAL_THEN `s:int = &0 \/ s = &1`
       (DISJ_CASES_THEN SUBST_ALL_TAC)
      THENL
       [ASM_INT_ARITH_TAC;
        MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `&2:int`]
         (INTEGER_RULE
           `!a b c d p:int.
                a * d - b * c = &1 /\ p divides c /\ p divides d
                ==> p divides &1`)) THEN
        ASM_REWRITE_TAC[INT_DIVIDES_ONE] THEN
        MATCH_MP_TAC(TAUT `~q /\ p ==> (p ==> q) ==> r`) THEN
        CONJ_TAC THENL [INT_ARITH_TAC; REWRITE_TAC[int_divides]] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `&2 * k + &1:int`; EXISTS_TAC `e:int`] THEN
        ASM_INT_ARITH_TAC;
        MATCH_MP_TAC(INTEGER_RULE
         `!x n y:int. n divides y ==> gcd(x,n) divides y`) THEN
        REWRITE_TAC[int_divides] THEN EXISTS_TAC `e - k:int` THEN
        ASM_INT_ARITH_TAC];
      DISJ2_TAC THEN DISJ1_TAC THEN
      SUBGOAL_THEN `c:int = (k + &1) * &4 - &1` MP_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      SPEC_TAC(`&4:int`,`p:int`) THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `r IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC
     `r IN {group_id modular_group, sl2_s,
            ring_mat2 (&1) (&0) (&2) (&1)}` THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID; MODULAR_GROUP_GENERATORS;
                    IN_MODULAR_GROUP_MAT2] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `r:int^2^2`; `g:int^2^2`]
    CONGRUENCE_SUBGROUP_0_SAME_CUSP_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:int^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`r:int^2^2`; `j:int`] THEN ASM_REWRITE_TAC[]);;
